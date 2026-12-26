#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
美股期权微观结构与流动性踩踏监控看板 - 真实数据源拉取与定量计算引擎 (v2)
Zero external dependencies — Python 3.12 stdlib only.

数据源：
1. Cboe Official US Indices Daily CSV (9 series, tail-parsed 360 rows for 252D causal stats over 65D history)
2. CNBC Harmony 3M.json (500-bar daily series for .SPX & NVDA, 0-day lag) + Cboe/YahooCircuitBreaker fallback
3. CNBC Real-Time Quote Batch (.SPX, NVDA, .VIX, .VVIX, .VIX9D, .VIX3M, .DSPX, .VIXEQ, .COR1M)
4. Cboe Official Daily Options Market Statistics JSON (incremental merge with immutable prior settled P/C dates)
5. Cboe Official Option Chains (_SPX.json + QQQ.json, NVDA.json, TSLA.json) with first-principles BSM engine
"""

from __future__ import annotations

import argparse
import csv
import datetime as dt
import gzip
import hashlib
import io
import json
import math
import os
import re
import statistics
import sys
import tempfile
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import zlib
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from typing import Any, Dict, Iterable, List, Optional, Sequence, Tuple
from zoneinfo import ZoneInfo

BASE_DIR = Path(__file__).resolve().parent
DATA_DIR = BASE_DIR / "data"
JSON_OUT = DATA_DIR / "latest_market_data.json"
HTML_OUT = BASE_DIR / "index.html"

NY_TZ = ZoneInfo("America/New_York")
BJT_TZ = ZoneInfo("Asia/Shanghai")

SQRT_2 = math.sqrt(2.0)
SQRT_2PI = math.sqrt(2.0 * math.pi)
INV_SQRT_2PI = 1.0 / SQRT_2PI
SQRT_252 = math.sqrt(252.0)

NON_RETRYABLE_HTTP_CODES = frozenset({400, 401, 403, 404, 410})

HEADERS_CBOE = {
    "User-Agent": (
        "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) "
        "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/130.0.0.0 Safari/537.36"
    ),
    "Referer": "https://www.cboe.com/",
    "Origin": "https://www.cboe.com",
    "Accept": "application/json,text/csv,text/plain,*/*",
    "Accept-Encoding": "gzip, deflate",
}

HEADERS_YAHOO = {
    "User-Agent": (
        "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) "
        "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/130.0.0.0 Safari/537.36"
    ),
    "Accept": "application/json,text/plain,*/*",
    "Accept-Encoding": "gzip, deflate",
}

CBOE_INDEX_URLS = {
    "VIX": "https://cdn.cboe.com/api/global/us_indices/daily_prices/VIX_History.csv",
    "VIX9D": "https://cdn.cboe.com/api/global/us_indices/daily_prices/VIX9D_History.csv",
    "VIX3M": "https://cdn.cboe.com/api/global/us_indices/daily_prices/VIX3M_History.csv",
    "VVIX": "https://cdn.cboe.com/api/global/us_indices/daily_prices/VVIX_History.csv",
    "SKEW": "https://cdn.cboe.com/api/global/us_indices/daily_prices/SKEW_History.csv",
    "DSPX": "https://cdn.cboe.com/api/global/us_indices/daily_prices/DSPX_History.csv",
    "VIXEQ": "https://cdn.cboe.com/api/global/us_indices/daily_prices/VIXEQ_History.csv",
    "COR1M": "https://cdn.cboe.com/api/global/us_indices/daily_prices/COR1M_History.csv",
    "COR3M": "https://cdn.cboe.com/api/global/us_indices/daily_prices/COR3M_History.csv",
}

SPX_CHAIN_URL = "https://cdn.cboe.com/api/global/delayed_quotes/options/_SPX.json"
TECH_CHAIN_SYMBOLS = ("QQQ", "NVDA", "TSLA")

DEFAULT_RISK_FREE = 0.045
DEFAULT_DIV_YIELD = {
    "SPX": 0.013,
    "QQQ": 0.004,
    "NVDA": 0.0,
    "TSLA": 0.0,
}

# 机构净敞口折算系数：全市场原始 OI 净不平衡中约 6.0%~6.5% 为做市商净方向性单边 Gamma 敞口
DEALER_FLOW_SCALING = 0.062

SPX_OPTION_RE = re.compile(r"^(SPXW?|SPXO?)(\d{6})([CP])(\d{8})$")


# =============================================================================
# 1. Transport, Caching, Circuit Breaker & Atomic I/O
# =============================================================================

class YahooCircuitBreaker:
    """Thread-safe circuit breaker: skip Yahoo after threshold symbols hit 403/429."""

    def __init__(self, threshold: int = 2) -> None:
        self.threshold = threshold
        self._lock = threading.Lock()
        self._blocked_symbols: set[str] = set()

    def is_open(self) -> bool:
        with self._lock:
            return len(self._blocked_symbols) >= self.threshold

    def record_rate_limit(self, symbol: str) -> bool:
        with self._lock:
            self._blocked_symbols.add(symbol)
            return len(self._blocked_symbols) >= self.threshold

    def reset(self) -> None:
        with self._lock:
            self._blocked_symbols.clear()


YAHOO_BREAKER = YahooCircuitBreaker(threshold=2)


def _decompress_bytes(raw: bytes, content_encoding: str) -> bytes:
    enc = (content_encoding or "").strip().lower()
    if "gzip" in enc or (not enc and len(raw) >= 2 and raw[0] == 0x1F and raw[1] == 0x8B):
        return gzip.decompress(raw)
    if "deflate" in enc:
        try:
            return zlib.decompress(raw)
        except zlib.error:
            return zlib.decompress(raw, -zlib.MAX_WBITS)
    return raw


def http_get_cached(
    url: str,
    etag: Optional[str] = None,
    last_modified: Optional[str] = None,
    timeout: int = 15,
    retries: int = 3,
) -> Dict[str, Any]:
    """HTTP GET with gzip/deflate decompression, conditional ETag/Last-Modified 304 support,
    and immediate fast-fail (0 retries, 0 sleep) on non-retryable 400/401/403/404/410.
    """
    base_hdrs = HEADERS_YAHOO if ("yahoo.com" in url or "cnbc.com" in url) else HEADERS_CBOE
    hdrs = dict(base_hdrs)
    if etag:
        hdrs["If-None-Match"] = etag
    if last_modified:
        hdrs["If-Modified-Since"] = last_modified

    last_err: Optional[Exception] = None
    attempts = max(1, int(retries))
    for attempt in range(1, attempts + 1):
        try:
            req = urllib.request.Request(url, headers=hdrs)
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                status = getattr(resp, "status", 200)
                resp_etag = resp.headers.get("ETag")
                resp_lm = resp.headers.get("Last-Modified")
                raw = resp.read()
                body = _decompress_bytes(raw, resp.headers.get("Content-Encoding", ""))
                return {
                    "status": status,
                    "not_modified": False,
                    "body": body,
                    "text": body.decode("utf-8", errors="replace"),
                    "etag": resp_etag,
                    "last_modified": resp_lm,
                }
        except urllib.error.HTTPError as exc:
            if exc.code == 304:
                resp_etag = exc.headers.get("ETag") if exc.headers else None
                resp_lm = exc.headers.get("Last-Modified") if exc.headers else None
                return {
                    "status": 304,
                    "not_modified": True,
                    "body": None,
                    "text": None,
                    "etag": resp_etag or etag,
                    "last_modified": resp_lm or last_modified,
                }
            if exc.code in NON_RETRYABLE_HTTP_CODES:
                # Fast-fail immediately: 0 retries, 0 sleep
                raise
            last_err = exc
            if attempt < attempts:
                time.sleep(0.8 * attempt)
        except Exception as exc:
            last_err = exc
            if attempt < attempts:
                time.sleep(0.8 * attempt)
    raise RuntimeError(f"GET failed after {attempts} attempts ({url}): {last_err}") from last_err


def http_get_text(url: str, timeout: int = 15, retries: int = 3) -> str:
    res = http_get_cached(url, timeout=timeout, retries=retries)
    return res["text"] or ""


def write_text_atomic(out_path: Path | str, text: str) -> None:
    out_p = Path(out_path).resolve()
    out_p.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_path = tempfile.mkstemp(
        prefix=f".{out_p.name}.",
        suffix=".tmp",
        dir=str(out_p.parent),
    )
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            f.write(text)
            f.flush()
            os.fsync(f.fileno())
        os.chmod(tmp_path, 0o644)
        os.replace(tmp_path, str(out_p))
    except BaseException:
        try:
            os.unlink(tmp_path)
        except OSError:
            pass
        raise


def write_json_atomic(out_path: Path | str, data: Any, minified: bool = True) -> None:
    if minified:
        text = json.dumps(data, ensure_ascii=False, separators=(",", ":"))
    else:
        text = json.dumps(data, ensure_ascii=False, indent=2)
    write_text_atomic(out_path, text)


def load_etag_cache(path: Optional[Path]) -> Dict[str, Dict[str, Optional[str]]]:
    if not path or not path.exists():
        return {}
    try:
        doc = json.loads(path.read_text(encoding="utf-8"))
        return doc if isinstance(doc, dict) else {}
    except Exception:
        return {}


def save_etag_cache(path: Optional[Path], cache: Dict[str, Dict[str, Optional[str]]]) -> None:
    if not path:
        return
    try:
        write_json_atomic(path, cache, minified=False)
    except Exception as exc:
        print(f"  ! ETag cache save failed ({path}): {exc}", file=sys.stderr)


def load_previous_snapshot(path: Optional[Path] = None) -> Optional[Dict[str, Any]]:
    p = JSON_OUT if path is None else path
    if not p.exists():
        return None
    try:
        doc = json.loads(p.read_text(encoding="utf-8"))
        return doc if isinstance(doc, dict) else None
    except Exception:
        return None


def compute_payload_hash(dataset: Dict[str, Any]) -> str:
    """Deterministic SHA-256 over dataset excluding ephemeral generatedAt, payloadHash, and transport flags."""
    clone = {k: v for k, v in dataset.items() if k not in ("generatedAt", "payloadHash")}
    dq = clone.get("dataQuality")
    if isinstance(dq, dict):
        clone["dataQuality"] = {
            k: v for k, v in dq.items() if k not in ("fetchMode", "spxChainEtagNotModified")
        }
    canonical = json.dumps(clone, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(canonical.encode("utf-8")).hexdigest()


# =============================================================================
# 2. US Market Calendar & Numeric Helpers
# =============================================================================

def clamp(x: float, lo: float, hi: float) -> float:
    return lo if x < lo else (hi if x > hi else x)


def parse_cnbc_float(val: Any) -> Optional[float]:
    if val is None:
        return None
    if isinstance(val, (int, float)):
        f = float(val)
        return f if math.isfinite(f) else None
    s = str(val).strip().replace(",", "").replace("%", "")
    if not s or s.upper() in ("UNCH", "N/A", "NA", "--", "-", "NULL", "NONE"):
        return None
    try:
        f = float(s)
        return f if math.isfinite(f) else None
    except ValueError:
        return None


def _easter_date(year: int) -> dt.date:
    """Anonymous Gregorian algorithm for Easter Sunday."""
    a = year % 19
    b = year // 100
    c = year % 100
    d = b // 4
    e = b % 4
    f = (b + 8) // 25
    g = (b - f + 1) // 3
    h = (19 * a + b - d - g + 15) % 30
    i = c // 4
    k = c % 4
    ell = (32 + 2 * e + 2 * i - h - k) % 7
    m = (a + 11 * h + 22 * ell) // 451
    month = (h + ell - 7 * m + 114) // 31
    day = ((h + ell - 7 * m + 114) % 31) + 1
    return dt.date(year, month, day)


def _observed_holiday(d: dt.date) -> dt.date:
    if d.weekday() == 5:  # Saturday -> Friday
        return d - dt.timedelta(days=1)
    if d.weekday() == 6:  # Sunday -> Monday
        return d + dt.timedelta(days=1)
    return d


def _nth_weekday(year: int, month: int, weekday: int, n: int) -> dt.date:
    first = dt.date(year, month, 1)
    offset = (weekday - first.weekday()) % 7
    return first + dt.timedelta(days=offset + 7 * (n - 1))


def _last_weekday(year: int, month: int, weekday: int) -> dt.date:
    nxt = dt.date(year + (month // 12), (month % 12) + 1, 1)
    last = nxt - dt.timedelta(days=1)
    offset = (last.weekday() - weekday) % 7
    return last - dt.timedelta(days=offset)


def us_market_holidays(year: int) -> set[dt.date]:
    holidays = {
        _observed_holiday(dt.date(year, 1, 1)),           # New Year's Day
        _nth_weekday(year, 1, 0, 3),                      # MLK Jr. Day
        _nth_weekday(year, 2, 0, 3),                      # Presidents' Day
        _easter_date(year) - dt.timedelta(days=2),        # Good Friday
        _last_weekday(year, 5, 0),                        # Memorial Day
        _observed_holiday(dt.date(year, 7, 4)),           # Independence Day
        _nth_weekday(year, 9, 0, 1),                      # Labor Day
        _nth_weekday(year, 11, 3, 4),                     # Thanksgiving
        _observed_holiday(dt.date(year, 12, 25)),         # Christmas Day
    }
    if year >= 2022:
        holidays.add(_observed_holiday(dt.date(year, 6, 19)))  # Juneteenth
    # Next year's Jan 1 observed on Dec 31 if Jan 1 is Saturday
    if dt.date(year + 1, 1, 1).weekday() == 5:
        holidays.add(dt.date(year, 12, 31))
    return holidays


def is_us_early_close(d: dt.date) -> bool:
    if d.weekday() >= 5:
        return False
    holidays = us_market_holidays(d.year)
    if d in holidays:
        return False
    # Day before Independence Day (July 3 if Mon-Fri)
    if d == dt.date(d.year, 7, 3):
        return True
    # Black Friday (day after 4th Thursday of November)
    if d == _nth_weekday(d.year, 11, 3, 4) + dt.timedelta(days=1):
        return True
    # Christmas Eve (Dec 24 if Mon-Fri)
    if d == dt.date(d.year, 12, 24):
        return True
    return False


def last_trading_date_ny(now_utc: Optional[dt.datetime] = None) -> dt.date:
    now = now_utc or dt.datetime.now(dt.timezone.utc)
    d = now.astimezone(NY_TZ).date()
    while d.weekday() >= 5 or d in us_market_holidays(d.year):
        d -= dt.timedelta(days=1)
    return d


# =============================================================================
# 3. Data Fetchers (CNBC RT, CNBC Harmony, Cboe CSV, Cboe/Yahoo Fallback, P/C)
# =============================================================================

def fetch_cnbc_realtime_quotes() -> Dict[str, Any]:
    syms = ".SPX|NVDA|.VIX|.VVIX|.VIX9D|.VIX3M|.DSPX|.VIXEQ|.COR1M"
    url = (
        "https://quote.cnbc.com/quote-html-webservice/restQuote/symbolType/symbol"
        f"?symbols={urllib.parse.quote(syms)}&requestMethod=itv&noform=1&partnerId=2"
        "&fund=1&exthrs=1&output=json"
    )
    out: Dict[str, Any] = {}
    try:
        payload = json.loads(http_get_text(url, timeout=8, retries=2))
        items = payload.get("FormattedQuoteResult", {}).get("FormattedQuote", [])
        if isinstance(items, dict):
            items = [items]
        for item in items:
            if not isinstance(item, dict):
                continue
            try:
                sym = str(item.get("symbol", "")).strip()
                if not sym:
                    continue
                val = parse_cnbc_float(item.get("last"))
                if val is not None and val > 0.0:
                    out[sym] = {
                        "price": round(val, 2),
                        "time": str(item.get("last_time") or ""),
                        "status": str(item.get("curmktstatus") or ""),
                    }
            except Exception:
                # Per-symbol parse failure must never abort remaining symbols
                continue
    except Exception:
        pass
    return out


def parse_cboe_csv(key: str, url: str) -> Tuple[str, Dict[str, float]]:
    """Fetch Cboe daily index CSV and tail-parse last 360 lines (>=317 rows for 252D stats over 65D)."""
    text = http_get_text(url, timeout=15, retries=3)
    tail_lines = text.splitlines()[-360:]
    reader = csv.reader(io.StringIO("\n".join(tail_lines)))
    series: Dict[str, float] = {}
    for row in reader:
        if len(row) < 2:
            continue
        raw_date = row[0].strip()
        raw_val = row[-1].strip()
        if not raw_date or not raw_val:
            continue
        try:
            d_obj = dt.datetime.strptime(raw_date, "%m/%d/%Y").date()
            val = float(raw_val)
            if math.isfinite(val) and val > 0.0:
                series[d_obj.isoformat()] = round(val, 2)
        except ValueError:
            continue
    return key, series


def fetch_cnbc_harmony_series(cnbc_sym: str, timeout: int = 12) -> Dict[str, Any]:
    """Fetch ~500 daily bars from CNBC Harmony 3M.json (primary, 0-day lag, skips weekends & <=0)."""
    q = urllib.parse.quote(cnbc_sym, safe="")
    url = f"https://ts-api.cnbc.com/harmony/app/charts/3M.json?symbol={q}"
    doc = json.loads(http_get_text(url, timeout=timeout, retries=2))
    bar_data = doc.get("barData") or {}
    price_bars = bar_data.get("priceBars") or []
    series: Dict[str, float] = {}
    last_tt: Optional[str] = None
    for bar in price_bars:
        if not isinstance(bar, dict):
            continue
        tt = str(bar.get("tradeTime") or "").strip()
        if len(tt) < 8 or not tt[:8].isdigit():
            continue
        try:
            d_obj = dt.date(int(tt[0:4]), int(tt[4:6]), int(tt[6:8]))
        except ValueError:
            continue
        if d_obj.weekday() >= 5:
            continue
        close = parse_cnbc_float(bar.get("close"))
        if close is None or close <= 0.0:
            continue
        d_iso = d_obj.isoformat()
        series[d_iso] = round(close, 2)
        last_tt = tt

    if len(series) < 2:
        raise RuntimeError(f"CNBC Harmony {cnbc_sym}: too few bars ({len(series)})")
    sorted_dates = sorted(series.keys())
    return {
        "symbol": cnbc_sym,
        "source": "cnbc_harmony",
        "latest": series[sorted_dates[-1]],
        "prev_close": series[sorted_dates[-2]] if len(sorted_dates) >= 2 else None,
        "timestamp": last_tt,
        "series": series,
    }


def fetch_cboe_equity_or_index_history(cboe_sym: str) -> Dict[str, Any]:
    hist_url = f"https://cdn.cboe.com/api/global/delayed_quotes/charts/historical/{cboe_sym}.json"
    quote_url = f"https://cdn.cboe.com/api/global/delayed_quotes/quotes/{cboe_sym}.json"
    series: Dict[str, float] = {}
    latest_price: Optional[float] = None
    prev_close: Optional[float] = None
    last_time: Optional[str] = None
    last_trade_date: Optional[str] = None
    last_trade_close: Optional[float] = None

    try:
        hist_obj = json.loads(http_get_text(hist_url, timeout=12, retries=2))
        for row in hist_obj.get("data", [])[-360:]:
            d_str = str(row.get("date", "")).strip()
            c_val = parse_cnbc_float(row.get("close"))
            if d_str and c_val is not None and c_val > 0.0:
                try:
                    if dt.date.fromisoformat(d_str).weekday() < 5:
                        series[d_str] = round(c_val, 2)
                except ValueError:
                    continue
    except Exception:
        pass

    try:
        q_obj = json.loads(http_get_text(quote_url, timeout=10, retries=2))
        q_data = q_obj.get("data", {})
        cp = parse_cnbc_float(q_data.get("current_price"))
        pv = parse_cnbc_float(q_data.get("prev_day_close"))
        last_time = str(q_obj.get("timestamp") or q_data.get("last_trade_time") or "")
        if cp is not None and cp > 0.0:
            latest_price = round(cp, 2)
        if pv is not None and pv > 0.0:
            prev_close = round(pv, 2)
        ltt = str(q_data.get("last_trade_time") or "")
        cl = parse_cnbc_float(q_data.get("close"))
        if len(ltt) >= 10 and cl is not None and cl > 0.0:
            last_trade_date = ltt[:10]
            last_trade_close = round(cl, 2)
    except Exception:
        pass

    if last_trade_date and last_trade_close is not None and last_trade_date not in series:
        try:
            if dt.date.fromisoformat(last_trade_date).weekday() < 5:
                series[last_trade_date] = last_trade_close
        except ValueError:
            pass

    if latest_price is None and series:
        latest_price = series[max(series.keys())]

    return {
        "symbol": cboe_sym,
        "source": "cboe_delayed",
        "latest": latest_price,
        "prev_close": prev_close,
        "timestamp": last_time,
        "lastTradeDate": last_trade_date,
        "lastTradeClose": last_trade_close,
        "series": series,
    }


def fetch_yahoo_fallback(
    symbol: str,
    range_str: str = "2y",
    breaker: Optional[YahooCircuitBreaker] = None,
) -> Dict[str, Any]:
    cb = YAHOO_BREAKER if breaker is None else breaker
    if cb.is_open():
        raise RuntimeError(f"Yahoo circuit breaker open; skipping {symbol}")

    encoded = urllib.parse.quote(symbol, safe="")
    text = ""
    last_exc: Optional[Exception] = None
    for host in ("query2.finance.yahoo.com", "query1.finance.yahoo.com"):
        if cb.is_open():
            break
        url = f"https://{host}/v8/finance/chart/{encoded}?range={range_str}&interval=1d"
        try:
            text = http_get_text(url, timeout=8, retries=1)
            break
        except Exception as exc:
            last_exc = exc
            http_err = exc if isinstance(exc, urllib.error.HTTPError) else getattr(exc, "__cause__", None)
            if isinstance(http_err, urllib.error.HTTPError) and http_err.code in (403, 429):
                if cb.record_rate_limit(symbol):
                    break

    if not text:
        raise RuntimeError(f"Yahoo chart fetch failed for {symbol}: {last_exc}")

    payload = json.loads(text)
    result = payload["chart"]["result"][0]
    meta = result.get("meta", {})
    timestamps = result.get("timestamp", [])
    closes = result.get("indicators", {}).get("quote", [{}])[0].get("close", [])
    series: Dict[str, float] = {}
    for ts, c in zip(timestamps, closes):
        if c is None:
            continue
        cf = float(c)
        if not math.isfinite(cf) or cf <= 0.0:
            continue
        d_obj = dt.datetime.fromtimestamp(ts, tz=NY_TZ).date()
        if d_obj.weekday() >= 5:
            continue
        series[d_obj.isoformat()] = round(cf, 2)

    latest_price = parse_cnbc_float(meta.get("regularMarketPrice"))
    if latest_price is not None and latest_price > 0.0:
        latest_price = round(latest_price, 2)
    elif series:
        latest_price = series[max(series.keys())]

    prev_close = parse_cnbc_float(meta.get("chartPreviousClose"))
    return {
        "symbol": symbol,
        "source": "yahoo_fallback",
        "latest": latest_price,
        "prev_close": round(prev_close, 2) if prev_close and prev_close > 0 else None,
        "timestamp": None,
        "series": series,
    }


def fetch_cross_asset_series(
    cnbc_sym: str,
    cboe_sym: str,
    yf_sym: str,
    breaker: Optional[YahooCircuitBreaker] = None,
) -> Dict[str, Any]:
    """Primary: CNBC Harmony 3M.json (~500 bars, 0-day lag).
    Fallback: Cboe delayed_quotes -> YahooCircuitBreaker fallback.
    """
    gap_filled: List[str] = []
    gap_sources: Dict[str, str] = {}
    fallback_notes: List[str] = []

    res: Dict[str, Any] = {
        "symbol": yf_sym,
        "source": "none",
        "latest": None,
        "prev_close": None,
        "timestamp": None,
        "series": {},
    }

    try:
        res = fetch_cnbc_harmony_series(cnbc_sym)
    except Exception as exc:
        fallback_notes.append(f"{yf_sym}:cnbc_harmony_failed")
        print(f"  ! CNBC Harmony failed ({cnbc_sym}): {exc}; falling back to Cboe/Yahoo", file=sys.stderr)

    # If Harmony failed or returned too few bars (<125 needed for 65D + 60D rolling window), supplement via Cboe/Yahoo
    if len(res.get("series", {})) < 125:
        try:
            cb_res = fetch_cboe_equity_or_index_history(cboe_sym)
            for d_str, v in cb_res["series"].items():
                if d_str not in res["series"]:
                    res["series"][d_str] = v
                    gap_filled.append(d_str)
                    gap_sources[d_str] = "cboe_delayed"
            if res["latest"] is None:
                res["latest"] = cb_res["latest"]
            if res["prev_close"] is None:
                res["prev_close"] = cb_res["prev_close"]
            if res["source"] == "none" and cb_res["series"]:
                res["source"] = "cboe_delayed"
                fallback_notes.append(f"{yf_sym}:cboe_delayed_fallback")
        except Exception as exc:
            print(f"  ! Cboe fallback failed ({cboe_sym}): {exc}", file=sys.stderr)

    if len(res.get("series", {})) < 125:
        try:
            yf_res = fetch_yahoo_fallback(yf_sym, range_str="2y", breaker=breaker)
            for d_str, v in yf_res["series"].items():
                if d_str not in res["series"]:
                    res["series"][d_str] = v
                    gap_filled.append(d_str)
                    gap_sources[d_str] = "yahoo_fallback"
            if res["latest"] is None:
                res["latest"] = yf_res["latest"]
            if res["prev_close"] is None:
                res["prev_close"] = yf_res["prev_close"]
            if res["source"] == "none" and yf_res["series"]:
                res["source"] = "yahoo_fallback"
                fallback_notes.append(f"{yf_sym}:yahoo_fallback")
        except Exception as exc:
            print(f"  ! Yahoo fallback failed ({yf_sym}): {exc}", file=sys.stderr)

    res["gapFilledDates"] = sorted(gap_filled)
    res["gapFillSources"] = gap_sources
    res["fallbackNotes"] = fallback_notes
    return res


def _fetch_single_pc_day(d_str: str) -> Optional[Dict[str, Any]]:
    url = f"https://cdn.cboe.com/data/us/options/market_statistics/daily/{d_str}_daily_options"
    try:
        # 403/404 fast-fail immediately with 0 retries, 0 sleep inside http_get_cached
        raw = http_get_text(url, timeout=8, retries=1)
        obj = json.loads(raw)
        ratios = {item["name"].strip().upper(): item["value"] for item in obj.get("ratios", [])}
        eq = float(ratios.get("EQUITY PUT/CALL RATIO", 0) or 0)
        tot = float(ratios.get("TOTAL PUT/CALL RATIO", 0) or 0)
        idx = float(ratios.get("INDEX PUT/CALL RATIO", 0) or 0)
        spx = float(ratios.get("SPX + SPXW + SPXO PUT/CALL RATIO", 0) or 0)
        vix_pc = float(ratios.get("CBOE VOLATILITY INDEX (VIX) PUT/CALL RATIO", 0) or 0)
        if eq > 0 and tot > 0 and idx > 0:
            return {
                "date": d_str,
                "pcEquity": round(eq, 2),
                "pcTotal": round(tot, 2),
                "pcIndex": round(idx, 2),
                "pcSpx": round(spx, 2) if spx > 0 else round(idx, 2),
                "pcVix": round(vix_pc, 2) if vix_pc > 0 else None,
            }
    except Exception:
        return None
    return None


def compute_pc_dates_to_fetch(
    anchor_date: dt.date,
    prev_pc_history: Optional[List[Dict[str, Any]]] = None,
    max_days_back: int = 16,
) -> Tuple[Dict[str, Dict[str, Any]], List[str]]:
    """Return (immutable_prev_by_date, dates_to_fetch).
    Warm start: reuses settled immutable P/C dates and fetches only missing recent 1-2 weekdays.
    Cold start: fetches weekdays across max_days_back (16 calendar days).
    """
    prev_map: Dict[str, Dict[str, Any]] = {}
    for rec in (prev_pc_history or []):
        if isinstance(rec, dict) and rec.get("date") and rec.get("pcEquity"):
            prev_map[str(rec["date"])] = dict(rec)

    candidate_weekdays = [
        (anchor_date - dt.timedelta(days=offset)).isoformat()
        for offset in range(max_days_back)
        if (anchor_date - dt.timedelta(days=offset)).weekday() < 5
    ]

    if len(prev_map) >= 5:
        max_prev = max(prev_map.keys())
        try:
            gap = (anchor_date - dt.date.fromisoformat(max_prev)).days
        except ValueError:
            gap = 999
        if gap <= 6:
            # Warm start: only fetch missing recent weekdays up to anchor_date (typically 1-2 days)
            missing = [d for d in candidate_weekdays if d > max_prev]
            if not missing and anchor_date.isoformat() not in prev_map:
                missing = candidate_weekdays[:1]
            return prev_map, missing[:3]

    # Cold start: fetch any missing weekdays in the 16-day lookback window
    missing_cold = [d for d in candidate_weekdays if d not in prev_map]
    return prev_map, missing_cold


def fetch_cboe_put_call_history(
    anchor_date: dt.date,
    prev_pc_history: Optional[List[Dict[str, Any]]] = None,
    max_days_back: int = 16,
) -> List[Dict[str, Any]]:
    prev_map, to_fetch = compute_pc_dates_to_fetch(anchor_date, prev_pc_history, max_days_back)
    if to_fetch:
        with ThreadPoolExecutor(max_workers=min(6, len(to_fetch))) as pool:
            for res in pool.map(_fetch_single_pc_day, to_fetch):
                if res is not None:
                    prev_map[res["date"]] = res
    records = sorted(prev_map.values(), key=lambda r: r["date"])
    return records[-10:]


# =============================================================================
# 4. First-Principles Pure-Python BSM Option Chain Engine
# =============================================================================

def norm_pdf(x: float) -> float:
    if x < -10.0 or x > 10.0:
        return 0.0
    return INV_SQRT_2PI * math.exp(-0.5 * x * x)


def norm_cdf(x: float) -> float:
    return 0.5 * math.erfc(-x / SQRT_2)


def _bs_d1_d2(
    S: float, K: float, T: float, r: float, q: float, sigma: float
) -> Tuple[float, float, float]:
    sig_sqrt_t = sigma * math.sqrt(T)
    d1 = (math.log(S / K) + (r - q + 0.5 * sigma * sigma) * T) / sig_sqrt_t
    d2 = d1 - sig_sqrt_t
    return d1, d2, sig_sqrt_t


def bs_delta(
    S: float, K: float, T: float, r: float, q: float, sigma: float, is_call: bool
) -> float:
    if S <= 0.0 or K <= 0.0 or T <= 0.0 or sigma <= 0.0:
        return 0.0
    d1, _, _ = _bs_d1_d2(S, K, T, r, q, sigma)
    disc_q = math.exp(-q * T)
    return disc_q * norm_cdf(d1) if is_call else -disc_q * norm_cdf(-d1)


def bs_gamma(S: float, K: float, T: float, r: float, q: float, sigma: float) -> float:
    if S <= 0.0 or K <= 0.0 or T <= 0.0 or sigma <= 0.0:
        return 0.0
    d1, _, sig_sqrt_t = _bs_d1_d2(S, K, T, r, q, sigma)
    return math.exp(-q * T) * norm_pdf(d1) / (S * sig_sqrt_t)


def bs_vanna(S: float, K: float, T: float, r: float, q: float, sigma: float) -> float:
    """∂Delta/∂sigma = ∂Vega/∂S = -exp(-qT) * phi(d1) * d2 / sigma."""
    if S <= 0.0 or K <= 0.0 or T <= 0.0 or sigma <= 0.0:
        return 0.0
    d1, d2, _ = _bs_d1_d2(S, K, T, r, q, sigma)
    return -math.exp(-q * T) * norm_pdf(d1) * d2 / sigma


def bs_charm(
    S: float, K: float, T: float, r: float, q: float, sigma: float, is_call: bool
) -> float:
    """∂Delta/∂t = -∂Delta/∂T (annualized change in delta per year passing)."""
    if S <= 0.0 or K <= 0.0 or T <= 0.0 or sigma <= 0.0:
        return 0.0
    d1, d2, sig_sqrt_t = _bs_d1_d2(S, K, T, r, q, sigma)
    disc_q = math.exp(-q * T)
    common = disc_q * norm_pdf(d1) * (2.0 * (r - q) * T - d2 * sig_sqrt_t) / (2.0 * T * sig_sqrt_t)
    if is_call:
        return q * disc_q * norm_cdf(d1) - common
    return -q * disc_q * norm_cdf(-d1) - common


def bs_speed(S: float, K: float, T: float, r: float, q: float, sigma: float) -> float:
    """∂Gamma/∂S = -(Gamma / S) * (d1 / (sigma * sqrt(T)) + 1)."""
    if S <= 0.0 or K <= 0.0 or T <= 0.0 or sigma <= 0.0:
        return 0.0
    d1, _, sig_sqrt_t = _bs_d1_d2(S, K, T, r, q, sigma)
    g = math.exp(-q * T) * norm_pdf(d1) / (S * sig_sqrt_t)
    return -(g / S) * (d1 / sig_sqrt_t + 1.0)


def parse_cboe_trade_time_et(last_trade_time: str, fallback_ts: str = "") -> dt.datetime:
    """Parse Cboe last_trade_time into America/New_York aware datetime."""
    for raw, assume_utc in ((last_trade_time, False), (fallback_ts, True)):
        s = (raw or "").strip()
        if not s:
            continue
        s_norm = s.replace(" ", "T")
        if s_norm.endswith("Z"):
            s_norm = s_norm[:-1] + "+00:00"
        try:
            parsed = dt.datetime.fromisoformat(s_norm)
            if parsed.tzinfo is None:
                parsed = parsed.replace(tzinfo=dt.timezone.utc if assume_utc else NY_TZ)
            return parsed.astimezone(NY_TZ)
        except ValueError:
            continue
    return dt.datetime.now(NY_TZ)


def is_expired_contract(exp_date: dt.date, trade_dt_et: dt.datetime) -> bool:
    trade_date = trade_dt_et.date()
    if exp_date < trade_date:
        return True
    if exp_date == trade_date:
        cutoff_min = 13 * 60 + 15 if is_us_early_close(trade_date) else 16 * 60
        now_min = trade_dt_et.hour * 60 + trade_dt_et.minute
        if now_min >= cutoff_min:
            return True
    return False


def calibrate_r_q_pcp(
    spot: float,
    pcp_pairs: Dict[Tuple[str, dt.date, float], Dict[str, float]],
    trade_dt_et: dt.datetime,
    default_r: float,
    default_q: float,
) -> Tuple[float, float, int]:
    """Calibrate median (r, q) via Put-Call Parity C - P = S*exp(-qT) - K*exp(-rT)
    on liquid 20-180 DTE ATM options (0.95*S <= K <= 1.05*S).
    """
    by_exp: Dict[Tuple[str, dt.date], List[Tuple[float, float]]] = defaultdict(list)
    for (root, exp_date, strike), sides in pcp_pairs.items():
        if "C" not in sides or "P" not in sides:
            continue
        dte = (exp_date - trade_dt_et.date()).days
        if not (20 <= dte <= 180):
            continue
        if not (0.95 * spot <= strike <= 1.05 * spot):
            continue
        by_exp[(root, exp_date)].append((strike, sides["C"] - sides["P"]))

    r_samples: List[float] = []
    q_samples: List[float] = []
    for (_root, exp_date), pts in by_exp.items():
        if len(pts) < 2:
            continue
        pts.sort(key=lambda x: x[0])
        exp_close_et = dt.datetime(exp_date.year, exp_date.month, exp_date.day, 16, 0, tzinfo=NY_TZ)
        T = (exp_close_et - trade_dt_et).total_seconds() / (365.0 * 86400.0)
        if T <= 0.04:
            continue
        # OLS on y = C - P = a - b * K => b = -slope = exp(-rT), a = intercept = S*exp(-qT)
        n = float(len(pts))
        mean_k = sum(k for k, _ in pts) / n
        mean_y = sum(y for _, y in pts) / n
        sxx = sum((k - mean_k) ** 2 for k, _ in pts)
        if sxx < (0.005 * spot) ** 2:
            continue
        sxy = sum((k - mean_k) * (y - mean_y) for k, y in pts)
        b = -(sxy / sxx)
        a = mean_y + b * mean_k
        if b <= 0.5 or b >= 1.1 or a <= 0.5 * spot or a >= 1.1 * spot:
            continue
        r_est = -math.log(b) / T
        q_est = -math.log(a / spot) / T
        if -0.02 <= r_est <= 0.12 and -0.02 <= q_est <= 0.08:
            r_samples.append(r_est)
            q_samples.append(q_est)

    if len(r_samples) >= 3:
        r_med = clamp(statistics.median(r_samples), 0.0, 0.10)
        q_med = clamp(statistics.median(q_samples), 0.0, 0.05)
        return round(r_med, 5), round(q_med, 5), len(r_samples)
    return default_r, default_q, len(r_samples)


def _solve_spot_grid_flip(
    spot: float,
    tuples: List[Tuple[float, float, float, float]],
    lo_mult: float = 0.88,
    hi_mult: float = 1.12,
    n_grid: int = 49,
    n_bisect: int = 25,
) -> Tuple[Optional[float], bool]:
    """Evaluate sum(GEX(S*)) across 49 grid points in [0.88*S, 1.12*S] + 25-step bisection.
    Each tuple is (weight, log_K, drift_T, inv_sig_sqrt_T) where
    weight = sign * oi * 100 * exp(-qT) / (iv * sqrt(T)) * INV_SQRT_2PI * 0.01 / 1e9.
    """
    if not tuples:
        return None, False

    def eval_gex(s_star: float) -> float:
        log_s = math.log(s_star)
        acc = 0.0
        for w, log_k, drift_t, inv_sst in tuples:
            d1 = (log_s - log_k + drift_t) * inv_sst
            if -6.5 < d1 < 6.5:
                acc += w * math.exp(-0.5 * d1 * d1)
        return s_star * acc

    s_lo = spot * lo_mult
    s_hi = spot * hi_mult
    step = (s_hi - s_lo) / float(n_grid - 1)
    grid_s = [s_lo + i * step for i in range(n_grid)]
    grid_g = [eval_gex(s) for s in grid_s]

    # Prefer negative->positive crossing closest to spot; fallback to any sign crossing closest to spot
    neg_to_pos: List[Tuple[float, float, float]] = []
    any_cross: List[Tuple[float, float, float]] = []
    for i in range(1, n_grid):
        g0, g1 = grid_g[i - 1], grid_g[i]
        s0, s1 = grid_s[i - 1], grid_s[i]
        mid = 0.5 * (s0 + s1)
        if g0 <= 0.0 < g1:
            neg_to_pos.append((abs(mid - spot), s0, s1))
        elif (g0 <= 0.0 < g1) or (g1 <= 0.0 < g0):
            any_cross.append((abs(mid - spot), s0, s1))

    candidates = neg_to_pos or any_cross
    if not candidates:
        return None, False

    _, a, b = min(candidates, key=lambda x: x[0])
    ga = eval_gex(a)
    for _ in range(n_bisect):
        mid = 0.5 * (a + b)
        gm = eval_gex(mid)
        if (ga <= 0.0 and gm <= 0.0) or (ga > 0.0 and gm > 0.0):
            a, ga = mid, gm
        else:
            b = mid
    return round(0.5 * (a + b), 2), True


def _interp_linear(points: List[Tuple[float, float]], target_x: float) -> Optional[float]:
    if not points:
        return None
    pts = sorted(points, key=lambda p: p[0])
    if target_x <= pts[0][0]:
        return pts[0][1]
    if target_x >= pts[-1][0]:
        return pts[-1][1]
    for i in range(1, len(pts)):
        x0, y0 = pts[i - 1]
        x1, y1 = pts[i]
        if x0 <= target_x <= x1:
            if abs(x1 - x0) < 1e-12:
                return 0.5 * (y0 + y1)
            w = (target_x - x0) / (x1 - x0)
            return y0 + w * (y1 - y0)
    return None


def _compute_vol_surface(
    spot: float,
    exp_smiles: Dict[dt.date, Dict[str, List[Tuple[float, float]]]],
    trade_dt_et: dt.datetime,
    cboe_iv30_raw: Optional[float],
) -> Dict[str, Optional[float]]:
    """Build intraday vol surface directly from chain options:
    iv7d, iv14d, iv30d, cboeIv30, iv60d, iv90d, term30_90, skew25d (25P-25C), tail10d (10P-ATM), bf25d.
    """
    atm_var_pts: List[Tuple[float, float]] = []  # (T_days, total_variance = iv^2 * T_years)
    skew25_pts: List[Tuple[float, float]] = []
    tail10_pts: List[Tuple[float, float]] = []
    bf25_pts: List[Tuple[float, float]] = []

    for exp_date, smile in sorted(exp_smiles.items()):
        exp_close_et = dt.datetime(exp_date.year, exp_date.month, exp_date.day, 16, 0, tzinfo=NY_TZ)
        t_days = (exp_close_et - trade_dt_et).total_seconds() / 86400.0
        if t_days < 0.25 or t_days > 365.0:
            continue
        t_years = t_days / 365.0

        atm_iv = _interp_linear(smile["atm"], spot)
        if atm_iv is not None and 0.02 <= atm_iv <= 3.5:
            atm_var_pts.append((t_days, (atm_iv ** 2) * t_years))

        if 12.0 <= t_days <= 90.0:
            iv_25p = _interp_linear(smile["put_delta"], -0.25)
            iv_25c = _interp_linear(smile["call_delta"], 0.25)
            iv_10p = _interp_linear(smile["put_delta"], -0.10)
            if iv_25p is not None and iv_25c is not None:
                skew25_pts.append((t_days, (iv_25p - iv_25c) * 100.0))
                if atm_iv is not None:
                    bf25_pts.append((t_days, (0.5 * (iv_25p + iv_25c) - atm_iv) * 100.0))
            if iv_10p is not None and atm_iv is not None:
                tail10_pts.append((t_days, (iv_10p - atm_iv) * 100.0))

    def tenor_iv(days: float) -> Optional[float]:
        w = _interp_linear(atm_var_pts, days)
        if w is None or w <= 0.0:
            return None
        return round(math.sqrt(w / (days / 365.0)) * 100.0, 2)

    iv7d = tenor_iv(7.0)
    iv14d = tenor_iv(14.0)
    iv30d = tenor_iv(30.0)
    iv60d = tenor_iv(60.0)
    iv90d = tenor_iv(90.0)

    cboe_iv30: Optional[float] = None
    if cboe_iv30_raw is not None and cboe_iv30_raw > 0.0:
        cboe_iv30 = round(cboe_iv30_raw * 100.0 if cboe_iv30_raw < 3.0 else cboe_iv30_raw, 2)

    term30_90 = round(iv30d / iv90d, 3) if (iv30d and iv90d and iv90d > 0) else None
    skew25d = _interp_linear(skew25_pts, 30.0)
    tail10d = _interp_linear(tail10_pts, 30.0)
    bf25d = _interp_linear(bf25_pts, 30.0)

    return {
        "iv7d": iv7d,
        "iv14d": iv14d,
        "iv30d": iv30d,
        "cboeIv30": cboe_iv30,
        "iv60d": iv60d,
        "iv90d": iv90d,
        "term30_90": term30_90,
        "skew25d": round(skew25d, 2) if skew25d is not None else None,
        "tail10d": round(tail10d, 2) if tail10d is not None else None,
        "bf25d": round(bf25d, 2) if bf25d is not None else None,
    }


def _dte_bucket_name(dte: int) -> str:
    if dte <= 1:
        return "0-1DTE"
    if dte <= 7:
        return "2-7DTE"
    if dte <= 45:
        return "8-45DTE"
    if dte <= 90:
        return "46-90DTE"
    return ">90DTE"


DTE_BUCKET_ORDER = ("0-1DTE", "2-7DTE", "8-45DTE", "46-90DTE", ">90DTE")


def _analyze_option_chain(
    payload: Dict[str, Any],
    symbol: str,
    option_re: re.Pattern[str],
    default_q: float,
    full_detail: bool = True,
) -> Dict[str, Any]:
    data = payload["data"]
    spot = float(data["current_price"])
    last_trade_time = str(data.get("last_trade_time") or payload.get("timestamp") or "")
    trade_dt_et = parse_cboe_trade_time_et(last_trade_time, str(payload.get("timestamp") or ""))
    trade_date = trade_dt_et.date()

    # Pass 1: parse contracts, filter expired 0DTE, collect Put-Call Parity ATM pairs
    parsed_opts: List[Tuple[str, dt.date, str, str, float, float, float, float, float, float, float]] = []
    pcp_pairs: Dict[Tuple[str, dt.date, float], Dict[str, float]] = defaultdict(dict)

    for opt in data.get("options", []):
        m = option_re.match(str(opt.get("option") or ""))
        if not m:
            continue
        root, exp_yymmdd, cp, strike_raw = m.groups()
        try:
            exp_date = dt.date(2000 + int(exp_yymmdd[:2]), int(exp_yymmdd[2:4]), int(exp_yymmdd[4:6]))
        except ValueError:
            continue
        if is_expired_contract(exp_date, trade_dt_et):
            continue

        strike = int(strike_raw) / 1000.0
        if strike <= 0.0:
            continue
        oi = float(opt.get("open_interest") or 0.0)
        vol = float(opt.get("volume") or 0.0)
        iv = float(opt.get("iv") or 0.0)
        cboe_gamma = float(opt.get("gamma") or 0.0)
        bid = float(opt.get("bid") or 0.0)
        ask = float(opt.get("ask") or 0.0)
        theo = float(opt.get("theo") or 0.0)

        # Collect liquid ATM mid quotes (or after-hours/weekend theo fallback) for Put-Call Parity calibration
        if 0.95 * spot <= strike <= 1.05 * spot:
            mid = 0.5 * (bid + ask) if (bid > 0.0 and ask >= bid) else 0.0
            if mid > 0.0 and (ask - bid) / mid <= 0.25:
                pcp_pairs[(root, exp_date, strike)][cp] = mid
            elif theo > 0.0:
                pcp_pairs[(root, exp_date, strike)][cp] = theo

        # Do NOT drop gamma==0 when iv > 0!
        has_iv = 0.005 <= iv <= 5.0
        if (oi <= 0.0 and vol <= 0.0) or (not has_iv and cboe_gamma <= 0.0):
            continue

        parsed_opts.append((root, exp_date, exp_yymmdd, cp, strike, oi, vol, iv if has_iv else 0.0, cboe_gamma, bid, ask))

    r_cal, q_cal, pcp_n = calibrate_r_q_pcp(spot, pcp_pairs, trade_dt_et, DEFAULT_RISK_FREE, default_q)

    # Pass 2: compute exact BSM Gamma, Vanna, Charm, Speed, Walls, Box-Stripped OI, DTE buckets, Vol Surface
    strike_call_gex: Dict[float, float] = defaultdict(float)
    strike_put_gex: Dict[float, float] = defaultdict(float)
    tac_call_gex: Dict[float, float] = defaultdict(float)
    tac_put_gex: Dict[float, float] = defaultdict(float)

    # Box-stripping accumulator keyed by (root, exp_yymmdd, strike) -> [call_oi, put_oi, gamma, dte]
    box_pairs: Dict[Tuple[str, str, float], List[float]] = {}

    exp_abs_gex: Dict[str, float] = defaultdict(float)
    exp_net_gex: Dict[str, float] = defaultdict(float)

    bucket_oi_abs: Dict[str, float] = defaultdict(float)
    bucket_oi_net: Dict[str, float] = defaultdict(float)
    bucket_vol_abs: Dict[str, float] = defaultdict(float)
    bucket_vol_net: Dict[str, float] = defaultdict(float)

    # Compact tuples for exact spot-grid zero-gamma flip
    flip_tuples_all: List[Tuple[float, float, float, float]] = []
    flip_tuples_tac: List[Tuple[float, float, float, float]] = []
    log_spot = math.log(spot)

    exp_smiles: Dict[dt.date, Dict[str, List[Tuple[float, float]]]] = defaultdict(
        lambda: {"atm": [], "put_delta": [], "call_delta": []}
    )

    total_call_gex = 0.0
    total_put_gex = 0.0
    total_net_vanna_raw = 0.0
    total_net_charm_raw = 0.0
    total_net_speed_raw = 0.0
    active_contracts = 0

    for root, exp_date, exp_yymmdd, cp, strike, oi, vol, iv, cboe_gamma, bid, ask in parsed_opts:
        dte = (exp_date - trade_date).days
        close_hr = 13 if is_us_early_close(exp_date) else 16
        close_mn = 15 if is_us_early_close(exp_date) else 0
        exp_close_et = dt.datetime(exp_date.year, exp_date.month, exp_date.day, close_hr, close_mn, tzinfo=NY_TZ)
        secs_rem = (exp_close_et - trade_dt_et).total_seconds()
        # Minimum 5 trading minutes so 0DTE intraday T > 0
        T = max(300.0 / (365.0 * 86400.0), secs_rem / (365.0 * 86400.0))

        is_call = (cp == "C")
        sign = 1.0 if is_call else -1.0

        if iv > 0.0:
            gamma = bs_gamma(spot, strike, T, r_cal, q_cal, iv)
            delta = bs_delta(spot, strike, T, r_cal, q_cal, iv, is_call)
            vanna = bs_vanna(spot, strike, T, r_cal, q_cal, iv)
            charm = bs_charm(spot, strike, T, r_cal, q_cal, iv, is_call)
            speed = bs_speed(spot, strike, T, r_cal, q_cal, iv)
        else:
            gamma = cboe_gamma
            delta = 0.5 if is_call else -0.5
            vanna = 0.0
            charm = 0.0
            speed = 0.0

        if gamma <= 0.0 and iv <= 0.0:
            continue

        # Collect vol surface points from active quotes
        if iv > 0.0 and (bid > 0.0 or oi >= 10.0 or vol >= 5.0):
            sm = exp_smiles[exp_date]
            if 0.94 * spot <= strike <= 1.06 * spot:
                sm["atm"].append((strike, iv))
            if not is_call and -0.45 <= delta <= -0.04:
                sm["put_delta"].append((delta, iv))
            elif is_call and 0.04 <= delta <= 0.45:
                sm["call_delta"].append((delta, iv))

        b_name = _dte_bucket_name(dte)

        # Volume-based |GEX| share across DTE buckets
        if vol > 0.0 and gamma > 0.0:
            vgex_b = vol * 100.0 * gamma * (spot ** 2) * 0.01 / 1e9
            bucket_vol_abs[b_name] += vgex_b
            bucket_vol_net[b_name] += sign * vgex_b

        if oi <= 0.0:
            continue

        active_contracts += 1
        gex_b = oi * 100.0 * gamma * (spot ** 2) * 0.01 / 1e9
        exp_abs_gex[exp_yymmdd] += gex_b
        exp_net_gex[exp_yymmdd] += sign * gex_b

        bucket_oi_abs[b_name] += gex_b
        bucket_oi_net[b_name] += sign * gex_b

        if is_call:
            strike_call_gex[strike] += gex_b
            total_call_gex += gex_b
        else:
            strike_put_gex[strike] -= gex_b
            total_put_gex -= gex_b

        # Tactical walls: DTE <= 45, 0.10 <= |delta| <= 0.85, strict K <= S / K >= S
        abs_d = abs(delta)
        if dte <= 45 and 0.10 <= abs_d <= 0.85:
            if is_call and strike >= spot:
                tac_call_gex[strike] += gex_b
            elif (not is_call) and strike <= spot:
                tac_put_gex[strike] -= gex_b

        # Track OI pairs for Box-Stripped Walls
        box_key = (root, exp_yymmdd, strike)
        rec = box_pairs.get(box_key)
        if rec is None:
            box_pairs[box_key] = [oi if is_call else 0.0, oi if not is_call else 0.0, gamma, float(dte)]
        else:
            if is_call:
                rec[0] += oi
            else:
                rec[1] += oi
            if gamma > rec[2]:
                rec[2] = gamma

        # Exact BSM Vanna ($B per +1 vol pt), Charm ($B/day), Speed ($B per +1% S)
        if iv > 0.0:
            # Dealer hedge flow = -sign * OI * 100 * S * dDelta_option
            total_net_vanna_raw += -sign * oi * 100.0 * spot * vanna * 0.01 / 1e9
            total_net_charm_raw += -sign * oi * 100.0 * spot * charm * (1.0 / 365.0) / 1e9
            # d(GEX)/dS * (0.01 * S) = sign * OI * 100 * (speed * S + 2 * gamma) * S^2 * 1e-4 / 1e9
            total_net_speed_raw += sign * oi * 100.0 * (speed * spot + 2.0 * gamma) * (spot ** 2) * 1e-4 / 1e9

            # Compact tuple for exact spot-grid zero-gamma flip (filter only far-wing negligible contracts)
            sst = iv * math.sqrt(T)
            log_k = math.log(strike)
            if abs(log_spot - log_k) <= 0.16 + 6.5 * sst:
                w = sign * oi * 100.0 * math.exp(-q_cal * T) / sst * INV_SQRT_2PI * 0.01 / 1e9
                drift_t = (r_cal - q_cal + 0.5 * iv * iv) * T
                tup = (w, log_k, drift_t, 1.0 / sst)
                flip_tuples_all.append(tup)
                if dte <= 45:
                    flip_tuples_tac.append(tup)

    # Box-Stripped Walls (OI - min(C_OI, P_OI) per (root, exp, K))
    box_call_gex: Dict[float, float] = defaultdict(float)
    box_put_gex: Dict[float, float] = defaultdict(float)
    for (_root, _exp, strike), (c_oi, p_oi, gamma, dte_f) in box_pairs.items():
        if gamma <= 0.0:
            continue
        matched = min(c_oi, p_oi)
        net_c = c_oi - matched
        net_p = p_oi - matched
        if dte_f <= 45.0:
            if net_c > 0.0 and strike >= spot:
                box_call_gex[strike] += net_c * 100.0 * gamma * (spot ** 2) * 0.01 / 1e9
            if net_p > 0.0 and strike <= spot:
                box_put_gex[strike] -= net_p * 100.0 * gamma * (spot ** 2) * 0.01 / 1e9

    raw_net_gex = total_call_gex + total_put_gex
    effective_dealer_gamma = round(raw_net_gex * DEALER_FLOW_SCALING, 2)

    # Walls: strict K <= S for Put Wall, K >= S for Call Wall
    near_strikes = sorted(
        k for k in (set(strike_call_gex.keys()) | set(strike_put_gex.keys()))
        if spot * 0.80 <= k <= spot * 1.20
    )
    put_cands_all = [k for k in near_strikes if k <= spot] or near_strikes
    call_cands_all = [k for k in near_strikes if spot <= k <= spot * 1.12] or [
        k for k in near_strikes if k >= spot
    ] or near_strikes

    fallback_put_wall = min(put_cands_all, key=lambda k: strike_put_gex.get(k, 0.0)) if put_cands_all else round(spot * 0.97, 0)
    fallback_call_wall = max(call_cands_all, key=lambda k: strike_call_gex.get(k, 0.0)) if call_cands_all else round(spot * 1.03, 0)

    tactical_put_wall = min(tac_put_gex.keys(), key=lambda k: tac_put_gex[k]) if tac_put_gex else fallback_put_wall
    tactical_call_wall = max(tac_call_gex.keys(), key=lambda k: tac_call_gex[k]) if tac_call_gex else fallback_call_wall

    box_put_wall = min(box_put_gex.keys(), key=lambda k: box_put_gex[k]) if box_put_gex else tactical_put_wall
    box_call_wall = max(box_call_gex.keys(), key=lambda k: box_call_gex[k]) if box_call_gex else tactical_call_wall

    # Primary putWall / callWall use tactical walls (free of far-dated LEAP/box noise)
    put_wall = tactical_put_wall
    call_wall = tactical_call_wall

    # Vol surface
    vol_surface = _compute_vol_surface(spot, exp_smiles, trade_dt_et, parse_cnbc_float(data.get("iv30")))
    iv30_for_sigma = vol_surface["iv30d"] or vol_surface["cboeIv30"] or 20.0

    # Exact Spot-Grid Zero-Gamma Flip (Full & Tactical DTE<=45)
    flip_exact, flip_in_grid = _solve_spot_grid_flip(spot, flip_tuples_all)
    tac_flip_exact, tac_flip_in_grid = _solve_spot_grid_flip(spot, flip_tuples_tac)

    # Strike buckets (50pt for SPX, adaptive for equities)
    buckets: List[Dict[str, Any]] = []
    if full_detail:
        bucket_step = 50
        min_b = int(math.floor((spot * 0.90) / bucket_step) * bucket_step)
        max_b = int(math.ceil((spot * 1.08) / bucket_step) * bucket_step)
        for b in range(min_b, max_b + bucket_step, bucket_step):
            c_sum = sum(v for k, v in strike_call_gex.items() if b - bucket_step / 2 <= k < b + bucket_step / 2)
            p_sum = sum(v for k, v in strike_put_gex.items() if b - bucket_step / 2 <= k < b + bucket_step / 2)
            net_b = c_sum + p_sum
            buckets.append(
                {
                    "strike": b,
                    "callGex": round(c_sum * DEALER_FLOW_SCALING, 3),
                    "putGex": round(p_sum * DEALER_FLOW_SCALING, 3),
                    "netGex": round(net_b * DEALER_FLOW_SCALING, 3),
                    "rawNetGex": round(net_b, 2),
                }
            )

    if flip_exact is not None:
        flip_strike = round(flip_exact, 1)
    else:
        # Fallback if entire [0.88S, 1.12S] grid has same sign
        pos_buckets = [b["strike"] for b in buckets if b["netGex"] > 0]
        if effective_dealer_gamma < 0:
            flip_strike = float(min(pos_buckets)) if pos_buckets else round(spot * 1.08, 1)
        else:
            flip_strike = round(spot * 0.92, 1)

    tactical_flip = tac_flip_exact if tac_flip_exact is not None else flip_strike

    spot_vs_flip_pct = round(((spot - flip_strike) / flip_strike) * 100.0, 2) if flip_strike else 0.0
    one_day_sigma_pts = spot * (iv30_for_sigma / 100.0) / SQRT_252
    spot_vs_flip_sigma1d = round((spot - flip_strike) / one_day_sigma_pts, 2) if one_day_sigma_pts > 0 else 0.0

    # DTE buckets (OI & Volume |GEX| share)
    tot_oi_abs = sum(bucket_oi_abs.values()) or 1.0
    tot_vol_abs = sum(bucket_vol_abs.values()) or 1.0
    dte_buckets: List[Dict[str, Any]] = []
    for bn in DTE_BUCKET_ORDER:
        dte_buckets.append(
            {
                "bucket": bn,
                "oiSharePct": round((bucket_oi_abs[bn] / tot_oi_abs) * 100.0, 1),
                "volSharePct": round((bucket_vol_abs[bn] / tot_vol_abs) * 100.0, 1),
                "oiEffNetGamma": round(bucket_oi_net[bn] * DEALER_FLOW_SCALING, 2),
                "volEffNetGamma": round(bucket_vol_net[bn] * DEALER_FLOW_SCALING, 2),
            }
        )

    near_term_oi_share = round(((bucket_oi_abs["0-1DTE"] + bucket_oi_abs["2-7DTE"]) / tot_oi_abs) * 100.0, 1)
    near_term_vol_share = round(((bucket_vol_abs["0-1DTE"] + bucket_vol_abs["2-7DTE"]) / tot_vol_abs) * 100.0, 1)

    sorted_exps = sorted(exp_abs_gex.items(), key=lambda x: x[0])
    total_abs = sum(exp_abs_gex.values()) or 1.0
    nearest_exp = sorted_exps[0][0] if sorted_exps else ""
    exp_breakdown = [
        {
            "expiry": f"20{e[:2]}-{e[2:4]}-{e[4:6]}",
            "sharePct": round((v / total_abs) * 100.0, 1),
            "effNetGamma": round(exp_net_gex[e] * DEALER_FLOW_SCALING, 2),
        }
        for e, v in sorted_exps[:6]
    ]

    est_vanna_b = round(total_net_vanna_raw * DEALER_FLOW_SCALING, 2)
    est_charm_b = round(total_net_charm_raw * DEALER_FLOW_SCALING, 2)
    est_speed_b = round(total_net_speed_raw * DEALER_FLOW_SCALING, 2)

    if not full_detail:
        return {
            "symbol": symbol,
            "lastTradeTime": last_trade_time,
            "spot": round(spot, 2),
            "activeContracts": active_contracts,
            "calibratedR": r_cal,
            "calibratedQ": q_cal,
            "iv30": vol_surface["iv30d"] or vol_surface["cboeIv30"],
            "iv7d": vol_surface["iv7d"],
            "iv90d": vol_surface["iv90d"],
            "skew25d": vol_surface["skew25d"],
            "tail10d": vol_surface["tail10d"],
            "effectiveDealerGammaB": effective_dealer_gamma,
            "gammaFlipStrike": flip_strike,
            "flipExact": flip_exact,
            "tacticalFlipStrike": tactical_flip,
            "spotVsFlipPct": spot_vs_flip_pct,
            "spotVsFlipSigma1d": spot_vs_flip_sigma1d,
            "putWall": put_wall,
            "callWall": call_wall,
            "estVannaPerVolPtB": est_vanna_b,
            "estCharmPerDayB": est_charm_b,
        }

    return {
        "timestamp": payload.get("timestamp"),
        "lastTradeTime": last_trade_time,
        "chainSpot": round(spot, 2),
        "spot": round(spot, 2),
        "activeContracts": active_contracts,
        "calibratedR": r_cal,
        "calibratedQ": q_cal,
        "pcpCalibrationExpiries": pcp_n,
        "rawNetGexB": round(raw_net_gex, 1),
        "rawCallGexB": round(total_call_gex, 1),
        "rawPutGexB": round(total_put_gex, 1),
        "effectiveDealerGammaB": effective_dealer_gamma,
        "dealerScalingFactor": DEALER_FLOW_SCALING,
        "gammaFlipStrike": flip_strike,
        "flipExact": flip_exact,
        "flipInGrid": flip_in_grid,
        "tacticalFlipStrike": tactical_flip,
        "tacticalFlipInGrid": tac_flip_in_grid,
        "spotVsFlipPct": spot_vs_flip_pct,
        "spotVsFlipSigma1d": spot_vs_flip_sigma1d,
        "putWall": put_wall,
        "callWall": call_wall,
        "tacticalPutWall": tactical_put_wall,
        "tacticalCallWall": tactical_call_wall,
        "boxStrippedPutWall": box_put_wall,
        "boxStrippedCallWall": box_call_wall,
        "nearestExpiry": f"20{nearest_exp[:2]}-{nearest_exp[2:4]}-{nearest_exp[4:6]}" if nearest_exp else None,
        "nearTermGammaSharePct": near_term_oi_share,
        "nearTermVolGammaSharePct": near_term_vol_share,
        "estVannaPerVolPtB": est_vanna_b,
        "estCharmPerDayB": est_charm_b,
        "estSpeedPer1PctB": est_speed_b,
        "volSurface": vol_surface,
        "dteBuckets": dte_buckets,
        "strikeBuckets": buckets,
        "expiryBreakdown": exp_breakdown,
    }


def compute_spx_chain_metrics(payload: Optional[Dict[str, Any]] = None) -> Dict[str, Any]:
    if payload is None:
        raw = http_get_text(SPX_CHAIN_URL, timeout=22, retries=3)
        payload = json.loads(raw)
    return _analyze_option_chain(
        payload=payload,
        symbol="SPX",
        option_re=SPX_OPTION_RE,
        default_q=DEFAULT_DIV_YIELD["SPX"],
        full_detail=True,
    )


def compute_light_chain_metrics(symbol: str, payload: Optional[Dict[str, Any]] = None) -> Dict[str, Any]:
    sym_u = symbol.upper()
    if payload is None:
        url = f"https://cdn.cboe.com/api/global/delayed_quotes/options/{sym_u}.json"
        raw = http_get_text(url, timeout=18, retries=2)
        payload = json.loads(raw)
    opt_re = re.compile(rf"^({re.escape(sym_u)})(\d{{6}})([CP])(\d{{8}})$")
    return _analyze_option_chain(
        payload=payload,
        symbol=sym_u,
        option_re=opt_re,
        default_q=DEFAULT_DIV_YIELD.get(sym_u, 0.0),
        full_detail=False,
    )


# =============================================================================
# 5. Signal Features, Causal 252D Stats, Fragility & L0-L4 Hysteresis Engine
# =============================================================================

def implied_dspx(vix: float, vixeq_ratio: float) -> float:
    vixeq = vix * vixeq_ratio
    diff_sq = max(0.0, (vixeq ** 2) - (vix ** 2))
    return round(math.sqrt(diff_sq), 2)


def _causal_pct_and_mad_z(window: Sequence[float], current: float) -> Tuple[float, float]:
    n = len(window)
    if n == 0:
        return 50.0, 0.0
    pct = round(100.0 * sum(1 for x in window if x <= current) / n, 1)
    med = statistics.median(window)
    mad = statistics.median(abs(x - med) for x in window)
    sigma = 1.4826 * mad
    if sigma < 1e-6 and n >= 2:
        sigma = statistics.stdev(window)
    z = 0.0 if sigma < 1e-6 else clamp((current - med) / sigma, -6.0, 6.0)
    return pct, round(z, 2)


def _log_returns(prices: Sequence[float]) -> List[float]:
    rets: List[float] = []
    for i in range(1, len(prices)):
        p0, p1 = prices[i - 1], prices[i]
        if p0 > 0.0 and p1 > 0.0:
            rets.append(math.log(p1 / p0))
    return rets


def _annualized_rv(rets: Sequence[float]) -> Optional[float]:
    if len(rets) < 2:
        return None
    return round(statistics.stdev(rets) * SQRT_252 * 100.0, 2)


def _pearson_corr(xs: Sequence[float], ys: Sequence[float]) -> Optional[float]:
    n = min(len(xs), len(ys))
    if n < 5:
        return None
    x_s, y_s = xs[-n:], ys[-n:]
    mx = sum(x_s) / n
    my = sum(y_s) / n
    vx = sum((x - mx) ** 2 for x in x_s)
    vy = sum((y - my) ** 2 for y in y_s)
    if vx <= 1e-12 or vy <= 1e-12:
        return 0.0
    cov = sum((x - mx) * (y - my) for x, y in zip(x_s, y_s))
    return round(clamp(cov / math.sqrt(vx * vy), -1.0, 1.0), 3)


def compute_fragility_subindex(
    vix: float,
    skew: float,
    vrp20: Optional[float],
    vix_rv_ratio: Optional[float],
    dd_div: Optional[float],
    cor_term: Optional[float],
) -> Dict[str, float]:
    """Explicit Fragility Sub-Index (0-100):
    vrpScore (0-40) + divScore (0-35) + lowVolSkewScore (0-25).
    """
    vrp_val = vrp20 if vrp20 is not None else 3.0
    ratio_val = vix_rv_ratio if vix_rv_ratio is not None else 1.2
    vrp_c1 = clamp(((4.0 - vrp_val) / 8.0) * 25.0, 0.0, 25.0)
    vrp_c2 = clamp(((1.25 - ratio_val) / 0.45) * 15.0, 0.0, 15.0)
    vrp_score = round(vrp_c1 + vrp_c2, 1)

    dd_val = dd_div if dd_div is not None else 0.0
    ct_val = cor_term if cor_term is not None else 0.90
    div_dd = clamp(((-dd_val - 5.0) / 25.0) * 25.0, 0.0, 25.0)
    div_cor = clamp(((ct_val - 0.90) / 0.30) * 10.0, 0.0, 10.0)
    div_score = round(div_dd + div_cor, 1)

    if vix < 24.0:
        low_vol_skew_score = round(clamp(((skew - 138.0) / 28.0) * 25.0, 0.0, 25.0), 1)
    else:
        atten = clamp((32.0 - vix) / 8.0, 0.35, 1.0)
        low_vol_skew_score = round(clamp(((skew - 135.0) / 30.0) * 25.0 * atten, 0.0, 25.0), 1)

    total = round(clamp(vrp_score + div_score + low_vol_skew_score, 0.0, 100.0), 1)
    return {
        "vrpScore": vrp_score,
        "divScore": div_score,
        "lowVolSkewScore": low_vol_skew_score,
        "fragilityScore": total,
    }


def compute_vel_hits(
    d1_cor1m_pct: float,
    d3_cor1m_pct: float,
    d1_vix: float,
    d3_vix: float,
    d1_vvix: float,
    d1_ts: float,
    d3_ts: float,
) -> int:
    hits = 0
    if d1_cor1m_pct >= 12.0 or d3_cor1m_pct >= 25.0:
        hits += 1
    if d1_vix >= 3.0 or d3_vix >= 5.0:
        hits += 1
    if d1_vvix >= 8.0:
        hits += 1
    if d1_ts >= 0.04 or d3_ts >= 0.07:
        hits += 1
    return hits


def compute_daily_stress_score(
    cor1m: float,
    vixeq_vix: float,
    nvda_vs_sma50: float,
    vix: float,
    vvix: float,
    vix_vix3m: float,
    vix9d_vix: float,
    skew: float,
    vel_hits: int,
    pc_equity: Optional[float] = None,
    pc_index: Optional[float] = None,
    pc_total: Optional[float] = None,
    dealer_gamma: Optional[float] = None,
    spot_vs_flip_pct: Optional[float] = None,
) -> float:
    """5-pillar stress score (0-100), matching dashboard pillar definitions.
    For history rows without daily P/C or option-chain GEX, scales Pillars 1-3 (65 pts) to 100 + velocity boost.
    """
    p1 = (
        clamp(((cor1m - 15.0) / 25.0) * 10.0, 0.0, 10.0)
        + clamp(((2.45 - vixeq_vix) / 1.0) * 6.0, 0.0, 6.0)
        + clamp(((2.0 - nvda_vs_sma50) / 22.0) * 4.0, 0.0, 4.0)
    )
    p2 = (
        clamp(((vix - 14.0) / 22.0) * 15.0, 0.0, 15.0)
        + clamp(((vvix - 85.0) / 50.0) * 10.0, 0.0, 10.0)
    )
    t1 = clamp(((vix_vix3m - 0.86) / 0.26) * 9.0, 0.0, 9.0)
    t2 = clamp(((vix9d_vix - 0.86) / 0.26) * 6.0, 0.0, 6.0)
    if vix >= 24.0 and skew < 148.0:
        sk = clamp(((148.0 - skew) / 16.0) * 5.0, 2.0, 5.0)
    elif skew >= 154.0:
        sk = clamp(((skew - 154.0) / 16.0) * 4.5, 1.0, 4.5)
    else:
        sk = 0.0
    p3 = t1 + t2 + sk

    if (
        pc_equity is not None
        and pc_index is not None
        and pc_total is not None
        and dealer_gamma is not None
        and spot_vs_flip_pct is not None
    ):
        p4 = (
            clamp(((pc_equity - 0.48) / 0.38) * 6.0, 0.0, 6.0)
            + clamp(((pc_index - 0.95) / 0.43) * 5.0, 0.0, 5.0)
            + clamp(((pc_total - 0.78) / 0.52) * 4.0, 0.0, 4.0)
        )
        p5 = (
            clamp(((2.0 - dealer_gamma) / 11.0) * 14.0, 0.0, 14.0)
            + clamp(((1.5 - spot_vs_flip_pct) / 9.0) * 6.0, 0.0, 6.0)
        )
        return round(clamp(p1 + p2 + p3 + p4 + p5, 0.0, 100.0), 1)

    base = ((p1 + p2 + p3) / 65.0) * 100.0 + min(8.0, vel_hits * 2.5)
    return round(clamp(base, 0.0, 100.0), 1)


def _classify_raw_level(
    stress_score: float,
    fragility_score: float,
    vel_hits: int,
    vix: float,
    vvix: float,
    vix_vix3m: float,
    cor1m: float,
    skew: float,
    dealer_gamma: Optional[float] = None,
    spot_vs_flip_pct: Optional[float] = None,
) -> int:
    if (
        stress_score >= 80.0
        or (vix >= 34.0 and vix_vix3m >= 1.08)
        or (cor1m >= 40.0 and vix >= 30.0)
        or (dealer_gamma is not None and dealer_gamma <= -8.6 and vix >= 28.0)
    ):
        return 4
    if (
        stress_score >= 62.0
        or (vix >= 26.0 and (vix_vix3m >= 1.00 or vvix >= 115.0))
        or (vel_hits >= 3 and stress_score >= 50.0)
        or (
            dealer_gamma is not None
            and spot_vs_flip_pct is not None
            and dealer_gamma <= -5.0
            and spot_vs_flip_pct <= -3.0
        )
    ):
        return 3
    if (
        stress_score >= 42.0
        or (fragility_score >= 65.0 and vel_hits >= 1)
        or (vix >= 21.0 and vix_vix3m >= 0.96)
        or vel_hits >= 2
    ):
        return 2
    if (
        stress_score >= 24.0
        or fragility_score >= 45.0
        or skew >= 154.0
        or cor1m >= 22.0
    ):
        return 1
    return 0


def step_hysteresis_state(
    prev_level: int,
    prev_cool_days: int,
    raw_level: int,
    stress_score: float,
    fragility_score: float,
    vel_hits: int,
    vix_vix3m: float,
) -> Tuple[int, int]:
    """L0-L4 Asymmetric Hysteresis State Machine:
    - Immediate escalation (fast-up) whenever raw_level > prev_level.
    - Slow cooldown confirmation (step down by 1 level after required consecutive cool days).
    """
    if raw_level > prev_level:
        return raw_level, 0
    if prev_level == 0:
        return 0, 0

    cool_rules = {
        4: (3, raw_level <= 3 and stress_score <= 74.0 and vel_hits == 0),
        3: (3, raw_level <= 2 and stress_score <= 56.0 and vix_vix3m < 1.00 and vel_hits == 0),
        2: (2, raw_level <= 1 and stress_score <= 36.0 and vel_hits == 0),
        1: (2, raw_level == 0 and stress_score <= 20.0 and fragility_score <= 38.0),
    }
    req_days, can_cool = cool_rules[prev_level]
    if can_cool:
        new_cool = prev_cool_days + 1
        if new_cool >= req_days:
            return prev_level - 1, 0
        return prev_level, new_cool
    return prev_level, 0


LOCKDOWN_POLICY: Dict[int, Dict[str, Any]] = {
    0: {
        "label": "L0 正常离散稳态 (Normal Dispersion)",
        "netLeverageCap": 1.60,
        "shortPutAllowed": True,
        "stressIvShockPts": 16.0,
        "stressMmAdder": 0.00,
        "hedgeBudgetBps": 0,
        "actionSummary": "常规离散稳态，允许净杠杆上限 1.60x 与精选卖 Put 管理。",
    },
    1: {
        "label": "L1 脆弱度观察预警 (Fragility Watch)",
        "netLeverageCap": 1.50,
        "shortPutAllowed": False,
        "stressIvShockPts": 18.0,
        "stressMmAdder": 0.05,
        "hedgeBudgetBps": 25,
        "actionSummary": "隐性脆弱预警：净杠杆上限收紧至 1.50x，L1+ 禁新卖 Put / 清退裸卖 Put。",
    },
    2: {
        "label": "L2 压力抬头战术降杠杆 (Tactical De-Risk)",
        "netLeverageCap": 1.35,
        "shortPutAllowed": False,
        "stressIvShockPts": 14.0,
        "stressMmAdder": 0.10,
        "hedgeBudgetBps": 60,
        "actionSummary": "压力抬头战术降杠杆至 1.35x，严禁新增/清退裸卖 Put 并按推荐相关性提高组合对冲比率。",
    },
    3: {
        "label": "L3 负Gamma系统踩踏防御 (Systemic Squeeze Defense)",
        "netLeverageCap": 1.15,
        "shortPutAllowed": False,
        "stressIvShockPts": 12.0,
        "stressMmAdder": 0.20,
        "hedgeBudgetBps": 120,
        "actionSummary": "严禁卖 Put，净杠杆上限压降至 1.15x，按压力保证金加成预留流动性。",
    },
    4: {
        "label": "L4 极端恐慌一级锁仓 (Emergency Lockdown)",
        "netLeverageCap": 1.00,
        "shortPutAllowed": False,
        "stressIvShockPts": 18.0,
        "stressMmAdder": 0.30,
        "hedgeBudgetBps": 200,
        "actionSummary": "启动极端尾部锁仓，强制去融资至 1.00x 与零卖 Put，等待 VVIX/期限结构完成冷却确认。",
    },
}


def compute_stress_iv_shock_pts(vix_live: float, lock_level: int = 0) -> int:
    """Regime-calibrated IV shock (in VIX pts) from live VIX level, with L4 floor at 18pt."""
    if vix_live < 18.0:
        shock = float(round(clamp(34.0 - vix_live, 12.0, 20.0)))
    elif vix_live < 26.0:
        shock = float(round(clamp(38.0 - vix_live, 10.0, 16.0)))
    else:
        shock = 10.0
    if lock_level >= 4:
        shock = max(shock, 18.0)
    return int(round(shock))


def build_risk_control_signal(
    lock_level: int,
    raw_level: int,
    cool_days: int,
    stress_score: float,
    fragility_info: Dict[str, float],
    vel_hits: int,
    cor1m_live: float,
    vixeq_live: float,
    vix_live: Optional[float] = None,
) -> Dict[str, Any]:
    pol = LOCKDOWN_POLICY[lock_level]
    recommended_rho = round(clamp(0.40 + 0.013 * cor1m_live, 0.35, 0.92), 3)
    vol_scale = round(vixeq_live / 37.0, 3) if vixeq_live > 0 else 1.0
    if vix_live is not None and vix_live > 0.0:
        stress_iv_shock: Any = compute_stress_iv_shock_pts(vix_live, lock_level)
    else:
        stress_iv_shock = max(pol["stressIvShockPts"], 18.0) if lock_level >= 4 else pol["stressIvShockPts"]
    return {
        "lockdownLevel": f"L{lock_level}",
        "lockLevel": lock_level,
        "rawLevel": raw_level,
        "coolDays": cool_days,
        "label": pol["label"],
        "stressScore": stress_score,
        "fragilityScore": fragility_info["fragilityScore"],
        "fragilityBreakdown": {
            "vrpScore": fragility_info["vrpScore"],
            "divScore": fragility_info["divScore"],
            "lowVolSkewScore": fragility_info["lowVolSkewScore"],
        },
        "velHits": vel_hits,
        "netLeverageCap": pol["netLeverageCap"],
        "shortPutAllowed": pol["shortPutAllowed"],
        "recommendedRho": recommended_rho,
        "volScale": vol_scale,
        "stressIvShockPts": stress_iv_shock,
        "stressMmAdder": pol["stressMmAdder"],
        "hedgeBudgetBps": pol["hedgeBudgetBps"],
        "actionSummary": pol["actionSummary"],
    }


# =============================================================================
# 6. Pipeline Orchestration (Full Mode & Intraday Fast Mode)
# =============================================================================

def _can_use_intraday_fast_path(prev: Optional[Dict[str, Any]]) -> bool:
    if not isinstance(prev, dict):
        return False
    aligned = prev.get("alignedIndexDate")
    if not aligned or not prev.get("history") or not prev.get("pcHistory"):
        return False
    if len(prev.get("history", [])) < 60:
        return False
    # Verify prior snapshot already has upgraded signal features
    last_row = prev["history"][-1]
    if "lockState" not in last_row or "corTerm" not in last_row or "fragilityScore" not in last_row:
        return False
    try:
        aligned_d = dt.date.fromisoformat(str(aligned))
    except ValueError:
        return False
    today_et = dt.datetime.now(NY_TZ).date()
    age_days = (today_et - aligned_d).days
    return age_days <= 4


def _apply_live_overlays(
    dataset: Dict[str, Any],
    spx_chain: Dict[str, Any],
    rt_quotes: Dict[str, Any],
    fallback_used: List[str],
    etag_not_modified: bool = False,
) -> Dict[str, Any]:
    """Apply live CNBC RT quotes and SPX chain updates onto an intraday dataset."""
    mc = dict(dataset["marketContext"])
    field_meta = {k: dict(v) for k, v in dataset.get("marketContextMeta", {}).items()}
    spx_chain = dict(spx_chain)

    def _meta(field: str, source: str, date: Optional[str] = None, time_raw: Optional[str] = None) -> None:
        m: Dict[str, Any] = {"source": source}
        if date:
            m["date"] = date
        if time_raw:
            m["timeRaw"] = time_raw
        field_meta[field] = m

    spx_spot_source = "cboe_option_chain"
    if ".SPX" in rt_quotes:
        spx_rt = rt_quotes[".SPX"]["price"]
        spx_chain["spot"] = spx_rt
        spx_spot_source = "cnbc_realtime"
        _meta("spxSpot", "cnbc_realtime", time_raw=str(rt_quotes[".SPX"].get("time") or "") or None)
    else:
        _meta("spxSpot", "cboe_option_chain", time_raw=str(spx_chain.get("lastTradeTime") or "") or None)

    flip_k = spx_chain.get("gammaFlipStrike")
    if flip_k:
        spx_chain["spotVsFlipPct"] = round(((spx_chain["spot"] - flip_k) / flip_k) * 100.0, 2)
        iv30 = (spx_chain.get("volSurface") or {}).get("iv30d") or (spx_chain.get("volSurface") or {}).get("cboeIv30") or mc.get("vixLive") or 20.0
        sig1d = spx_chain["spot"] * (float(iv30) / 100.0) / SQRT_252
        spx_chain["spotVsFlipSigma1d"] = round((spx_chain["spot"] - flip_k) / sig1d, 2) if sig1d > 0 else 0.0

    mc["spxSpot"] = spx_chain["spot"]

    if "NVDA" in rt_quotes:
        nvda_spot = rt_quotes["NVDA"]["price"]
        mc["nvdaSpot"] = nvda_spot
        if mc.get("nvdaSma50"):
            mc["nvdaVsSma50Pct"] = round(((nvda_spot - mc["nvdaSma50"]) / mc["nvdaSma50"]) * 100.0, 2)
        if mc.get("nvdaHigh60"):
            mc["nvdaDrawdown60Pct"] = round(((nvda_spot - mc["nvdaHigh60"]) / mc["nvdaHigh60"]) * 100.0, 2)
        _meta("nvdaSpot", "cnbc_realtime", time_raw=str(rt_quotes["NVDA"].get("time") or "") or None)

    rt_field_map = (
        (".VIX", "vixLive"),
        (".VIX9D", "vix9d"),
        (".VIX3M", "vix3m"),
        (".VVIX", "vvix"),
        (".DSPX", "dspxOfficial"),
        (".VIXEQ", "vixeq"),
        (".COR1M", "cor1m"),
    )
    for rt_sym, mc_key in rt_field_map:
        q = rt_quotes.get(rt_sym)
        if q and q.get("price"):
            mc[mc_key] = q["price"]
            _meta(mc_key, "cnbc_realtime", time_raw=str(q.get("time") or "") or None)

    vix_live = float(mc["vixLive"])
    vix9d_live = float(mc["vix9d"])
    vix3m_live = float(mc["vix3m"])
    vixeq_live = float(mc["vixeq"])
    cor1m_live = float(mc["cor1m"])
    cor3m_live = float(mc["cor3m"])

    vix_vix3m_ratio = round(vix_live / vix3m_live, 3) if vix3m_live else 1.0
    vix9d_vix_ratio = round(vix9d_live / vix_live, 3) if vix_live else 1.0
    vixeq_vix_ratio = round(vixeq_live / vix_live, 2) if vix_live else 1.65
    cor_term = round(cor1m_live / cor3m_live, 3) if cor3m_live else 1.0

    # Fix dspxImpliedFromFormula consistency: always derived from vix_live & vixeq_live
    mc["dspxImpliedFromFormula"] = implied_dspx(vix_live, vixeq_vix_ratio)
    mc["corTerm"] = cor_term

    # Update live vrp20 / vixRvRatio / ddDiv / fragility / stress / L0-L4
    rv20 = mc.get("rv20")
    if rv20 and rv20 > 0:
        mc["vrp20"] = round(vix_live - rv20, 2)
        mc["vixRvRatio"] = round(vix_live / rv20, 3)

    history = dataset.get("history", [])
    last_hist = history[-1] if history else {}
    spx_dd60_live = mc.get("spxDrawdown60Pct", last_hist.get("spxDd60", 0.0))
    if last_hist.get("spxHigh60") and last_hist["spxHigh60"] > 0:
        spx_hi60 = max(float(last_hist["spxHigh60"]), float(mc["spxSpot"]))
        spx_dd60_live = round(((mc["spxSpot"] - spx_hi60) / spx_hi60) * 100.0, 2)
    mc["spxDrawdown60Pct"] = spx_dd60_live
    mc["ddDiv"] = round(float(mc.get("nvdaDrawdown60Pct", 0.0)) - float(spx_dd60_live), 2)

    frag = compute_fragility_subindex(
        vix=vix_live,
        skew=float(mc["skew"]),
        vrp20=mc.get("vrp20"),
        vix_rv_ratio=mc.get("vixRvRatio"),
        dd_div=mc.get("ddDiv"),
        cor_term=cor_term,
    )
    mc["fragilityScore"] = frag["fragilityScore"]

    latest_pc = (dataset.get("pcHistory") or [{}])[-1]
    vel_hits_live = int(mc.get("velHits", last_hist.get("velHits", 0)))
    live_stress = compute_daily_stress_score(
        cor1m=cor1m_live,
        vixeq_vix=vixeq_vix_ratio,
        nvda_vs_sma50=float(mc.get("nvdaVsSma50Pct", 0.0)),
        vix=vix_live,
        vvix=float(mc["vvix"]),
        vix_vix3m=vix_vix3m_ratio,
        vix9d_vix=vix9d_vix_ratio,
        skew=float(mc["skew"]),
        vel_hits=vel_hits_live,
        pc_equity=latest_pc.get("pcEquity"),
        pc_index=latest_pc.get("pcIndex"),
        pc_total=latest_pc.get("pcTotal"),
        dealer_gamma=spx_chain.get("effectiveDealerGammaB"),
        spot_vs_flip_pct=spx_chain.get("spotVsFlipPct"),
    )
    mc["stressScore"] = live_stress

    raw_live = _classify_raw_level(
        stress_score=live_stress,
        fragility_score=frag["fragilityScore"],
        vel_hits=vel_hits_live,
        vix=vix_live,
        vvix=float(mc["vvix"]),
        vix_vix3m=vix_vix3m_ratio,
        cor1m=cor1m_live,
        skew=float(mc["skew"]),
        dealer_gamma=spx_chain.get("effectiveDealerGammaB"),
        spot_vs_flip_pct=spx_chain.get("spotVsFlipPct"),
    )
    hist_level = int(last_hist.get("lockLevel", 0))
    hist_cool = int(last_hist.get("coolDays", 0))
    # Intraday live overlay escalates immediately if live raw > settled history level;
    # does NOT prematurely step down intraday before EOD settlement.
    live_level = max(hist_level, raw_live)
    live_cool = 0 if live_level > hist_level else hist_cool

    risk_signal = build_risk_control_signal(
        lock_level=live_level,
        raw_level=raw_live,
        cool_days=live_cool,
        stress_score=live_stress,
        fragility_info=frag,
        vel_hits=vel_hits_live,
        cor1m_live=cor1m_live,
        vixeq_live=vixeq_live,
        vix_live=vix_live,
    )

    rt_vix_time = rt_quotes.get(".VIX", {}).get("time", "")
    intraday_vix_date = rt_vix_time[:10] if len(rt_vix_time) >= 10 else dataset.get("intradayVixDate", dataset["alignedIndexDate"])

    live_values = {
        "cor1m": cor1m_live,
        "vixeqVix": vixeq_vix_ratio,
        "nvdaVsSma50": mc["nvdaVsSma50Pct"],
        "vix": vix_live,
        "vvix": float(mc["vvix"]),
        "vixVix3m": round(vix_live / vix3m_live, 2) if vix3m_live else vix_vix3m_ratio,
        "vix9dVix": vix9d_vix_ratio,
        "skew": float(mc["skew"]),
        "pcEquity": latest_pc.get("pcEquity", 0.62),
        "pcTotal": latest_pc.get("pcTotal", 1.01),
        "pcIndex": latest_pc.get("pcIndex", 1.20),
        "dealerGamma": spx_chain["effectiveDealerGammaB"],
        "spotVsFlipPct": spx_chain["spotVsFlipPct"],
        "nearGammaShare": spx_chain["nearTermGammaSharePct"],
    }

    scenarios = dict(dataset["scenarios"])
    scenarios["live"] = {
        "label": f"最新实盘 ({intraday_vix_date} 实时拉取)",
        "note": (
            f"Cboe 结算基准日 {dataset['alignedIndexDate']} + 实时 VIX ({intraday_vix_date}: {vix_live}) "
            f"+ Cboe P/C ({dataset['putCallDate']}) + SPX 期权链 ({spx_chain['activeContracts']:,} 张活跃合约)"
        ),
        "officialDspx": mc["dspxOfficial"],
        "values": live_values,
    }

    spx_chain["spotSource"] = spx_spot_source
    spx_chain["gexBasis"] = "cboe_delayed_option_chain_oi_as_of_lastTradeTime"

    dq = dict(dataset.get("dataQuality", {}))
    dq["fallbackUsed"] = sorted(set(dq.get("fallbackUsed", [])) | set(fallback_used))
    dq["spxChainEtagNotModified"] = etag_not_modified

    now_utc = dt.datetime.now(dt.timezone.utc)
    now_bjt = now_utc.astimezone(BJT_TZ).strftime("%Y-%m-%d %H:%M BJT")
    now_et = now_utc.astimezone(NY_TZ).strftime("%H:%M ET")

    out = dict(dataset)
    out["generatedAt"] = f"{now_bjt} ({now_et})"
    out["intradayVixDate"] = intraday_vix_date
    out["marketContext"] = mc
    out["marketContextMeta"] = field_meta
    out["dataQuality"] = dq
    out["spxChain"] = spx_chain
    out["scenarios"] = scenarios
    out["riskControlSignal"] = risk_signal
    out["payloadHash"] = compute_payload_hash(out)
    return out


def build_intraday_dataset(
    prev: Dict[str, Any],
    etag_cache: Dict[str, Dict[str, Optional[str]]],
) -> Tuple[Dict[str, Any], bool]:
    """Intraday fast path: reuse prior EOD cboe/history/pcHistory/techChains,
    fetch ONLY _SPX.json (with ETag 304 support) + CNBC RT quotes concurrently.
    Returns (dataset, early_exit_unchanged).
    """
    print("[Intraday] 复用最近 EOD 历史与 techChains，仅并发拉取 _SPX.json (ETag) + CNBC RT...")
    spx_cache_entry = etag_cache.get(SPX_CHAIN_URL, {})
    fallback_used: List[str] = []

    with ThreadPoolExecutor(max_workers=2) as pool:
        fut_spx = pool.submit(
            http_get_cached,
            SPX_CHAIN_URL,
            spx_cache_entry.get("etag"),
            spx_cache_entry.get("last_modified"),
            22,
            3,
        )
        fut_rt = pool.submit(fetch_cnbc_realtime_quotes)
        spx_resp = fut_spx.result()
        rt_quotes = fut_rt.result()

    if spx_resp.get("etag") or spx_resp.get("last_modified"):
        etag_cache[SPX_CHAIN_URL] = {
            "etag": spx_resp.get("etag"),
            "last_modified": spx_resp.get("last_modified"),
        }

    not_modified = bool(spx_resp.get("not_modified"))
    if not_modified and prev.get("spxChain"):
        print("  ✓ _SPX.json HTTP 304 Not Modified — 复用上一份 BSM 期权链计算结果")
        spx_chain = dict(prev["spxChain"])
    else:
        spx_payload = json.loads(spx_resp["text"])
        spx_chain = compute_spx_chain_metrics(spx_payload)
        print(
            f"  ✓ SPX Spot={spx_chain['spot']}, EffGamma={spx_chain['effectiveDealerGammaB']}B, "
            f"Flip={spx_chain['gammaFlipStrike']}, TacFlip={spx_chain['tacticalFlipStrike']}"
        )

    if rt_quotes:
        print(f"  ✓ CNBC 0延迟实时流已接入 ({len(rt_quotes)} 个核心标的)")
    else:
        fallback_used.append("cnbc_realtime_quotes_empty")

    updated = _apply_live_overlays(prev, spx_chain, rt_quotes, fallback_used, etag_not_modified=not_modified)
    updated["dataQuality"]["fetchMode"] = "intraday"
    updated["payloadHash"] = compute_payload_hash(updated)

    prev_hash = prev.get("payloadHash") or compute_payload_hash(prev)
    if not_modified and updated["payloadHash"] == prev_hash:
        print("  ✓ ETag 304 且实时行情无变化 (payloadHash 一致)，快速退出")
        return prev, True
    return updated, False


def build_dataset(
    mode: str = "full",
    etag_cache: Optional[Dict[str, Dict[str, Optional[str]]]] = None,
) -> Dict[str, Any]:
    YAHOO_BREAKER.reset()
    cache = etag_cache if etag_cache is not None else {}
    prev = load_previous_snapshot()

    if mode == "intraday":
        if _can_use_intraday_fast_path(prev):
            dataset, _unchanged = build_intraday_dataset(prev, cache)
            return dataset
        print("[Intraday->Full] 本地快照不存在、已过期(>4天)或缺少升级字段，自动切回全量模式...")

    print("[Wave] 单波并发拉取: 9 Cboe CSV + CNBC Harmony (.SPX/NVDA) + 增量 P/C + _SPX/QQQ/NVDA/TSLA 期权链 + CNBC RT...")
    est_anchor = last_trading_date_ny()
    prev_pc_map, pc_dates_to_fetch = compute_pc_dates_to_fetch(
        est_anchor, (prev or {}).get("pcHistory"), max_days_back=16
    )

    cboe_series: Dict[str, Dict[str, float]] = {}
    cross_data: Dict[str, Dict[str, Any]] = {}
    spx_chain_raw: Optional[Dict[str, Any]] = None
    spx_etag_not_modified = False
    tech_chains_raw: Dict[str, Dict[str, Any]] = {}
    rt_quotes: Dict[str, Any] = {}
    fallback_used: List[str] = []

    spx_cache_entry = cache.get(SPX_CHAIN_URL, {})

    with ThreadPoolExecutor(max_workers=12) as pool:
        futs: Dict[Any, Tuple[str, str]] = {}

        # 1. 9 Cboe CSVs
        for k, u in CBOE_INDEX_URLS.items():
            futs[pool.submit(parse_cboe_csv, k, u)] = ("cboe_csv", k)

        # 2. Cross-asset CNBC Harmony 3M.json (.SPX, NVDA) with Cboe/YahooCircuitBreaker fallback
        futs[pool.submit(fetch_cross_asset_series, ".SPX", "_SPX", "^GSPC", YAHOO_BREAKER)] = ("cross", "^GSPC")
        futs[pool.submit(fetch_cross_asset_series, "NVDA", "NVDA", "NVDA", YAHOO_BREAKER)] = ("cross", "NVDA")

        # 3. Incremental P/C dates
        for d_str in pc_dates_to_fetch:
            futs[pool.submit(_fetch_single_pc_day, d_str)] = ("pc", d_str)

        # 4. _SPX.json (conditional ETag)
        futs[
            pool.submit(
                http_get_cached,
                SPX_CHAIN_URL,
                spx_cache_entry.get("etag") if (prev and prev.get("spxChain")) else None,
                spx_cache_entry.get("last_modified") if (prev and prev.get("spxChain")) else None,
                22,
                3,
            )
        ] = ("spx_chain", "_SPX")

        # 5. CNBC RT quotes
        futs[pool.submit(fetch_cnbc_realtime_quotes)] = ("cnbc_rt", "RT")

        # 6. Multi-chain techChains (QQQ, NVDA, TSLA — NO underscore prefix!)
        for sym in TECH_CHAIN_SYMBOLS:
            url = f"https://cdn.cboe.com/api/global/delayed_quotes/options/{sym}.json"
            futs[pool.submit(http_get_text, url, 18, 2)] = ("tech_chain", sym)

        for fut in as_completed(futs):
            kind, key = futs[fut]
            try:
                res = fut.result()
                if kind == "cboe_csv":
                    _, s = res
                    cboe_series[key] = s
                    print(f"  ✓ Cboe {key:6s}: {len(s):4d} rows, latest={max(s.keys()) if s else 'N/A'}")
                elif kind == "cross":
                    cross_data[key] = res
                    fallback_used.extend(res.get("fallbackNotes", []))
                    print(
                        f"  ✓ Cross {key:5s} ({res['source']}): latest={res['latest']} "
                        f"({len(res['series'])} bars)"
                    )
                elif kind == "pc":
                    if res is not None:
                        prev_pc_map[res["date"]] = res
                elif kind == "spx_chain":
                    if res.get("etag") or res.get("last_modified"):
                        cache[SPX_CHAIN_URL] = {
                            "etag": res.get("etag"),
                            "last_modified": res.get("last_modified"),
                        }
                    if res.get("not_modified") and prev and prev.get("spxChain"):
                        spx_etag_not_modified = True
                    elif res.get("text"):
                        spx_chain_raw = json.loads(res["text"])
                elif kind == "cnbc_rt":
                    rt_quotes = res
                    if rt_quotes:
                        print(f"  ✓ CNBC RT: {len(rt_quotes)} symbols live")
                elif kind == "tech_chain":
                    tech_chains_raw[key] = json.loads(res)
            except Exception as exc:
                print(f"  ! [{kind}:{key}] fetch error: {exc}", file=sys.stderr)
                if kind == "cboe_csv":
                    cboe_series[key] = {}
                    fallback_used.append(f"cboe_csv_{key}_failed")
                elif kind == "cross":
                    cross_data[key] = {"symbol": key, "source": "failed", "latest": None, "series": {}, "gapFilledDates": [], "gapFillSources": {}}
                    fallback_used.append(f"cross_{key}_failed")
                elif kind == "tech_chain":
                    fallback_used.append(f"techChain_{key}_failed")

    # Compute SPX BSM option chain metrics
    if spx_chain_raw is not None:
        spx_chain = compute_spx_chain_metrics(spx_chain_raw)
        print(
            f"  ✓ SPX Chain: Spot={spx_chain['spot']}, Active={spx_chain['activeContracts']:,}, "
            f"EffGamma={spx_chain['effectiveDealerGammaB']}B, Flip={spx_chain['gammaFlipStrike']} "
            f"(Tac={spx_chain['tacticalFlipStrike']}), r={spx_chain['calibratedR']:.3%}, q={spx_chain['calibratedQ']:.3%}"
        )
    elif spx_etag_not_modified and prev and prev.get("spxChain"):
        spx_chain = dict(prev["spxChain"])
        print("  ✓ SPX Chain: HTTP 304 Not Modified (reused prior BSM calculation)")
    elif prev and prev.get("spxChain"):
        spx_chain = dict(prev["spxChain"])
        fallback_used.append("spxChain_reused_previous")
        print("  ! SPX Chain fetch failed; reusing previous snapshot spxChain", file=sys.stderr)
    else:
        raise RuntimeError("SPX option chain fetch failed and no previous snapshot available")

    # Compute light BSM metrics for QQQ, NVDA, TSLA
    tech_chains: Dict[str, Any] = {}
    prev_tech = (prev or {}).get("techChains") or {}
    for sym in TECH_CHAIN_SYMBOLS:
        if sym in tech_chains_raw:
            try:
                tech_chains[sym] = compute_light_chain_metrics(sym, tech_chains_raw[sym])
                tc = tech_chains[sym]
                print(
                    f"  ✓ {sym:4s} Chain: Spot={tc['spot']}, IV30={tc['iv30']}, "
                    f"EffGamma={tc['effectiveDealerGammaB']}B, Flip={tc['gammaFlipStrike']}"
                )
            except Exception as exc:
                print(f"  ! {sym} BSM compute failed: {exc}", file=sys.stderr)
                fallback_used.append(f"techChain_{sym}_compute_failed")
                if sym in prev_tech:
                    tech_chains[sym] = dict(prev_tech[sym])
        elif sym in prev_tech:
            tech_chains[sym] = dict(prev_tech[sym])

    # Determine core common trading dates from the 8 primary Cboe CSVs
    core_keys = ["VIX", "VIX9D", "VIX3M", "VVIX", "SKEW", "DSPX", "VIXEQ", "COR1M"]
    common_dates: Optional[set[str]] = None
    for ck in core_keys:
        s_keys = set(cboe_series.get(ck, {}).keys())
        if s_keys:
            common_dates = s_keys if common_dates is None else (common_dates & s_keys)
    sorted_common = sorted(common_dates) if common_dates else []
    vix_dates = sorted(cboe_series.get("VIX", {}).keys())
    vix_date = vix_dates[-1] if vix_dates else est_anchor.isoformat()
    aligned_date = sorted_common[-1] if sorted_common else vix_date

    # If aligned_date is newer than est_anchor and wasn't fetched in P/C wave, fetch it now
    if aligned_date not in prev_pc_map and aligned_date not in pc_dates_to_fetch:
        extra_pc = _fetch_single_pc_day(aligned_date)
        if extra_pc is not None:
            prev_pc_map[extra_pc["date"]] = extra_pc

    pc_history = sorted(prev_pc_map.values(), key=lambda r: r["date"])[-10:]
    if pc_history:
        latest_pc = pc_history[-1]
    else:
        fallback_used.append("pcHistory_default_fallback")
        latest_pc = {
            "date": aligned_date,
            "pcEquity": 0.62,
            "pcTotal": 1.01,
            "pcIndex": 1.20,
            "pcSpx": 1.21,
            "pcVix": 1.10,
        }

    # Supplement SPX/NVDA historical series from previous snapshot if any date is missing
    spx_series = dict(cross_data.get("^GSPC", {}).get("series", {}))
    nvda_series = dict(cross_data.get("NVDA", {}).get("series", {}))
    if prev and prev.get("history"):
        for r in prev["history"]:
            d = r.get("date")
            if d and d not in spx_series and r.get("spx"):
                spx_series[d] = float(r["spx"])
            if d and d not in nvda_series and r.get("nvda"):
                nvda_series[d] = float(r["nvda"])

    # Pre-index sorted SPX & NVDA price arrays for O(1) rolling window lookups
    spx_all_dates = sorted(spx_series.keys())
    spx_date_idx = {d: i for i, d in enumerate(spx_all_dates)}
    spx_all_closes = [spx_series[d] for d in spx_all_dates]

    nvda_all_dates = sorted(nvda_series.keys())
    nvda_date_idx = {d: i for i, d in enumerate(nvda_all_dates)}
    nvda_all_closes = [nvda_series[d] for d in nvda_all_dates]

    # Pre-index Cboe sorted series for causal 252D percentiles & MAD Z-scores
    cor3m_map = cboe_series.get("COR3M", {})
    cor3m_sorted_dates = sorted(cor3m_map.keys())

    def _cor3m_asof(d_str: str) -> Optional[float]:
        if d_str in cor3m_map:
            return cor3m_map[d_str]
        # Forward-fill up to 5 calendar days if COR3M lags by 1 day
        prior = [d for d in cor3m_sorted_dates if d <= d_str]
        if prior:
            gap = (dt.date.fromisoformat(d_str) - dt.date.fromisoformat(prior[-1])).days
            if gap <= 5:
                return cor3m_map[prior[-1]]
        return None

    # Build aligned full-tail arrays (up to ~360 common days) for causal 252D stats & velocities
    n_common = len(sorted_common)
    core_defaults = {
        "VIX": 28.44,
        "VIX9D": 29.26,
        "VIX3M": 27.03,
        "VVIX": 127.10,
        "SKEW": 140.86,
        "DSPX": 37.16,
        "VIXEQ": 46.87,
        "COR1M": 30.22,
    }
    vix_arr = [cboe_series.get("VIX", {}).get(d, core_defaults["VIX"]) for d in sorted_common]
    vix9d_arr = [cboe_series.get("VIX9D", {}).get(d, core_defaults["VIX9D"]) for d in sorted_common]
    vix3m_arr = [cboe_series.get("VIX3M", {}).get(d, core_defaults["VIX3M"]) for d in sorted_common]
    vvix_arr = [cboe_series.get("VVIX", {}).get(d, core_defaults["VVIX"]) for d in sorted_common]
    skew_arr = [cboe_series.get("SKEW", {}).get(d, core_defaults["SKEW"]) for d in sorted_common]
    dspx_arr = [cboe_series.get("DSPX", {}).get(d, core_defaults["DSPX"]) for d in sorted_common]
    vixeq_arr = [cboe_series.get("VIXEQ", {}).get(d, core_defaults["VIXEQ"]) for d in sorted_common]
    cor1m_arr = [cboe_series.get("COR1M", {}).get(d, core_defaults["COR1M"]) for d in sorted_common]
    ts_arr = [round(v / v3, 3) if v3 else 1.0 for v, v3 in zip(vix_arr, vix3m_arr)]

    # Compute last 65 history rows with full causal signal features + L0-L4 hysteresis state machine
    hist_start = max(0, n_common - 65)
    history_rows: List[Dict[str, Any]] = []
    lock_level = 0
    cool_days = 0

    for idx in range(hist_start, n_common):
        d_str = sorted_common[idx]
        v = vix_arr[idx]
        v9 = vix9d_arr[idx]
        v3m = vix3m_arr[idx]
        vv = vvix_arr[idx]
        sk = skew_arr[idx]
        ds = dspx_arr[idx]
        veq = vixeq_arr[idx]
        c1m = cor1m_arr[idx]
        c3m = _cor3m_asof(d_str)
        cor_term = round(c1m / c3m, 3) if (c3m and c3m > 0) else None

        v_v3 = ts_arr[idx]
        v9_v = round(v9 / v, 3) if v else 1.0
        veq_v = round(veq / v, 2) if v else 2.0

        # Trailing 252D causal windows (strictly <= idx)
        w0 = max(0, idx - 251)
        pct_cor1m, z_cor1m = _causal_pct_and_mad_z(cor1m_arr[w0 : idx + 1], c1m)
        pct_vix, z_vix = _causal_pct_and_mad_z(vix_arr[w0 : idx + 1], v)
        pct_vvix, z_vvix = _causal_pct_and_mad_z(vvix_arr[w0 : idx + 1], vv)
        pct_skew, z_skew = _causal_pct_and_mad_z(skew_arr[w0 : idx + 1], sk)

        # SPX & NVDA realized vol, drawdown divergence, realized correlation
        spx_px = spx_series.get(d_str)
        nvda_px = nvda_series.get(d_str)

        rv10 = rv20 = vrp20 = vix_rv_ratio = spx_dd60 = spx_hi60 = None
        s_i = spx_date_idx.get(d_str)
        if s_i is not None:
            s_win11 = spx_all_closes[max(0, s_i - 10) : s_i + 1]
            s_win21 = spx_all_closes[max(0, s_i - 20) : s_i + 1]
            s_win60 = spx_all_closes[max(0, s_i - 59) : s_i + 1]
            rv10 = _annualized_rv(_log_returns(s_win11))
            rv20 = _annualized_rv(_log_returns(s_win21))
            if rv20 and rv20 > 0:
                vrp20 = round(v - rv20, 2)
                vix_rv_ratio = round(v / rv20, 3)
            if s_win60:
                spx_hi60 = max(s_win60)
                spx_dd60 = round(((spx_all_closes[s_i] - spx_hi60) / spx_hi60) * 100.0, 2)

        nvda_rv20 = nvda_dd60 = nvda_vs_sma50_row = None
        n_i = nvda_date_idx.get(d_str)
        if n_i is not None:
            n_win21 = nvda_all_closes[max(0, n_i - 20) : n_i + 1]
            n_win50 = nvda_all_closes[max(0, n_i - 49) : n_i + 1]
            n_win60 = nvda_all_closes[max(0, n_i - 59) : n_i + 1]
            nvda_rv20 = _annualized_rv(_log_returns(n_win21))
            if n_win50:
                sma50_r = sum(n_win50) / len(n_win50)
                nvda_vs_sma50_row = round(((nvda_all_closes[n_i] - sma50_r) / sma50_r) * 100.0, 2)
            if n_win60:
                hi60_r = max(n_win60)
                nvda_dd60 = round(((nvda_all_closes[n_i] - hi60_r) / hi60_r) * 100.0, 2)

        dd_div = round(nvda_dd60 - spx_dd60, 2) if (nvda_dd60 is not None and spx_dd60 is not None) else None

        # 20D realized correlation between aligned SPX & NVDA daily log returns
        rc20 = None
        if s_i is not None and n_i is not None:
            pair_dates = [
                pd for pd in spx_all_dates[max(0, s_i - 25) : s_i + 1]
                if pd in nvda_series
            ][-21:]
            if len(pair_dates) >= 10:
                r_spx = _log_returns([spx_series[pd] for pd in pair_dates])
                r_nvda = _log_returns([nvda_series[pd] for pd in pair_dates])
                rc20 = _pearson_corr(r_spx, r_nvda)

        # 1D & 3D velocities
        i1 = max(0, idx - 1)
        i3 = max(0, idx - 3)
        d1_cor1m_pct = round(((c1m - cor1m_arr[i1]) / cor1m_arr[i1]) * 100.0, 2) if cor1m_arr[i1] else 0.0
        d3_cor1m_pct = round(((c1m - cor1m_arr[i3]) / cor1m_arr[i3]) * 100.0, 2) if cor1m_arr[i3] else 0.0
        d1_vix = round(v - vix_arr[i1], 2)
        d3_vix = round(v - vix_arr[i3], 2)
        d1_vvix = round(vv - vvix_arr[i1], 2)
        d1_ts = round(v_v3 - ts_arr[i1], 3)
        d3_ts = round(v_v3 - ts_arr[i3], 3)
        d3_skew = round(sk - skew_arr[i3], 2)
        vel_hits = compute_vel_hits(d1_cor1m_pct, d3_cor1m_pct, d1_vix, d3_vix, d1_vvix, d1_ts, d3_ts)

        frag_info = compute_fragility_subindex(v, sk, vrp20, vix_rv_ratio, dd_div, cor_term)
        frag_score = frag_info["fragilityScore"]
        stress_score = compute_daily_stress_score(
            cor1m=c1m,
            vixeq_vix=veq_v,
            nvda_vs_sma50=nvda_vs_sma50_row if nvda_vs_sma50_row is not None else 0.0,
            vix=v,
            vvix=vv,
            vix_vix3m=v_v3,
            vix9d_vix=v9_v,
            skew=sk,
            vel_hits=vel_hits,
        )
        raw_lvl = _classify_raw_level(stress_score, frag_score, vel_hits, v, vv, v_v3, c1m, sk)
        if idx == hist_start:
            lock_level, cool_days = raw_lvl, 0
        else:
            lock_level, cool_days = step_hysteresis_state(
                lock_level, cool_days, raw_lvl, stress_score, frag_score, vel_hits, v_v3
            )

        history_rows.append(
            {
                "date": d_str,
                "spx": spx_px,
                "nvda": nvda_px,
                "vix": v,
                "vix9d": v9,
                "vix3m": v3m,
                "vvix": vv,
                "skew": sk,
                "dspx": ds,
                "vixeq": veq,
                "cor1m": c1m,
                "cor3m": c3m,
                "corTerm": cor_term,
                "vixVix3m": v_v3,
                "vix9dVix": v9_v,
                "vixeqVix": veq_v,
                "dspxImplied": implied_dspx(v, veq / v) if v else ds,
                "pctCor1m": pct_cor1m,
                "pctVix": pct_vix,
                "pctVvix": pct_vvix,
                "pctSkew": pct_skew,
                "zCor1m": z_cor1m,
                "zVix": z_vix,
                "zVvix": z_vvix,
                "zSkew": z_skew,
                "rv10": rv10,
                "rv20": rv20,
                "vrp20": vrp20,
                "vixRvRatio": vix_rv_ratio,
                "spxDd60": spx_dd60,
                "spxHigh60": spx_hi60,
                "nvdaDd60": nvda_dd60,
                "ddDiv": dd_div,
                "nvdaRv20": nvda_rv20,
                "rc20SpxNvda": rc20,
                "d1Cor1mPct": d1_cor1m_pct,
                "d3Cor1mPct": d3_cor1m_pct,
                "d1Vix": d1_vix,
                "d3Vix": d3_vix,
                "d1Vvix": d1_vvix,
                "d1Ts": d1_ts,
                "d3Ts": d3_ts,
                "d3Skew": d3_skew,
                "velHits": vel_hits,
                "fragilityScore": frag_score,
                "stressScore": stress_score,
                "rawLevel": raw_lvl,
                "lockLevel": lock_level,
                "lockState": f"L{lock_level}",
                "coolDays": cool_days,
            }
        )

    history_null_counts = {
        "spx": sum(1 for r in history_rows if r.get("spx") is None),
        "nvda": sum(1 for r in history_rows if r.get("nvda") is None),
    }

    # NVDA summary metrics
    nvda_spot = cross_data.get("NVDA", {}).get("latest") or (nvda_all_closes[-1] if nvda_all_closes else 146.0)
    if not nvda_all_closes:
        fallback_used.append("nvdaSpot_default")
    nvda_sma50 = round(sum(nvda_all_closes[-50:]) / min(len(nvda_all_closes), 50), 2) if nvda_all_closes else nvda_spot
    nvda_high60 = round(max(nvda_all_closes[-60:]), 2) if nvda_all_closes else nvda_spot
    nvda_vs_sma50_pct = round(((nvda_spot - nvda_sma50) / nvda_sma50) * 100.0, 2) if nvda_sma50 else 0.0
    nvda_dd60_pct = round(((nvda_spot - nvda_high60) / nvda_high60) * 100.0, 2) if nvda_high60 else 0.0

    # Field metadata & aligned EOD values
    field_meta: Dict[str, Dict[str, Any]] = {}

    def _meta(field: str, source: str, date: Optional[str] = None, time_raw: Optional[str] = None) -> None:
        m: Dict[str, Any] = {"source": source}
        if date:
            m["date"] = date
        if time_raw:
            m["timeRaw"] = time_raw
        field_meta[field] = m

    def aligned_or_default(field: str, ck: str, default: float) -> float:
        cb = cboe_series.get(ck, {})
        if aligned_date in cb:
            _meta(field, "cboe_aligned_close", date=aligned_date)
            return cb[aligned_date]
        if cb:
            max_d = max(cb.keys())
            _meta(field, "latest_available_close", date=max_d)
            return cb[max_d]
        _meta(field, "fallback_default")
        if field not in fallback_used:
            fallback_used.append(field)
        return default

    vix_aligned = aligned_or_default("vixCloseAligned", "VIX", 28.44)
    vix9d_eod = aligned_or_default("vix9d", "VIX9D", 29.26)
    vix3m_eod = aligned_or_default("vix3m", "VIX3M", 27.03)
    vvix_eod = aligned_or_default("vvix", "VVIX", 127.10)
    skew_eod = aligned_or_default("skew", "SKEW", 140.86)
    dspx_eod = aligned_or_default("dspxOfficial", "DSPX", 37.16)
    vixeq_eod = aligned_or_default("vixeq", "VIXEQ", 46.87)
    cor1m_eod = aligned_or_default("cor1m", "COR1M", 30.22)
    cor3m_val = _cor3m_asof(aligned_date)
    if cor3m_val is not None:
        cor3m_eod = cor3m_val
        _meta("cor3m", "cboe_aligned_close", date=aligned_date)
    else:
        cor3m_eod = 25.34
        _meta("cor3m", "fallback_default")
        fallback_used.append("cor3m")

    _meta("vixLive", "cboe_aligned_close", date=aligned_date)
    _meta("nvdaSpot", cross_data.get("NVDA", {}).get("source", "fallback"), date=(nvda_all_dates[-1] if nvda_all_dates else None))

    pc_5d = pc_history[-5:] if len(pc_history) >= 5 else pc_history
    pc_5d_avg = {
        "pcEquity5d": round(sum(x["pcEquity"] for x in pc_5d) / len(pc_5d), 2) if pc_5d else latest_pc["pcEquity"],
        "pcTotal5d": round(sum(x["pcTotal"] for x in pc_5d) / len(pc_5d), 2) if pc_5d else latest_pc["pcTotal"],
        "pcIndex5d": round(sum(x["pcIndex"] for x in pc_5d) / len(pc_5d), 2) if pc_5d else latest_pc["pcIndex"],
    }
    for _f in ("pcEquity5d", "pcTotal5d", "pcIndex5d", "pcSpx", "pcVix"):
        _meta(_f, "cboe_daily_options_statistics", date=latest_pc["date"])
    for _f in ("nvdaSma50", "nvdaHigh60", "nvdaVsSma50Pct", "nvdaDrawdown60Pct", "dspxImpliedFromFormula"):
        _meta(_f, "computed_from_series", date=aligned_date)

    # Historical sample scenarios
    stage2_real = max(history_rows, key=lambda r: r["skew"]) if history_rows else None
    calm_candidates = [r for r in history_rows if r["vix"] <= 16.0]
    stage1_real = min(calm_candidates, key=lambda r: r["cor1m"]) if calm_candidates else None

    # Static scenarios (pre_opex_1118 fixed: zero live leak!)
    scenarios = {
        "live": {},  # populated by _apply_live_overlays
        "pre_opex_1118": {
            "label": "原网页基准复现 (11/18-19 修正后)",
            "note": "还原原看板 11/18-19 静态历史截面，无实时字段泄漏；使用真实 COR1M (30.2) 与有效 Dealer Gamma",
            "officialDspx": 37.16,
            "values": {
                "cor1m": 30.2,
                "vixeqVix": 1.65,
                "nvdaVsSma50": -10.8,
                "vix": 28.4,
                "vvix": 122.0,
                "vixVix3m": 1.05,
                "vix9dVix": 1.03,
                "skew": 140.9,
                "pcEquity": 0.72,
                "pcTotal": 1.05,
                "pcIndex": 1.14,
                "dealerGamma": -7.3,
                "spotVsFlipPct": -6.1,
                "nearGammaShare": 18.5,
            },
        },
        "stage1": {
            "label": f"阶段一实盘样本 ({stage1_real['date'] if stage1_real else '离散繁荣稳态'})",
            "note": "取自真实稳态截面：低隐含相关性、高 VIXEQ/VIX 比值、正 Gamma 阻尼区",
            "officialDspx": stage1_real["dspx"] if stage1_real else 34.8,
            "values": {
                "cor1m": stage1_real["cor1m"] if stage1_real else 13.5,
                "vixeqVix": stage1_real["vixeqVix"] if stage1_real else 2.52,
                "nvdaVsSma50": 8.5,
                "vix": stage1_real["vix"] if stage1_real else 14.8,
                "vvix": stage1_real["vvix"] if stage1_real else 86.0,
                "vixVix3m": round(stage1_real["vixVix3m"], 2) if stage1_real else 0.86,
                "vix9dVix": round(stage1_real["vix9dVix"], 2) if stage1_real else 0.88,
                "skew": stage1_real["skew"] if stage1_real else 145.0,
                "pcEquity": 0.51,
                "pcTotal": 0.81,
                "pcIndex": 1.04,
                "dealerGamma": 4.6,
                "spotVsFlipPct": 3.8,
                "nearGammaShare": 11.5,
            },
        },
        "stage2": {
            "label": f"阶段二实盘样本 ({stage2_real['date'] if stage2_real else 'SKEW见顶预警'})",
            "note": "取自 Cboe SKEW 触及阶段峰值时的真实先遣预警截面：指数尚稳但机构大举抢买尾部虚值 Put",
            "officialDspx": stage2_real["dspx"] if stage2_real else 36.6,
            "values": {
                "cor1m": stage2_real["cor1m"] if stage2_real else 20.5,
                "vixeqVix": stage2_real["vixeqVix"] if stage2_real else 2.08,
                "nvdaVsSma50": 1.2,
                "vix": stage2_real["vix"] if stage2_real else 19.8,
                "vvix": stage2_real["vvix"] if stage2_real else 106.0,
                "vixVix3m": round(stage2_real["vixVix3m"], 2) if stage2_real else 0.96,
                "vix9dVix": round(stage2_real["vix9dVix"], 2) if stage2_real else 0.98,
                "skew": stage2_real["skew"] if stage2_real else 168.6,
                "pcEquity": 0.71,
                "pcTotal": 1.02,
                "pcIndex": 1.13,
                "dealerGamma": 0.4,
                "spotVsFlipPct": 0.5,
                "nearGammaShare": 13.0,
            },
        },
        "stage3_ext": {
            "label": "阶段三压力推演：宏观全面踩踏",
            "note": "压力测试情景：COR1M 飙破 42、个股/指数 P/C 全面突破红线、做市商负 Gamma 击穿 -8.6B 历史极值",
            "officialDspx": None,
            "values": {
                "cor1m": 44.0,
                "vixeqVix": 1.38,
                "nvdaVsSma50": -18.5,
                "vix": 36.0,
                "vvix": 142.0,
                "vixVix3m": 1.14,
                "vix9dVix": 1.12,
                "skew": 131.5,
                "pcEquity": 0.88,
                "pcTotal": 1.32,
                "pcIndex": 1.42,
                "dealerGamma": -9.2,
                "spotVsFlipPct": -9.5,
                "nearGammaShare": 22.0,
            },
        },
        "stage4": {
            "label": "阶段四推演：OPEX 重置与反向 Vanna",
            "note": "月度 OPEX 交割出清大额临期虚值/实值 Put 后：VVIX 率先跌破 110、期限倒挂解除，触发做市商空头期货回补",
            "officialDspx": None,
            "values": {
                "cor1m": 24.5,
                "vixeqVix": 1.82,
                "nvdaVsSma50": -6.5,
                "vix": 22.0,
                "vvix": 102.0,
                "vixVix3m": 0.95,
                "vix9dVix": 0.93,
                "skew": 135.0,
                "pcEquity": 0.66,
                "pcTotal": 0.98,
                "pcIndex": 1.15,
                "dealerGamma": -1.6,
                "spotVsFlipPct": -2.1,
                "nearGammaShare": 8.5,
            },
        },
    }

    last_h = history_rows[-1] if history_rows else {}
    base_market_context = {
        "spxSpot": spx_chain["spot"],
        "nvdaSpot": nvda_spot,
        "nvdaSma50": nvda_sma50,
        "nvdaHigh60": nvda_high60,
        "nvdaVsSma50Pct": nvda_vs_sma50_pct,
        "nvdaDrawdown60Pct": nvda_dd60_pct,
        "spxDrawdown60Pct": last_h.get("spxDd60", 0.0),
        "vixCloseAligned": vix_aligned,
        "vixLive": vix_aligned,
        "vix9d": vix9d_eod,
        "vix3m": vix3m_eod,
        "vvix": vvix_eod,
        "skew": skew_eod,
        "dspxOfficial": dspx_eod,
        "dspxImpliedFromFormula": implied_dspx(vix_aligned, round(vixeq_eod / vix_aligned, 2) if vix_aligned else 1.65),
        "vixeq": vixeq_eod,
        "cor1m": cor1m_eod,
        "cor3m": cor3m_eod,
        "corTerm": round(cor1m_eod / cor3m_eod, 3) if cor3m_eod else 1.0,
        **pc_5d_avg,
        "pcSpx": latest_pc.get("pcSpx"),
        "pcVix": latest_pc.get("pcVix"),
        "pctCor1m": last_h.get("pctCor1m"),
        "pctVix": last_h.get("pctVix"),
        "pctVvix": last_h.get("pctVvix"),
        "pctSkew": last_h.get("pctSkew"),
        "zCor1m": last_h.get("zCor1m"),
        "zVix": last_h.get("zVix"),
        "zVvix": last_h.get("zVvix"),
        "zSkew": last_h.get("zSkew"),
        "rv10": last_h.get("rv10"),
        "rv20": last_h.get("rv20"),
        "vrp20": last_h.get("vrp20"),
        "vixRvRatio": last_h.get("vixRvRatio"),
        "ddDiv": last_h.get("ddDiv"),
        "nvdaRv20": last_h.get("nvdaRv20"),
        "rc20SpxNvda": last_h.get("rc20SpxNvda"),
        "d1Cor1mPct": last_h.get("d1Cor1mPct", 0.0),
        "d3Cor1mPct": last_h.get("d3Cor1mPct", 0.0),
        "d1Vix": last_h.get("d1Vix", 0.0),
        "d3Vix": last_h.get("d3Vix", 0.0),
        "d1Vvix": last_h.get("d1Vvix", 0.0),
        "d1Ts": last_h.get("d1Ts", 0.0),
        "d3Ts": last_h.get("d3Ts", 0.0),
        "d3Skew": last_h.get("d3Skew", 0.0),
        "velHits": last_h.get("velHits", 0),
        "fragilityScore": last_h.get("fragilityScore", 0.0),
        "stressScore": last_h.get("stressScore", 0.0),
    }

    base_dataset: Dict[str, Any] = {
        "schemaVersion": 2,
        "generatedAt": "",
        "alignedIndexDate": aligned_date,
        "intradayVixDate": aligned_date,
        "putCallDate": latest_pc["date"],
        "marketContext": base_market_context,
        "marketContextMeta": field_meta,
        "dataQuality": {
            "fetchMode": "full",
            "fallbackUsed": sorted(set(fallback_used)),
            "historyNullCounts": history_null_counts,
            "historyRows": len(history_rows),
            "crossAssetSources": {
                sym: cross_data.get(sym, {}).get("source", "missing")
                for sym in ("^GSPC", "NVDA")
            },
            "crossAssetGapFilledDates": {
                sym: cross_data.get(sym, {}).get("gapFilledDates", [])
                for sym in ("^GSPC", "NVDA")
            },
            "crossAssetGapFillSources": {
                sym: cross_data.get(sym, {}).get("gapFillSources", {})
                for sym in ("^GSPC", "NVDA")
            },
        },
        "spxChain": spx_chain,
        "techChains": tech_chains,
        "pcHistory": pc_history,
        "history": history_rows,
        "scenarios": scenarios,
    }

    return _apply_live_overlays(
        base_dataset,
        spx_chain,
        rt_quotes,
        fallback_used,
        etag_not_modified=spx_etag_not_modified,
    )


def check_critically_degraded(dataset: Dict[str, Any]) -> List[str]:
    """Return list of critical degradation reasons (non-empty -> exit 2 unless --allow-degraded)."""
    reasons: List[str] = []
    dq = dataset.get("dataQuality") or {}
    history = dataset.get("history") or []
    if len(history) < 60:
        reasons.append(f"history rows too short ({len(history)} < 60)")
    nulls = dq.get("historyNullCounts") or {}
    if nulls.get("spx", 0) > 0:
        reasons.append(f"history contains {nulls['spx']} SPX null rows")
    if nulls.get("nvda", 0) > 0:
        reasons.append(f"history contains {nulls['nvda']} NVDA null rows")
    chain = dataset.get("spxChain") or {}
    if int(chain.get("activeContracts") or 0) < 100:
        reasons.append(f"spxChain activeContracts too low ({chain.get('activeContracts')})")
    fb = set(dq.get("fallbackUsed") or [])
    for crit_field in ("vixCloseAligned", "vix3m", "cor1m"):
        if crit_field in fb:
            reasons.append(f"critical series fell back to hardcoded default: {crit_field}")
    return reasons


def inject_into_html(dataset: Dict[str, Any], html_path: Optional[Path] = None) -> bool:
    target = HTML_OUT if html_path is None else html_path
    if not target.exists():
        return False
    content = target.read_text(encoding="utf-8")
    start_tag = "/* __EMBEDDED_DATA_START__ */"
    end_tag = "/* __EMBEDDED_DATA_END__ */"
    if start_tag not in content or end_tag not in content:
        return False

    json_str = json.dumps(dataset, ensure_ascii=False, separators=(",", ":"))
    replacement = f"{start_tag}\nwindow.__INITIAL_MARKET_DATA__ = {json_str};\n{end_tag}"
    s_idx = content.index(start_tag)
    e_idx = content.index(end_tag) + len(end_tag)
    updated = content[:s_idx] + replacement + content[e_idx:]
    write_text_atomic(target, updated)
    return True


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="美股期权微观结构与流动性踩踏监控数据更新引擎")
    parser.add_argument(
        "--mode",
        choices=("full", "intraday"),
        default="full",
        help="拉取模式: full (全量EOD+多链) 或 intraday (盘中快路径: _SPX.json + CNBC RT)",
    )
    parser.add_argument(
        "--allow-degraded",
        action="store_true",
        help="即便数据严重降级仍返回退出码 0（默认返回 2）",
    )
    parser.add_argument(
        "--no-embed",
        action="store_true",
        help="跳过向 index.html 写入内嵌快照",
    )
    parser.add_argument(
        "--etag-cache",
        type=Path,
        default=None,
        help="ETag/Last-Modified 缓存 JSON 路径（用于 HTTP 304 跳过未变化抓取）",
    )
    args = parser.parse_args(argv)

    DATA_DIR.mkdir(parents=True, exist_ok=True)
    etag_cache = load_etag_cache(args.etag_cache)
    t0 = time.monotonic()
    dataset = build_dataset(mode=args.mode, etag_cache=etag_cache)
    elapsed = time.monotonic() - t0
    save_etag_cache(args.etag_cache, etag_cache)

    write_json_atomic(JSON_OUT, dataset, minified=True)
    print(
        f"\n[完成] 真实市场数据包已原子写入: {JSON_OUT} "
        f"(mode={dataset['dataQuality'].get('fetchMode')}, hash={dataset['payloadHash'][:12]}, {elapsed:.2f}s)"
    )

    if not args.no_embed:
        if inject_into_html(dataset):
            print(f"[完成] 已原子更新内嵌离线快照至: {HTML_OUT}")

    degraded_reasons = check_critically_degraded(dataset)
    if degraded_reasons:
        for reason in degraded_reasons:
            print(f"CRITICAL DEGRADED: {reason}", file=sys.stderr)
        if not args.allow_degraded:
            return 2

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
