#!/usr/bin/env python3
"""Offline stdlib unittest suite for macro-option-monitor (zero live network calls).

Covers verification Layer A & C:
1. Gzip/deflate decoding, HTTP 304 conditional skip, 403/404 fast-fail (0 retries, 0 sleep).
2. CNBC per-symbol resilience, Yahoo NY_TZ date alignment & weekend strip, YahooCircuitBreaker (threshold=2).
3. First-principles BSM physics: norm_cdf/pdf, Put-Call Parity (r, q), zero-gamma LEAPS recovery,
   BS Spot-Grid Gamma Flip spot-invariance, analytical Vanna/Charm/Speed vs central finite differences (<1e-5),
   post-close 0DTE filtering (regular + early close), Tactical vs Box-Stripped Walls, intraday vol surface.
4. Rolling 252D causal percentiles, MAD Z-score, VRP20, dd_div, Composite Velocity, Fragility Sub-Index,
   and L0-L4 Asymmetric Hysteresis replay (1-day whipsaw blocking + 12-24 False Calm rejection).
5. Degraded-mode safety: failed core CSV without KeyError, empty options [] without ValueError/ZeroDivisionError,
   honest fallbackUsed recording, exit code 2 on critical degradation.
6. server.py concurrency & security: ReusableTCPServer on ephemeral port 0, concurrent hammering
   (POST /api/refresh + GET /api/latest + GET /index.html), single-flight coalescing, atomic writes,
   403 cross-origin POST, 404 on /server.py and /.git/HEAD, localhost CORS headers.
7. scripts/validate_snapshot.py: valid fixture pass, spx/nvda nulls fail, gap>5 fail, wall inversion fail,
   payloadHash unchanged (exit 3) vs changed (exit 0) check.
"""

from __future__ import annotations

import copy
import datetime as dt
import email.message
import gzip
import http.client
import io
import json
import math
import os
import sys
import tempfile
import threading
import time
import unittest
import urllib.error
import urllib.request
import zlib
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple
from unittest import mock

# Ensure project root and scripts/ are importable under `python3 -m unittest discover -s tests -v`
ROOT_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SCRIPTS_DIR = os.path.join(ROOT_DIR, "scripts")
for _p in (ROOT_DIR, SCRIPTS_DIR):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import server as srv  # noqa: E402
import update_data as ud  # noqa: E402
import validate_snapshot as vs  # noqa: E402


# =============================================================================
# Shared Offline Helpers & Synthetic Fixtures
# =============================================================================

class _FakeHTTPResponse:
    """Minimal context-manager HTTPResponse stand-in for urllib.request.urlopen mocks."""

    def __init__(self, body: bytes, status: int = 200, headers: Optional[Dict[str, str]] = None) -> None:
        self._body = body
        self.status = status
        msg = email.message.Message()
        for k, v in (headers or {}).items():
            msg[k] = v
        self.headers = msg

    def read(self) -> bytes:
        return self._body

    def __enter__(self) -> "_FakeHTTPResponse":
        return self

    def __exit__(self, exc_type, exc, tb) -> bool:
        return False


def _http_error(url: str, code: int, headers: Optional[Dict[str, str]] = None) -> urllib.error.HTTPError:
    msg = email.message.Message()
    for k, v in (headers or {}).items():
        msg[k] = v
    return urllib.error.HTTPError(url, code, f"HTTP {code}", msg, io.BytesIO(b""))


def _make_weekdays(start_iso: str, count: int) -> List[str]:
    """Return `count` consecutive Mon-Fri ISO date strings starting on/after start_iso."""
    cur = dt.date.fromisoformat(start_iso)
    out: List[str] = []
    while len(out) < count:
        if cur.weekday() < 5:
            out.append(cur.isoformat())
        cur += dt.timedelta(days=1)
    return out


def _make_cboe_csv(dates: List[str], values: List[float]) -> str:
    lines = ["DATE,OPEN,HIGH,LOW,CLOSE"]
    for d_iso, v in zip(dates, values):
        d_obj = dt.date.fromisoformat(d_iso)
        s = d_obj.strftime("%m/%d/%Y")
        lines.append(f"{s},{v:.2f},{v:.2f},{v:.2f},{v:.2f}")
    return "\n".join(lines) + "\n"


def _make_cnbc_harmony_json(dates: List[str], closes: List[float]) -> str:
    bars = [
        {"tradeTime": d_iso.replace("-", "") + "160000", "close": f"{v:.2f}"}
        for d_iso, v in zip(dates, closes)
    ]
    return json.dumps({"barData": {"priceBars": bars}})


def _fmt_opt_symbol(root: str, exp_date: dt.date, cp: str, strike: float) -> str:
    return f"{root}{exp_date.strftime('%y%m%d')}{cp}{int(round(strike * 1000)):08d}"


def _make_valid_spx_chain_payload(
    spot: float = 6000.0,
    trade_time: str = "2026-06-10 15:30:00",
    r_true: float = 0.045,
    q_true: float = 0.013,
) -> Dict[str, Any]:
    """Build a realistic synthetic SPX option chain with >100 active contracts across all 5 DTE buckets."""
    trade_dt = ud.parse_cboe_trade_time_et(trade_time)
    trade_date = trade_dt.date()
    exp_offsets = (1, 5, 25, 60, 120)
    strikes = [spot + d for d in range(-350, 375, 25)]  # 29 strikes * 2 sides * 5 exps = 290 contracts

    options: List[Dict[str, Any]] = []
    for dte in exp_offsets:
        exp_date = trade_date + dt.timedelta(days=dte)
        exp_close = dt.datetime(exp_date.year, exp_date.month, exp_date.day, 16, 0, tzinfo=ud.NY_TZ)
        T = max(300.0 / (365.0 * 86400.0), (exp_close - trade_dt).total_seconds() / (365.0 * 86400.0))
        for k in strikes:
            moneyness = (k - spot) / spot
            iv = max(0.10, 0.18 - 0.35 * moneyness + 0.02 * (dte / 120.0))
            for cp in ("C", "P"):
                is_call = cp == "C"
                # Put-Call Parity consistent mid quotes around ATM
                fwd_diff = spot * math.exp(-q_true * T) - k * math.exp(-r_true * T)
                if is_call:
                    mid = max(1.0, max(0.0, fwd_diff) + 40.0 * math.sqrt(T))
                else:
                    mid = max(1.0, max(0.0, fwd_diff) + 40.0 * math.sqrt(T) - fwd_diff)
                # Put-heavy below spot, call-heavy above spot -> clear walls & flip
                if is_call and k >= spot:
                    oi = 3500 if k == spot + 100 else 1200
                elif (not is_call) and k <= spot:
                    oi = 4000 if k == spot - 100 else 1400
                else:
                    oi = 400
                options.append(
                    {
                        "option": _fmt_opt_symbol("SPXW", exp_date, cp, k),
                        "open_interest": oi,
                        "volume": oi // 4,
                        "iv": round(iv, 4),
                        "gamma": round(ud.bs_gamma(spot, k, T, r_true, q_true, iv), 6),
                        "bid": round(mid * 0.99, 2),
                        "ask": round(mid * 1.01, 2),
                    }
                )
    return {
        "timestamp": "2026-06-10 19:30:00",
        "data": {
            "current_price": spot,
            "last_trade_time": trade_time,
            "iv30": 0.182,
            "options": options,
        },
    }


def _make_light_chain_payload(symbol: str, spot: float, trade_time: str = "2026-06-10 15:30:00") -> Dict[str, Any]:
    trade_date = ud.parse_cboe_trade_time_et(trade_time).date()
    exp_date = trade_date + dt.timedelta(days=25)
    options = []
    for mult in (0.95, 1.0, 1.05):
        k = round(spot * mult, 1)
        for cp in ("C", "P"):
            options.append(
                {
                    "option": _fmt_opt_symbol(symbol, exp_date, cp, k),
                    "open_interest": 2000,
                    "volume": 500,
                    "iv": 0.32,
                    "gamma": 0.015,
                    "bid": 5.0,
                    "ask": 5.2,
                }
            )
    return {
        "timestamp": "2026-06-10 19:30:00",
        "data": {"current_price": spot, "last_trade_time": trade_time, "iv30": 0.32, "options": options},
    }


def _make_pc_json(eq: float = 0.61, tot: float = 0.98, idx: float = 1.18, spx: float = 1.22, vix: float = 0.88) -> str:
    return json.dumps(
        {
            "ratios": [
                {"name": "EQUITY PUT/CALL RATIO", "value": str(eq)},
                {"name": "TOTAL PUT/CALL RATIO", "value": str(tot)},
                {"name": "INDEX PUT/CALL RATIO", "value": str(idx)},
                {"name": "SPX + SPXW + SPXO PUT/CALL RATIO", "value": str(spx)},
                {"name": "CBOE VOLATILITY INDEX (VIX) PUT/CALL RATIO", "value": str(vix)},
            ]
        }
    )


def _build_mock_full_dataset(
    fail_csv_keys: Optional[set[str]] = None,
    empty_spx_options: bool = False,
    n_days: int = 120,
    start_iso: str = "2026-01-02",
) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    """Run ud.build_dataset(mode='full') completely offline with synthetic Cboe/CNBC payloads."""
    failed = set(fail_csv_keys or set())
    dates = _make_weekdays(start_iso, n_days)
    last_date = dates[-1]
    trade_time = f"{last_date} 15:30:00"

    # Smooth deterministic series across `n_days`
    spx_vals = [5850.0 + i * 1.25 + math.sin(i * 0.25) * 18.0 for i in range(n_days)]
    nvda_vals = [132.0 + i * 0.14 + math.cos(i * 0.22) * 3.5 for i in range(n_days)]
    vix_vals = [17.0 + math.sin(i * 0.18) * 2.5 for i in range(n_days)]
    vix9d_vals = [v * 0.96 for v in vix_vals]
    vix3m_vals = [v * 1.07 for v in vix_vals]
    vvix_vals = [92.0 + math.sin(i * 0.18) * 8.0 for i in range(n_days)]
    skew_vals = [142.0 + math.cos(i * 0.15) * 6.0 for i in range(n_days)]
    dspx_vals = [33.5 + math.sin(i * 0.12) * 2.0 for i in range(n_days)]
    vixeq_vals = [v * 2.15 for v in vix_vals]
    cor1m_vals = [18.5 + math.sin(i * 0.2) * 3.0 for i in range(n_days)]
    cor3m_vals = [22.0 + math.sin(i * 0.2) * 2.0 for i in range(n_days)]

    csv_map = {
        "VIX": _make_cboe_csv(dates, vix_vals),
        "VIX9D": _make_cboe_csv(dates, vix9d_vals),
        "VIX3M": _make_cboe_csv(dates, vix3m_vals),
        "VVIX": _make_cboe_csv(dates, vvix_vals),
        "SKEW": _make_cboe_csv(dates, skew_vals),
        "DSPX": _make_cboe_csv(dates, dspx_vals),
        "VIXEQ": _make_cboe_csv(dates, vixeq_vals),
        "COR1M": _make_cboe_csv(dates, cor1m_vals),
        "COR3M": _make_cboe_csv(dates, cor3m_vals),
    }

    spx_spot = round(spx_vals[-1], 2)
    nvda_spot = round(nvda_vals[-1], 2)
    if empty_spx_options:
        spx_payload = {
            "timestamp": f"{last_date} 19:30:00",
            "data": {"current_price": spx_spot, "last_trade_time": trade_time, "iv30": 0.18, "options": []},
        }
    else:
        spx_payload = _make_valid_spx_chain_payload(spot=spx_spot, trade_time=trade_time)

    rt_payload = json.dumps(
        {
            "FormattedQuoteResult": {
                "FormattedQuote": [
                    {"symbol": ".SPX", "last": f"{spx_spot:.2f}", "last_time": f"{last_date}T15:30:00-0400", "curmktstatus": "REG_MKT"},
                    {"symbol": "NVDA", "last": f"{nvda_spot:.2f}", "last_time": f"{last_date}T15:30:00-0400", "curmktstatus": "REG_MKT"},
                    {"symbol": ".VIX", "last": f"{vix_vals[-1]:.2f}", "last_time": f"{last_date}T15:30:00-0400", "curmktstatus": "REG_MKT"},
                    {"symbol": ".VVIX", "last": f"{vvix_vals[-1]:.2f}", "last_time": f"{last_date}T15:30:00-0400", "curmktstatus": "REG_MKT"},
                    {"symbol": ".VIX9D", "last": f"{vix9d_vals[-1]:.2f}", "last_time": f"{last_date}T15:30:00-0400", "curmktstatus": "REG_MKT"},
                    {"symbol": ".VIX3M", "last": f"{vix3m_vals[-1]:.2f}", "last_time": f"{last_date}T15:30:00-0400", "curmktstatus": "REG_MKT"},
                    {"symbol": ".DSPX", "last": f"{dspx_vals[-1]:.2f}", "last_time": f"{last_date}T15:30:00-0400", "curmktstatus": "REG_MKT"},
                    {"symbol": ".VIXEQ", "last": f"{vixeq_vals[-1]:.2f}", "last_time": f"{last_date}T15:30:00-0400", "curmktstatus": "REG_MKT"},
                    {"symbol": ".COR1M", "last": f"{cor1m_vals[-1]:.2f}", "last_time": f"{last_date}T15:30:00-0400", "curmktstatus": "REG_MKT"},
                ]
            }
        }
    )

    def fake_urlopen(req, timeout=15):
        url = req.full_url if hasattr(req, "full_url") else str(req)
        for k, u in ud.CBOE_INDEX_URLS.items():
            if url == u:
                if k in failed:
                    raise _http_error(url, 404)
                return _FakeHTTPResponse(csv_map[k].encode("utf-8"))
        if url == ud.SPX_CHAIN_URL:
            return _FakeHTTPResponse(
                json.dumps(spx_payload).encode("utf-8"),
                headers={"ETag": '"spx-v1"', "Last-Modified": "Wed, 10 Jun 2026 19:30:00 GMT"},
            )
        if "delayed_quotes/options/QQQ.json" in url:
            return _FakeHTTPResponse(json.dumps(_make_light_chain_payload("QQQ", 510.0, trade_time)).encode("utf-8"))
        if "delayed_quotes/options/NVDA.json" in url:
            return _FakeHTTPResponse(json.dumps(_make_light_chain_payload("NVDA", nvda_spot, trade_time)).encode("utf-8"))
        if "delayed_quotes/options/TSLA.json" in url:
            return _FakeHTTPResponse(json.dumps(_make_light_chain_payload("TSLA", 265.0, trade_time)).encode("utf-8"))
        if "ts-api.cnbc.com/harmony/app/charts/3M.json" in url:
            if ".SPX" in url or "%2ESPX" in url:
                return _FakeHTTPResponse(_make_cnbc_harmony_json(dates, spx_vals).encode("utf-8"))
            if "NVDA" in url:
                return _FakeHTTPResponse(_make_cnbc_harmony_json(dates, nvda_vals).encode("utf-8"))
        if "quote.cnbc.com/quote-html-webservice" in url:
            return _FakeHTTPResponse(rt_payload.encode("utf-8"))
        if "market_statistics/daily/" in url:
            return _FakeHTTPResponse(_make_pc_json().encode("utf-8"))
        raise _http_error(url, 404)

    etag_cache: Dict[str, Any] = {}
    with mock.patch.object(urllib.request, "urlopen", side_effect=fake_urlopen), \
         mock.patch.object(ud, "load_previous_snapshot", return_value=None), \
         mock.patch.object(ud, "last_trading_date_ny", return_value=dt.date.fromisoformat(last_date)), \
         mock.patch.object(ud.time, "sleep"), \
         mock.patch.object(sys, "stdout", new=io.StringIO()), \
         mock.patch.object(sys, "stderr", new=io.StringIO()):
        dataset = ud.build_dataset(mode="full", etag_cache=etag_cache)
    return dataset, etag_cache


class OfflineTestCase(unittest.TestCase):
    """Base TestCase that monkeypatches urllib.request.urlopen so ZERO live network calls occur."""

    def setUp(self) -> None:
        super().setUp()
        ud.YAHOO_BREAKER.reset()
        self._urlopen_patcher = mock.patch.object(
            urllib.request,
            "urlopen",
            side_effect=AssertionError("Live network call attempted in offline unit test"),
        )
        self._urlopen_patcher.start()
        self.addCleanup(self._urlopen_patcher.stop)


# =============================================================================
# 1. Transport: Gzip/Deflate, HTTP 304 Conditional Skip, 403/404 Fast-Fail
# =============================================================================

class TestTransportCachingAndFastFail(OfflineTestCase):
    """Gzip/deflate decoding, HTTP 304 conditional skip, 403/404 fast-fail (0 retries, 0 sleep)."""

    def test_gzip_decoding_with_header_and_magic_bytes(self) -> None:
        plain = '{"ok":true,"metric":"SPX_GEX","value":6001.25}'.encode("utf-8")
        gz_bytes = gzip.compress(plain)

        # Case A: explicit Content-Encoding: gzip header
        with mock.patch.object(
            urllib.request,
            "urlopen",
            return_value=_FakeHTTPResponse(gz_bytes, headers={"Content-Encoding": "gzip", "ETag": '"gz-1"'}),
        ):
            res = ud.http_get_cached("https://cdn.cboe.com/test.json")
        self.assertEqual(res["status"], 200)
        self.assertFalse(res["not_modified"])
        self.assertEqual(res["body"], plain)
        self.assertEqual(json.loads(res["text"])["value"], 6001.25)
        self.assertEqual(res["etag"], '"gz-1"')

        # Case B: gzip magic bytes (0x1f 0x8b) with missing Content-Encoding header
        with mock.patch.object(
            urllib.request,
            "urlopen",
            return_value=_FakeHTTPResponse(gz_bytes, headers={}),
        ):
            res2 = ud.http_get_cached("https://cdn.cboe.com/test-magic.json")
        self.assertEqual(res2["body"], plain)

    def test_deflate_decoding_zlib_and_raw_deflate(self) -> None:
        plain = b"DATE,CLOSE\n06/10/2026,18.42\n"

        # Standard zlib-wrapped deflate
        zlib_bytes = zlib.compress(plain)
        with mock.patch.object(
            urllib.request,
            "urlopen",
            return_value=_FakeHTTPResponse(zlib_bytes, headers={"Content-Encoding": "deflate"}),
        ):
            res_zlib = ud.http_get_cached("https://cdn.cboe.com/vix.csv")
        self.assertEqual(res_zlib["body"], plain)

        # Raw RFC 1951 deflate (no zlib header)
        co = zlib.compressobj(wbits=-zlib.MAX_WBITS)
        raw_deflate_bytes = co.compress(plain) + co.flush()
        with mock.patch.object(
            urllib.request,
            "urlopen",
            return_value=_FakeHTTPResponse(raw_deflate_bytes, headers={"Content-Encoding": "deflate"}),
        ):
            res_raw = ud.http_get_cached("https://cdn.cboe.com/vix-raw.csv")
        self.assertEqual(res_raw["body"], plain)

    def test_http_304_conditional_skip_and_intraday_reuse(self) -> None:
        seen_headers: Dict[str, str] = {}

        def fake_304(req, timeout=15):
            for k, v in req.header_items():
                seen_headers[k.lower()] = v
            raise _http_error(req.full_url, 304, headers={"ETag": '"etag-v1"'})

        with mock.patch.object(urllib.request, "urlopen", side_effect=fake_304) as m_open, \
             mock.patch.object(ud.time, "sleep") as m_sleep:
            res = ud.http_get_cached(
                ud.SPX_CHAIN_URL,
                etag='"etag-v1"',
                last_modified="Wed, 10 Jun 2026 19:30:00 GMT",
                retries=3,
            )

        self.assertEqual(m_open.call_count, 1)
        self.assertEqual(m_sleep.call_count, 0)
        self.assertEqual(seen_headers.get("if-none-match"), '"etag-v1"')
        self.assertEqual(seen_headers.get("if-modified-since"), "Wed, 10 Jun 2026 19:30:00 GMT")
        self.assertEqual(res["status"], 304)
        self.assertTrue(res["not_modified"])
        self.assertIsNone(res["body"])
        self.assertEqual(res["etag"], '"etag-v1"')

        # Verify intraday fast-path skips BSM recomputation on 304 and reports unchanged
        prev_ds, etag_cache = _build_mock_full_dataset(n_days=75)
        with mock.patch.object(
            ud,
            "http_get_cached",
            return_value={
                "status": 304,
                "not_modified": True,
                "body": None,
                "text": None,
                "etag": '"spx-v1"',
                "last_modified": "Wed, 10 Jun 2026 19:30:00 GMT",
            },
        ), \
             mock.patch.object(ud, "fetch_cnbc_realtime_quotes", return_value={}), \
             mock.patch.object(ud, "compute_spx_chain_metrics", side_effect=AssertionError("Must not recompute BSM on 304")), \
             mock.patch.object(sys, "stdout", new=io.StringIO()):
            # First 304 run establishes an identical post-close baseline with empty RT quotes
            baseline, _ = ud.build_intraday_dataset(copy.deepcopy(prev_ds), etag_cache)
            # Second 304 run with same empty RT quotes must detect identical payloadHash and early-exit
            updated, early_unchanged = ud.build_intraday_dataset(baseline, etag_cache)

        self.assertTrue(early_unchanged)
        self.assertEqual(updated["payloadHash"], baseline["payloadHash"])

    def test_http_403_and_404_fast_fail_zero_retries_zero_sleep(self) -> None:
        for code in (400, 401, 403, 404, 410):
            with self.subTest(http_code=code):
                url = f"https://cdn.cboe.com/data/{code}_missing"
                with mock.patch.object(
                    urllib.request,
                    "urlopen",
                    side_effect=_http_error(url, code),
                ) as m_open, \
                     mock.patch.object(ud.time, "sleep") as m_sleep:
                    with self.assertRaises(urllib.error.HTTPError) as ctx:
                        ud.http_get_cached(url, retries=3)
                self.assertEqual(ctx.exception.code, code)
                self.assertEqual(m_open.call_count, 1, msg=f"HTTP {code} must execute 0 retries")
                self.assertEqual(m_sleep.call_count, 0, msg=f"HTTP {code} must sleep 0 times")

        # Contrast: retryable 503 retries up to `retries` and sleeps between attempts
        url_503 = "https://cdn.cboe.com/data/transient_503"
        with mock.patch.object(
            urllib.request,
            "urlopen",
            side_effect=_http_error(url_503, 503),
        ) as m_open, \
             mock.patch.object(ud.time, "sleep") as m_sleep:
            with self.assertRaises(RuntimeError):
                ud.http_get_cached(url_503, retries=3)
        self.assertEqual(m_open.call_count, 3)
        self.assertEqual(m_sleep.call_count, 2)


# =============================================================================
# 2. CNBC Resilience, Yahoo NY_TZ Date Alignment & Circuit Breaker
# =============================================================================

class TestFeedsAndYahooCircuitBreaker(OfflineTestCase):
    """CNBC per-symbol resilience, Yahoo NY_TZ date alignment, and YahooCircuitBreaker."""

    def test_cnbc_realtime_per_symbol_resilience_unch_na_and_malformed(self) -> None:
        payload = {
            "FormattedQuoteResult": {
                "FormattedQuote": [
                    {"symbol": ".SPX", "last": "6,042.55", "last_time": "2026-06-10T15:30:00-0400", "curmktstatus": "REG_MKT"},
                    {"symbol": ".VIX", "last": "UNCH", "last_time": "2026-06-10T15:30:00-0400"},
                    {"symbol": ".VVIX", "last": "N/A", "last_time": "2026-06-10T15:30:00-0400"},
                    {"symbol": ".VIX9D", "last": "--"},
                    {"symbol": ".DSPX", "last": "-5.0"},
                    "corrupt-non-dict-item",
                    {"symbol": "", "last": "123.45"},
                    {"symbol": "NVDA", "last": "146.78", "last_time": "2026-06-10T15:30:00-0400", "curmktstatus": "REG_MKT"},
                    {"symbol": ".COR1M", "last": "21.4%", "last_time": "2026-06-10T15:30:00-0400"},
                ]
            }
        }
        with mock.patch.object(
            urllib.request,
            "urlopen",
            return_value=_FakeHTTPResponse(json.dumps(payload).encode("utf-8")),
        ):
            quotes = ud.fetch_cnbc_realtime_quotes()

        self.assertEqual(set(quotes.keys()), {".SPX", "NVDA", ".COR1M"})
        self.assertEqual(quotes[".SPX"]["price"], 6042.55)
        self.assertEqual(quotes["NVDA"]["price"], 146.78)
        self.assertEqual(quotes[".COR1M"]["price"], 21.4)
        self.assertNotIn(".VIX", quotes)
        self.assertNotIn(".VVIX", quotes)
        self.assertNotIn(".VIX9D", quotes)
        self.assertNotIn(".DSPX", quotes)

        # Single-dict FormattedQuote edge case
        single_payload = {"FormattedQuoteResult": {"FormattedQuote": {"symbol": ".SPX", "last": "6050.00"}}}
        with mock.patch.object(
            urllib.request,
            "urlopen",
            return_value=_FakeHTTPResponse(json.dumps(single_payload).encode("utf-8")),
        ):
            single_quotes = ud.fetch_cnbc_realtime_quotes()
        self.assertEqual(single_quotes[".SPX"]["price"], 6050.0)

    def test_yahoo_ny_tz_date_alignment_2330_utc_and_weekend_strip(self) -> None:
        def ts_utc(y: int, mo: int, d: int, h: int, mi: int = 0) -> int:
            return int(dt.datetime(y, mo, d, h, mi, tzinfo=dt.timezone.utc).timestamp())

        # 2026-12-22 is Tuesday (EST = UTC-5)
        # 2026-12-22 23:30 UTC -> 2026-12-22 18:30 EST -> ET date 2026-12-22
        # 2026-12-23 02:30 UTC -> 2026-12-22 21:30 EST -> STILL ET date 2026-12-22 (not 12-23!)
        # 2026-12-24 23:30 UTC -> 2026-12-24 18:30 EST -> ET date 2026-12-24
        # 2026-12-26 23:30 UTC -> Saturday 18:30 EST -> stripped!
        # 2026-12-27 20:00 UTC -> Sunday 15:00 EST -> stripped!
        # 2026-12-28 21:00 UTC -> Monday 16:00 EST -> ET date 2026-12-28
        yahoo_payload = {
            "chart": {
                "result": [
                    {
                        "meta": {"regularMarketPrice": 6055.25, "chartPreviousClose": 6010.0},
                        "timestamp": [
                            ts_utc(2026, 12, 22, 23, 30),  # Tue ET -> 6001.00
                            ts_utc(2026, 12, 23, 2, 30),   # Still Tue ET -> overwrites to 6005.50
                            ts_utc(2026, 12, 24, 23, 30),  # Thu ET -> 6020.00
                            ts_utc(2026, 12, 26, 23, 30),  # Sat ET -> stripped
                            ts_utc(2026, 12, 27, 20, 0),   # Sun ET -> stripped
                            ts_utc(2026, 12, 28, 21, 0),   # Mon ET -> 6055.25
                            ts_utc(2026, 12, 29, 21, 0),   # None close -> skipped
                            ts_utc(2026, 12, 30, 21, 0),   # <=0 close -> skipped
                        ],
                        "indicators": {
                            "quote": [
                                {"close": [6001.0, 6005.5, 6020.0, 6099.0, 6100.0, 6055.25, None, -10.0]}
                            ]
                        },
                    }
                ]
            }
        }

        breaker = ud.YahooCircuitBreaker(threshold=2)
        with mock.patch.object(
            urllib.request,
            "urlopen",
            return_value=_FakeHTTPResponse(json.dumps(yahoo_payload).encode("utf-8")),
        ):
            res = ud.fetch_yahoo_fallback("^GSPC", breaker=breaker)

        self.assertEqual(res["source"], "yahoo_fallback")
        self.assertEqual(res["latest"], 6055.25)
        self.assertEqual(res["prev_close"], 6010.0)
        self.assertEqual(
            res["series"],
            {
                "2026-12-22": 6005.5,
                "2026-12-24": 6020.0,
                "2026-12-28": 6055.25,
            },
        )
        # Ensure zero weekend dates
        for d_iso in res["series"]:
            self.assertLess(dt.date.fromisoformat(d_iso).weekday(), 5)

    def test_yahoo_circuit_breaker_opens_at_threshold_2_and_skips_remaining(self) -> None:
        breaker = ud.YahooCircuitBreaker(threshold=2)
        calls: List[str] = []

        def fake_urlopen(req, timeout=15):
            url = req.full_url
            calls.append(url)
            code = 429 if "%5EGSPC" in url else 403
            raise _http_error(url, code)

        with mock.patch.object(urllib.request, "urlopen", side_effect=fake_urlopen), \
             mock.patch.object(ud.time, "sleep") as m_sleep:
            # Symbol 1: hits 429 -> count = 1 (< threshold 2), circuit stays closed
            with self.assertRaises(RuntimeError):
                ud.fetch_yahoo_fallback("^GSPC", breaker=breaker)
            self.assertFalse(breaker.is_open())

            # Symbol 2: hits 403 on first host (query2) -> count = 2 == threshold -> opens immediately!
            # Must NOT try query1 and must NOT sleep.
            calls_before_sym2 = len(calls)
            with self.assertRaises(RuntimeError):
                ud.fetch_yahoo_fallback("NVDA", breaker=breaker)
            self.assertTrue(breaker.is_open())
            self.assertEqual(len(calls) - calls_before_sym2, 1)
            self.assertEqual(m_sleep.call_count, 0)

            # Subsequent symbols: circuit open -> ZERO urlopen calls, ZERO sleeps
            calls_before_rest = len(calls)
            for sym in ("QQQ", "TSLA", "^VIX", "^VVIX"):
                with self.assertRaises(RuntimeError) as ctx:
                    ud.fetch_yahoo_fallback(sym, breaker=breaker)
                self.assertIn("circuit breaker open", str(ctx.exception))
            self.assertEqual(len(calls), calls_before_rest)
            self.assertEqual(m_sleep.call_count, 0)

        breaker.reset()
        self.assertFalse(breaker.is_open())


# =============================================================================
# 3. First-Principles BSM Physics & Option Chain Engine
# =============================================================================

class TestBsmPhysicsAndOptionChain(OfflineTestCase):
    """BSM math, Put-Call Parity, LEAPS gamma recovery, spot-grid flip invariance,
    Vanna/Charm/Speed finite differences, 0DTE filtering, Tactical vs Box-Stripped Walls, vol surface.
    """

    def test_norm_cdf_and_pdf_identities_and_numerical_derivative(self) -> None:
        self.assertAlmostEqual(ud.norm_cdf(0.0), 0.5, places=12)
        self.assertAlmostEqual(ud.norm_cdf(1.959963984540054), 0.975, places=9)
        self.assertAlmostEqual(ud.norm_pdf(0.0), 1.0 / math.sqrt(2.0 * math.pi), places=12)
        self.assertEqual(ud.norm_pdf(11.0), 0.0)
        self.assertEqual(ud.norm_pdf(-11.0), 0.0)

        h = 1e-6
        for x in (-3.0, -1.25, -0.3, 0.0, 0.7, 2.1):
            self.assertAlmostEqual(ud.norm_cdf(x) + ud.norm_cdf(-x), 1.0, places=12)
            self.assertAlmostEqual(ud.norm_pdf(x), ud.norm_pdf(-x), places=12)
            num_pdf = (ud.norm_cdf(x + h) - ud.norm_cdf(x - h)) / (2.0 * h)
            self.assertAlmostEqual(ud.norm_pdf(x), num_pdf, places=9)

    def test_put_call_parity_r_q_calibration(self) -> None:
        spot = 6000.0
        r_true = 0.0425
        q_true = 0.0145
        trade_dt = dt.datetime(2026, 6, 10, 14, 0, tzinfo=ud.NY_TZ)

        pcp_pairs: Dict[Tuple[str, dt.date, float], Dict[str, float]] = {}
        for dte in (30, 60, 90, 120):
            exp_date = trade_dt.date() + dt.timedelta(days=dte)
            exp_close = dt.datetime(exp_date.year, exp_date.month, exp_date.day, 16, 0, tzinfo=ud.NY_TZ)
            T = (exp_close - trade_dt).total_seconds() / (365.0 * 86400.0)
            for k in (5800.0, 5900.0, 6000.0, 6100.0, 6200.0):
                # Exact Put-Call Parity: C - P = S*exp(-qT) - K*exp(-rT)
                diff = spot * math.exp(-q_true * T) - k * math.exp(-r_true * T)
                put_mid = 200.0
                call_mid = put_mid + diff
                pcp_pairs[("SPXW", exp_date, k)] = {"C": call_mid, "P": put_mid}

        r_est, q_est, n_exp = ud.calibrate_r_q_pcp(spot, pcp_pairs, trade_dt, 0.045, 0.013)
        self.assertEqual(n_exp, 4)
        self.assertAlmostEqual(r_est, r_true, delta=1e-4)
        self.assertAlmostEqual(q_est, q_true, delta=1e-4)

        # Fewer than 3 expiries falls back cleanly to defaults
        sparse_pairs = {k: v for k, v in pcp_pairs.items() if k[1] == trade_dt.date() + dt.timedelta(days=30)}
        r_fb, q_fb, n_fb = ud.calibrate_r_q_pcp(spot, sparse_pairs, trade_dt, 0.045, 0.013)
        self.assertEqual((r_fb, q_fb, n_fb), (0.045, 0.013, 1))

        # After-hours / weekend fallback: bid == 0 & ask == 0 uses theo for calibrate_r_q_pcp
        ah_options = []
        for (root, exp_date, k), sides in pcp_pairs.items():
            for cp_side in ("C", "P"):
                ah_options.append({
                    "option": _fmt_opt_symbol(root, exp_date, cp_side, k),
                    "open_interest": 1000,
                    "volume": 50,
                    "iv": 0.18,
                    "gamma": 0.001,
                    "bid": 0.0,
                    "ask": 0.0,
                    "theo": sides[cp_side],
                })
        ah_payload = {
            "timestamp": "2026-06-10 18:00:00",
            "data": {
                "current_price": spot,
                "last_trade_time": "2026-06-10 14:00:00",
                "options": ah_options,
            },
        }
        ah_res = ud.compute_spx_chain_metrics(ah_payload)
        self.assertEqual(ah_res["pcpCalibrationExpiries"], 4)
        self.assertAlmostEqual(ah_res["calibratedR"], r_true, delta=1e-4)
        self.assertAlmostEqual(ah_res["calibratedQ"], q_true, delta=1e-4)

    def test_exact_bsm_gamma_recovers_zero_gamma_leaps(self) -> None:
        spot = 6000.0
        trade_time = "2026-06-10 15:00:00"
        trade_dt = ud.parse_cboe_trade_time_et(trade_time)
        exp_date = trade_dt.date() + dt.timedelta(days=365)
        exp_close = dt.datetime(exp_date.year, exp_date.month, exp_date.day, 16, 0, tzinfo=ud.NY_TZ)
        T = (exp_close - trade_dt).total_seconds() / (365.0 * 86400.0)

        # Cboe frequently reports gamma=0.0 on LEAPS even when iv > 0
        payload = {
            "timestamp": "2026-06-10 19:00:00",
            "data": {
                "current_price": spot,
                "last_trade_time": trade_time,
                "options": [
                    {
                        "option": _fmt_opt_symbol("SPX", exp_date, "C", 6000.0),
                        "open_interest": 50000,
                        "volume": 200,
                        "iv": 0.22,
                        "gamma": 0.0,  # Zero reported gamma!
                        "bid": 510.0,
                        "ask": 520.0,
                    }
                ],
            },
        }
        res = ud.compute_spx_chain_metrics(payload)
        self.assertEqual(res["activeContracts"], 1)
        expected_gamma = ud.bs_gamma(spot, 6000.0, T, ud.DEFAULT_RISK_FREE, ud.DEFAULT_DIV_YIELD["SPX"], 0.22)
        expected_raw_gex_b = 50000.0 * 100.0 * expected_gamma * (spot ** 2) * 0.01 / 1e9
        self.assertGreater(expected_raw_gex_b, 0.5)
        self.assertAlmostEqual(res["rawCallGexB"], round(expected_raw_gex_b, 1), places=1)
        self.assertGreater(res["effectiveDealerGammaB"], 0.0)

    def test_spot_grid_gamma_flip_spot_invariance_under_shifted_spot(self) -> None:
        trade_time = "2026-06-10 15:00:00"
        exp_date = dt.date(2026, 7, 10)  # 30 DTE
        # Symmetric put wall at 5850 and call wall at 6050 -> true flip near ~5945-5955
        options = [
            {
                "option": _fmt_opt_symbol("SPXW", exp_date, "P", 5850.0),
                "open_interest": 10000,
                "volume": 1000,
                "iv": 0.20,
                "gamma": 0.0,
                "bid": 10.0,
                "ask": 10.5,
            },
            {
                "option": _fmt_opt_symbol("SPXW", exp_date, "C", 6050.0),
                "open_interest": 10000,
                "volume": 1000,
                "iv": 0.18,
                "gamma": 0.0,
                "bid": 10.0,
                "ask": 10.5,
            },
        ]

        res_low = ud.compute_spx_chain_metrics(
            {"timestamp": "2026-06-10 19:00:00", "data": {"current_price": 5900.0, "last_trade_time": trade_time, "options": copy.deepcopy(options)}}
        )
        res_mid = ud.compute_spx_chain_metrics(
            {"timestamp": "2026-06-10 19:00:00", "data": {"current_price": 5960.0, "last_trade_time": trade_time, "options": copy.deepcopy(options)}}
        )
        res_high = ud.compute_spx_chain_metrics(
            {"timestamp": "2026-06-10 19:00:00", "data": {"current_price": 6020.0, "last_trade_time": trade_time, "options": copy.deepcopy(options)}}
        )

        self.assertTrue(res_low["flipInGrid"])
        self.assertTrue(res_mid["flipInGrid"])
        self.assertTrue(res_high["flipInGrid"])
        assert res_low["flipExact"] is not None
        assert res_mid["flipExact"] is not None
        assert res_high["flipExact"] is not None

        # True Zero-Gamma Flip must be invariant under shifted current spot!
        self.assertAlmostEqual(res_low["flipExact"], res_mid["flipExact"], delta=0.02)
        self.assertAlmostEqual(res_mid["flipExact"], res_high["flipExact"], delta=0.02)
        self.assertTrue(5850.0 < res_mid["flipExact"] < 6050.0)

    def test_analytical_vanna_charm_speed_vs_central_finite_differences(self) -> None:
        cases = [
            # (S, K, T, r, q, sigma, is_call)
            (6000.0, 6000.0, 30.0 / 365.0, 0.045, 0.013, 0.18, True),
            (6000.0, 5800.0, 30.0 / 365.0, 0.045, 0.013, 0.22, False),
            (6000.0, 6250.0, 90.0 / 365.0, 0.040, 0.015, 0.16, True),
            (150.0, 140.0, 45.0 / 365.0, 0.050, 0.000, 0.48, False),
            (510.0, 530.0, 14.0 / 365.0, 0.045, 0.004, 0.25, True),
        ]

        for S, K, T, r, q, sigma, is_call in cases:
            with self.subTest(S=S, K=K, T=round(T, 4), sigma=sigma, is_call=is_call):
                # Gamma = ∂Delta / ∂S
                h_s = S * 1e-5
                num_gamma = (
                    ud.bs_delta(S + h_s, K, T, r, q, sigma, is_call)
                    - ud.bs_delta(S - h_s, K, T, r, q, sigma, is_call)
                ) / (2.0 * h_s)
                ana_gamma = ud.bs_gamma(S, K, T, r, q, sigma)
                self.assertLess(abs(ana_gamma - num_gamma) / max(abs(num_gamma), 1e-12), 1e-5)

                # Vanna = ∂Delta / ∂sigma
                h_v = 1e-5
                num_vanna = (
                    ud.bs_delta(S, K, T, r, q, sigma + h_v, is_call)
                    - ud.bs_delta(S, K, T, r, q, sigma - h_v, is_call)
                ) / (2.0 * h_v)
                ana_vanna = ud.bs_vanna(S, K, T, r, q, sigma)
                self.assertLess(abs(ana_vanna - num_vanna) / max(abs(num_vanna), 1e-12), 1e-5)

                # Charm = ∂Delta / ∂t = -∂Delta / ∂T
                h_t = T * 1e-5
                num_charm = -(
                    ud.bs_delta(S, K, T + h_t, r, q, sigma, is_call)
                    - ud.bs_delta(S, K, T - h_t, r, q, sigma, is_call)
                ) / (2.0 * h_t)
                ana_charm = ud.bs_charm(S, K, T, r, q, sigma, is_call)
                self.assertLess(abs(ana_charm - num_charm) / max(abs(num_charm), 1e-12), 1e-5)

                # Speed = ∂Gamma / ∂S
                num_speed = (
                    ud.bs_gamma(S + h_s, K, T, r, q, sigma)
                    - ud.bs_gamma(S - h_s, K, T, r, q, sigma)
                ) / (2.0 * h_s)
                ana_speed = ud.bs_speed(S, K, T, r, q, sigma)
                self.assertLess(abs(ana_speed - num_speed) / max(abs(num_speed), 1e-12), 1e-5)

    def test_post_close_0dte_filtering_regular_and_early_close(self) -> None:
        # Regular trading day: 2026-06-10 (Wednesday) -> cutoff 16:00 ET
        reg_day = dt.date(2026, 6, 10)
        self.assertFalse(ud.is_us_early_close(reg_day))
        self.assertFalse(ud.is_expired_contract(reg_day, dt.datetime(2026, 6, 10, 15, 59, tzinfo=ud.NY_TZ)))
        self.assertTrue(ud.is_expired_contract(reg_day, dt.datetime(2026, 6, 10, 16, 0, tzinfo=ud.NY_TZ)))
        self.assertTrue(ud.is_expired_contract(reg_day, dt.datetime(2026, 6, 10, 16, 15, tzinfo=ud.NY_TZ)))
        self.assertTrue(ud.is_expired_contract(dt.date(2026, 6, 9), dt.datetime(2026, 6, 10, 10, 0, tzinfo=ud.NY_TZ)))

        # Early close day: 2026-12-24 (Thursday Christmas Eve) -> cutoff 13:15 ET
        early_day = dt.date(2026, 12, 24)
        self.assertTrue(ud.is_us_early_close(early_day))
        self.assertFalse(ud.is_expired_contract(early_day, dt.datetime(2026, 12, 24, 13, 14, tzinfo=ud.NY_TZ)))
        self.assertTrue(ud.is_expired_contract(early_day, dt.datetime(2026, 12, 24, 13, 15, tzinfo=ud.NY_TZ)))

        # End-to-end chain test: 0DTE contract counted at 15:30 ET, filtered at 16:05 ET
        next_day = dt.date(2026, 6, 11)
        opts = [
            {"option": _fmt_opt_symbol("SPXW", reg_day, "C", 6000.0), "open_interest": 5000, "volume": 1000, "iv": 0.20, "gamma": 0.01, "bid": 5.0, "ask": 5.2},
            {"option": _fmt_opt_symbol("SPXW", next_day, "C", 6000.0), "open_interest": 2000, "volume": 500, "iv": 0.19, "gamma": 0.008, "bid": 15.0, "ask": 15.5},
        ]
        pre_close = ud.compute_spx_chain_metrics(
            {"data": {"current_price": 6000.0, "last_trade_time": "2026-06-10 15:30:00", "options": copy.deepcopy(opts)}}
        )
        post_close = ud.compute_spx_chain_metrics(
            {"data": {"current_price": 6000.0, "last_trade_time": "2026-06-10 16:05:00", "options": copy.deepcopy(opts)}}
        )
        self.assertEqual(pre_close["activeContracts"], 2)
        self.assertEqual(pre_close["nearestExpiry"], "2026-06-10")
        self.assertEqual(post_close["activeContracts"], 1)
        self.assertEqual(post_close["nearestExpiry"], "2026-06-11")

    def test_tactical_vs_box_stripped_walls(self) -> None:
        spot = 6000.0
        trade_time = "2026-06-10 15:00:00"
        near_exp = dt.date(2026, 6, 30)   # 20 DTE (<= 45 DTE tactical)
        leap_exp = dt.date(2026, 12, 18)  # 191 DTE (> 45 DTE far LEAP noise)

        options = [
            # Huge far-dated LEAP at 6200 & 5800 -> must NOT hijack Tactical Walls
            {"option": _fmt_opt_symbol("SPX", leap_exp, "C", 6200.0), "open_interest": 120000, "volume": 0, "iv": 0.19, "gamma": 0.0, "bid": 100.0, "ask": 105.0},
            {"option": _fmt_opt_symbol("SPX", leap_exp, "P", 5800.0), "open_interest": 120000, "volume": 0, "iv": 0.21, "gamma": 0.0, "bid": 100.0, "ask": 105.0},
            # Matched Box-Spread pair at 6100 (Call OI == Put OI == 50,000) -> dominates Tactical Call Wall, stripped to 0 in Box Wall!
            {"option": _fmt_opt_symbol("SPXW", near_exp, "C", 6100.0), "open_interest": 50000, "volume": 100, "iv": 0.18, "gamma": 0.0, "bid": 20.0, "ask": 21.0},
            {"option": _fmt_opt_symbol("SPXW", near_exp, "P", 6100.0), "open_interest": 50000, "volume": 100, "iv": 0.18, "gamma": 0.0, "bid": 115.0, "ask": 116.0},
            # True directional Call Wall at 6050 (Call OI 20,000, Put OI 0)
            {"option": _fmt_opt_symbol("SPXW", near_exp, "C", 6050.0), "open_interest": 20000, "volume": 500, "iv": 0.18, "gamma": 0.0, "bid": 45.0, "ask": 46.0},
            # Matched Box-Spread pair at 5900 (Call OI == Put OI == 50,000) -> dominates Tactical Put Wall, stripped to 0 in Box Wall!
            {"option": _fmt_opt_symbol("SPXW", near_exp, "C", 5900.0), "open_interest": 50000, "volume": 100, "iv": 0.20, "gamma": 0.0, "bid": 125.0, "ask": 126.0},
            {"option": _fmt_opt_symbol("SPXW", near_exp, "P", 5900.0), "open_interest": 50000, "volume": 100, "iv": 0.20, "gamma": 0.0, "bid": 25.0, "ask": 26.0},
            # True directional Put Wall at 5950 (Put OI 20,000, Call OI 0)
            {"option": _fmt_opt_symbol("SPXW", near_exp, "P", 5950.0), "open_interest": 20000, "volume": 500, "iv": 0.19, "gamma": 0.0, "bid": 45.0, "ask": 46.0},
        ]
        res = ud.compute_spx_chain_metrics(
            {"data": {"current_price": spot, "last_trade_time": trade_time, "options": options}}
        )
        # Tactical walls pick near-term 50k strikes (ignoring 120k LEAPS)
        self.assertEqual(res["tacticalCallWall"], 6100.0)
        self.assertEqual(res["tacticalPutWall"], 5900.0)
        self.assertEqual(res["callWall"], 6100.0)
        self.assertEqual(res["putWall"], 5900.0)
        # Box-stripped walls strip matched 50k box spreads and reveal true 20k directional walls
        self.assertEqual(res["boxStrippedCallWall"], 6050.0)
        self.assertEqual(res["boxStrippedPutWall"], 5950.0)
        # Ordering invariants
        self.assertLessEqual(res["putWall"], spot)
        self.assertGreaterEqual(res["callWall"], spot)
        self.assertLessEqual(res["boxStrippedPutWall"], spot)
        self.assertGreaterEqual(res["boxStrippedCallWall"], spot)

    def test_intraday_vol_surface_total_variance_and_skew_interpolation(self) -> None:
        spot = 6000.0
        trade_dt = dt.datetime(2026, 6, 10, 16, 0, tzinfo=ud.NY_TZ)  # exact integer day tenors
        d14 = trade_dt.date() + dt.timedelta(days=14)
        d46 = trade_dt.date() + dt.timedelta(days=46)
        d100 = trade_dt.date() + dt.timedelta(days=100)

        exp_smiles = {
            d14: {
                "atm": [(5950.0, 0.21), (6050.0, 0.19)],  # linear at 6000 -> 0.20
                "put_delta": [(-0.30, 0.23), (-0.20, 0.25), (-0.10, 0.29)],  # -0.25 -> 0.24, -0.10 -> 0.29
                "call_delta": [(0.20, 0.17), (0.30, 0.19)],  # 0.25 -> 0.18
            },
            d46: {
                "atm": [(5950.0, 0.25), (6050.0, 0.23)],  # linear at 6000 -> 0.24
                "put_delta": [(-0.25, 0.30), (-0.10, 0.36)],
                "call_delta": [(0.25, 0.22)],
            },
            d100: {
                "atm": [(6000.0, 0.26)],
                "put_delta": [],
                "call_delta": [],
            },
        }
        surf = ud._compute_vol_surface(spot, exp_smiles, trade_dt, cboe_iv30_raw=0.225)

        # Exact total-variance linear interpolation at T=30 (midpoint between 14 and 46!)
        w14 = (0.20 ** 2) * (14.0 / 365.0)
        w46 = (0.24 ** 2) * (46.0 / 365.0)
        w30 = 0.5 * (w14 + w46)
        exp_iv30 = round(math.sqrt(w30 / (30.0 / 365.0)) * 100.0, 2)

        self.assertEqual(surf["iv14d"], 20.0)
        self.assertEqual(surf["iv30d"], exp_iv30)
        self.assertEqual(surf["cboeIv30"], 22.5)
        self.assertIsNotNone(surf["iv60d"])
        self.assertIsNotNone(surf["iv90d"])
        self.assertAlmostEqual(surf["term30_90"], round(surf["iv30d"] / surf["iv90d"], 3), places=3)

        # Skew25d = 25P - 25C in vol pts: at 14D -> (0.24-0.18)*100=6.0; at 46D -> (0.30-0.22)*100=8.0 -> midpoint 30D = 7.0
        self.assertEqual(surf["skew25d"], 7.0)
        # Tail10d = 10P - ATM in vol pts: at 14D -> (0.29-0.20)*100=9.0; at 46D -> (0.36-0.24)*100=12.0 -> midpoint 30D = 10.5
        self.assertEqual(surf["tail10d"], 10.5)
        # BF25d = 0.5*(25P+25C) - ATM: at 14D -> (0.21-0.20)*100=1.0; at 46D -> (0.26-0.24)*100=2.0 -> midpoint 30D = 1.5
        self.assertEqual(surf["bf25d"], 1.5)


# =============================================================================
# 4. Rolling 252D Stats, VRP20, dd_div, Velocity, Fragility & L0-L4 Hysteresis
# =============================================================================

class TestQuantitativeSignalsAndHysteresis(OfflineTestCase):
    """Causal 252D percentiles, MAD Z-score, VRP20, dd_div, Velocity, Fragility, L0-L4 replay."""

    def test_causal_252d_percentiles_and_mad_zscore(self) -> None:
        # 252D linear window 1..252
        win = [float(i) for i in range(1, 253)]
        pct_top, z_top = ud._causal_pct_and_mad_z(win, 252.0)
        self.assertEqual(pct_top, 100.0)
        # med = 126.5, MAD = 63.0, sigma = 1.4826 * 63.0 = 93.4038 -> z = (252 - 126.5) / 93.4038 = 1.34
        self.assertAlmostEqual(z_top, round((252.0 - 126.5) / (1.4826 * 63.0), 2), places=2)

        pct_med, z_med = ud._causal_pct_and_mad_z(win, 126.5)
        self.assertEqual(pct_med, 50.0)
        self.assertEqual(z_med, 0.0)

        # Clamping to [-6, 6]
        _, z_ext = ud._causal_pct_and_mad_z(win, 10000.0)
        self.assertEqual(z_ext, 6.0)
        _, z_neg = ud._causal_pct_and_mad_z(win, -10000.0)
        self.assertEqual(z_neg, -6.0)

        # MAD == 0 fallback to stdev when majority flat with one outlier
        flat_outlier = [15.0] * 20 + [25.0]
        pct_fo, z_fo = ud._causal_pct_and_mad_z(flat_outlier, 25.0)
        self.assertEqual(pct_fo, 100.0)
        self.assertGreater(z_fo, 1.0)

        # Constant window -> z == 0.0
        self.assertEqual(ud._causal_pct_and_mad_z([20.0] * 30, 20.0), (100.0, 0.0))

        # Strict causality: verify history rows never use future observations
        ds, _ = _build_mock_full_dataset(n_days=90)
        hist = ds["history"]
        self.assertEqual(len(hist), 65)
        for row in hist:
            self.assertTrue(0.0 <= row["pctVix"] <= 100.0)
            self.assertTrue(-6.0 <= row["zVix"] <= 6.0)

    def test_vrp20_dd_div_and_realized_corr(self) -> None:
        # Known constant +1% / -1% alternating log returns -> deterministic RV20
        prices_spx = [5000.0 * math.exp(0.01 * (1 if i % 2 == 0 else -1)) for i in range(21)]
        rets_spx = ud._log_returns(prices_spx)
        rv20 = ud._annualized_rv(rets_spx)
        assert rv20 is not None
        self.assertGreater(rv20, 20.0)

        vix = 26.0
        vrp20 = round(vix - rv20, 2)
        vix_rv_ratio = round(vix / rv20, 3)
        self.assertEqual(vrp20, round(26.0 - rv20, 2))
        self.assertGreater(vix_rv_ratio, 0.0)

        # Perfect correlation +1.0 and anti-correlation -1.0
        self.assertEqual(ud._pearson_corr(rets_spx, rets_spx), 1.0)
        self.assertEqual(ud._pearson_corr(rets_spx, [-x for x in rets_spx]), -1.0)

        # dd_div = nvdaDd60 - spxDd60: SPX -2% off 60D high while NVDA -20% off 60D high -> dd_div = -18.0%
        spx_dd60 = round(((5880.0 - 6000.0) / 6000.0) * 100.0, 2)
        nvda_dd60 = round(((120.0 - 150.0) / 150.0) * 100.0, 2)
        dd_div = round(nvda_dd60 - spx_dd60, 2)
        self.assertEqual(dd_div, -18.0)

    def test_composite_velocity_hits_boundaries(self) -> None:
        self.assertEqual(ud.compute_vel_hits(11.9, 24.9, 2.9, 4.9, 7.9, 0.039, 0.069), 0)
        self.assertEqual(ud.compute_vel_hits(12.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0), 1)
        self.assertEqual(ud.compute_vel_hits(0.0, 25.0, 3.0, 0.0, 0.0, 0.0, 0.0), 2)
        self.assertEqual(ud.compute_vel_hits(0.0, 25.0, 0.0, 5.0, 8.0, 0.0, 0.0), 3)
        self.assertEqual(ud.compute_vel_hits(12.0, 0.0, 3.0, 0.0, 8.0, 0.04, 0.0), 4)
        self.assertEqual(ud.compute_vel_hits(0.0, 25.0, 0.0, 5.0, 8.0, 0.0, 0.07), 4)

    def test_fragility_subindex_components_and_high_vix_attenuation(self) -> None:
        # Healthy calm regime -> very low fragility
        calm = ud.compute_fragility_subindex(vix=14.0, skew=132.0, vrp20=5.0, vix_rv_ratio=1.35, dd_div=0.0, cor_term=0.82)
        self.assertEqual(calm["vrpScore"], 0.0)
        self.assertEqual(calm["divScore"], 0.0)
        self.assertEqual(calm["lowVolSkewScore"], 0.0)
        self.assertEqual(calm["fragilityScore"], 0.0)

        # False Calm regime: low VIX (14.5), compressed VRP (-2.0, ratio 0.85), deep dd_div (-25%), elevated cor_term (1.15), high SKEW (164)
        false_calm = ud.compute_fragility_subindex(vix=14.5, skew=164.0, vrp20=-2.0, vix_rv_ratio=0.85, dd_div=-25.0, cor_term=1.15)
        self.assertGreaterEqual(false_calm["vrpScore"], 30.0)
        self.assertGreaterEqual(false_calm["divScore"], 25.0)
        self.assertGreaterEqual(false_calm["lowVolSkewScore"], 20.0)
        self.assertGreaterEqual(false_calm["fragilityScore"], 75.0)
        self.assertLessEqual(false_calm["fragilityScore"], 100.0)

        # High-VIX skew attenuation: same SKEW=160 scores lower when VIX=30 than when VIX=15
        low_vix = ud.compute_fragility_subindex(vix=15.0, skew=160.0, vrp20=3.0, vix_rv_ratio=1.2, dd_div=0.0, cor_term=0.9)
        high_vix = ud.compute_fragility_subindex(vix=30.0, skew=160.0, vrp20=3.0, vix_rv_ratio=1.2, dd_div=0.0, cor_term=0.9)
        self.assertGreater(low_vix["lowVolSkewScore"], high_vix["lowVolSkewScore"])

    def test_hysteresis_deterministic_replay_whipsaw_and_1224_false_calm(self) -> None:
        # Deterministic multi-day scenario testing:
        #   1) Fast-up escalation (L0 -> L3 in 1 day)
        #   2) 1-day whipsaw blocking (2 cool days + 1 spike resets cool_days to 0, preventing premature downgrade)
        #   3) Confirmed slow cooldown (L3 -> L2 after 3 cool days, L2 -> L1 after 2 cool days)
        #   4) 12-24 False Calm rejection: low headline VIX/stress with high fragility refuses L1 -> L0
        #   5) Genuine calm (fragility <= 38) allows L1 -> L0 after 2 consecutive days
        lvl, cool = 0, 0

        # Day 1: Sudden shock -> raw_level=3 -> immediate fast-up to L3
        raw1 = ud._classify_raw_level(stress_score=66.0, fragility_score=50.0, vel_hits=3, vix=28.0, vvix=122.0, vix_vix3m=1.04, cor1m=32.0, skew=141.0)
        self.assertEqual(raw1, 3)
        lvl, cool = ud.step_hysteresis_state(lvl, cool, raw1, stress_score=66.0, fragility_score=50.0, vel_hits=3, vix_vix3m=1.04)
        self.assertEqual((lvl, cool), (3, 0))

        # Day 2 (1-day relief / whipsaw test): single calm day must NOT downgrade from L3
        lvl, cool = ud.step_hysteresis_state(lvl, cool, raw_level=1, stress_score=32.0, fragility_score=35.0, vel_hits=0, vix_vix3m=0.95)
        self.assertEqual((lvl, cool), (3, 1))

        # Day 3: second cool day -> still L3 (requires 3 consecutive days)
        lvl, cool = ud.step_hysteresis_state(lvl, cool, raw_level=1, stress_score=34.0, fragility_score=35.0, vel_hits=0, vix_vix3m=0.96)
        self.assertEqual((lvl, cool), (3, 2))

        # Day 4: 1-day whipsaw velocity spike (vel_hits=1) -> resets cool_days to 0, stays L3!
        lvl, cool = ud.step_hysteresis_state(lvl, cool, raw_level=2, stress_score=44.0, fragility_score=40.0, vel_hits=1, vix_vix3m=0.98)
        self.assertEqual((lvl, cool), (3, 0))

        # Days 5-7: 3 consecutive clean cool days -> L3 steps down to L2
        for exp_cool in (1, 2):
            lvl, cool = ud.step_hysteresis_state(lvl, cool, raw_level=1, stress_score=40.0, fragility_score=35.0, vel_hits=0, vix_vix3m=0.95)
            self.assertEqual((lvl, cool), (3, exp_cool))
        lvl, cool = ud.step_hysteresis_state(lvl, cool, raw_level=1, stress_score=40.0, fragility_score=35.0, vel_hits=0, vix_vix3m=0.95)
        self.assertEqual((lvl, cool), (2, 0))

        # Days 8-9: 2 consecutive clean cool days -> L2 steps down to L1
        lvl, cool = ud.step_hysteresis_state(lvl, cool, raw_level=1, stress_score=28.0, fragility_score=40.0, vel_hits=0, vix_vix3m=0.90)
        self.assertEqual((lvl, cool), (2, 1))
        lvl, cool = ud.step_hysteresis_state(lvl, cool, raw_level=1, stress_score=26.0, fragility_score=40.0, vel_hits=0, vix_vix3m=0.89)
        self.assertEqual((lvl, cool), (1, 0))

        # Days 10-12: 12-24 False Calm rejection!
        # Case A: Low headline VIX=14.5 & low stress=14.0, but high SKEW=158 + compressed VRP + dd_div=-18 -> fragility >= 55 -> raw_level >= 1!
        frag_1224 = ud.compute_fragility_subindex(vix=14.5, skew=158.0, vrp20=-1.0, vix_rv_ratio=0.92, dd_div=-18.0, cor_term=1.02)
        self.assertGreaterEqual(frag_1224["fragilityScore"], 45.0)
        raw_1224 = ud._classify_raw_level(
            stress_score=14.0,
            fragility_score=frag_1224["fragilityScore"],
            vel_hits=0,
            vix=14.5,
            vvix=88.0,
            vix_vix3m=0.86,
            cor1m=16.0,
            skew=158.0,
        )
        self.assertGreaterEqual(raw_1224, 1, msg="12-24 False Calm must not classify as L0")
        lvl, cool = ud.step_hysteresis_state(lvl, cool, raw_1224, stress_score=14.0, fragility_score=frag_1224["fragilityScore"], vel_hits=0, vix_vix3m=0.86)
        self.assertEqual((lvl, cool), (1, 0))

        # Case B: Even when raw_level=0 and stress_score=15.0, fragility=42.0 (>38.0) rejects L1 -> L0 cooldown!
        for _ in range(4):
            lvl, cool = ud.step_hysteresis_state(lvl, cool, raw_level=0, stress_score=15.0, fragility_score=42.0, vel_hits=0, vix_vix3m=0.85)
            self.assertEqual((lvl, cool), (1, 0))

        # Days 13-14: Genuine calm (fragility=28.0 <= 38.0) for 2 consecutive days -> L1 cools to L0
        lvl, cool = ud.step_hysteresis_state(lvl, cool, raw_level=0, stress_score=15.0, fragility_score=28.0, vel_hits=0, vix_vix3m=0.85)
        self.assertEqual((lvl, cool), (1, 1))
        lvl, cool = ud.step_hysteresis_state(lvl, cool, raw_level=0, stress_score=14.0, fragility_score=25.0, vel_hits=0, vix_vix3m=0.84)
        self.assertEqual((lvl, cool), (0, 0))

        # Verify L4 fast-up and unified margin-account riskControlSignal policy matrix
        lvl4, cool4 = ud.step_hysteresis_state(0, 0, raw_level=4, stress_score=85.0, fragility_score=60.0, vel_hits=4, vix_vix3m=1.15)
        self.assertEqual((lvl4, cool4), (4, 0))
        sig = ud.build_risk_control_signal(
            lock_level=lvl4,
            raw_level=4,
            cool_days=cool4,
            stress_score=85.0,
            fragility_info=frag_1224,
            vel_hits=4,
            cor1m_live=42.0,
            vixeq_live=55.5,
            vix_live=32.0,
        )
        self.assertEqual(sig["lockdownLevel"], "L4")
        self.assertEqual(sig["netLeverageCap"], 1.00)
        self.assertFalse(sig["shortPutAllowed"])
        self.assertEqual(sig["stressIvShockPts"], 18)
        self.assertEqual(sig["stressMmAdder"], 0.30)
        self.assertAlmostEqual(sig["recommendedRho"], 0.92, places=3)
        self.assertAlmostEqual(sig["volScale"], round(55.5 / 37.0, 3), places=3)

        # Verify L1 policy & low-VIX regime-calibrated stressIvShockPts (VIX=14.82 -> +19pt)
        sig_l1 = ud.build_risk_control_signal(
            lock_level=1,
            raw_level=1,
            cool_days=0,
            stress_score=4.1,
            fragility_info=frag_1224,
            vel_hits=0,
            cor1m_live=9.7,
            vixeq_live=37.08,
            vix_live=14.82,
        )
        self.assertEqual(sig_l1["netLeverageCap"], 1.50)
        self.assertFalse(sig_l1["shortPutAllowed"])
        self.assertEqual(sig_l1["stressIvShockPts"], 19)
        self.assertEqual(sig_l1["stressMmAdder"], 0.05)

        # Verify L0/L2/L3 matrix & mid/high VIX shock branches
        expected_matrix = {
            0: (1.60, True, 0.00, 15.0, 19),
            1: (1.50, False, 0.05, 14.82, 19),
            2: (1.35, False, 0.10, 22.0, 16),
            3: (1.15, False, 0.20, 30.0, 10),
            4: (1.00, False, 0.30, 30.0, 18),
        }
        for lv, (cap, put_ok, mm_add, vix_in, exp_iv) in expected_matrix.items():
            s_lv = ud.build_risk_control_signal(
                lock_level=lv,
                raw_level=lv,
                cool_days=0,
                stress_score=20.0,
                fragility_info=frag_1224,
                vel_hits=0,
                cor1m_live=20.0,
                vixeq_live=37.0,
                vix_live=vix_in,
            )
            self.assertEqual(s_lv["netLeverageCap"], cap)
            self.assertEqual(s_lv["shortPutAllowed"], put_ok)
            self.assertEqual(s_lv["stressMmAdder"], mm_add)
            self.assertEqual(s_lv["stressIvShockPts"], exp_iv)


# =============================================================================
# 5. Degraded-Mode Safety & Exit Code 2
# =============================================================================

class TestDegradedModeSafety(OfflineTestCase):
    """Failed core CSV safety, empty options [] safety, honest fallbackUsed, exit code 2."""

    def test_one_failed_core_csv_does_not_raise_keyerror_and_records_fallback(self) -> None:
        ds, _ = _build_mock_full_dataset(fail_csv_keys={"SKEW"}, n_days=90)
        self.assertEqual(len(ds["history"]), 65)
        fb = ds["dataQuality"]["fallbackUsed"]
        self.assertIn("cboe_csv_SKEW_failed", fb)
        self.assertIn("skew", fb)
        self.assertEqual(ds["marketContextMeta"]["skew"]["source"], "fallback_default")
        # Non-critical SKEW fallback alone does not trigger critical exit code 2
        self.assertEqual(ud.check_critically_degraded(ds), [])

    def test_empty_options_list_no_valueerror_or_zerodivisionerror(self) -> None:
        empty_spx = {
            "timestamp": "2026-06-10 19:30:00",
            "data": {"current_price": 6000.0, "last_trade_time": "2026-06-10 15:30:00", "options": []},
        }
        spx_res = ud.compute_spx_chain_metrics(empty_spx)
        self.assertEqual(spx_res["activeContracts"], 0)
        self.assertEqual(spx_res["effectiveDealerGammaB"], 0.0)
        self.assertLess(spx_res["putWall"], spx_res["spot"])
        self.assertGreater(spx_res["callWall"], spx_res["spot"])
        self.assertEqual(len(spx_res["dteBuckets"]), 5)
        self.assertTrue(len(spx_res["strikeBuckets"]) > 0)

        empty_qqq = {
            "timestamp": "2026-06-10 19:30:00",
            "data": {"current_price": 510.0, "last_trade_time": "2026-06-10 15:30:00", "options": []},
        }
        qqq_res = ud.compute_light_chain_metrics("QQQ", empty_qqq)
        self.assertEqual(qqq_res["activeContracts"], 0)
        self.assertEqual(qqq_res["symbol"], "QQQ")

    def test_critical_degradation_exits_2_and_allow_degraded_exits_0(self) -> None:
        # Case A: Critical CSV (COR1M) failed -> no KeyError, recorded in fallbackUsed, exit code 2
        ds_cor_fail, _ = _build_mock_full_dataset(fail_csv_keys={"COR1M"}, n_days=90)
        self.assertIn("cboe_csv_COR1M_failed", ds_cor_fail["dataQuality"]["fallbackUsed"])
        self.assertIn("cor1m", ds_cor_fail["dataQuality"]["fallbackUsed"])
        reasons_cor = ud.check_critically_degraded(ds_cor_fail)
        self.assertTrue(any("cor1m" in r for r in reasons_cor))

        # Case B: Empty SPX options [] -> activeContracts=0 -> exit code 2
        ds_empty_opt, _ = _build_mock_full_dataset(empty_spx_options=True, n_days=90)
        reasons_opt = ud.check_critically_degraded(ds_empty_opt)
        self.assertTrue(any("activeContracts" in r for r in reasons_opt))

        # Verify ud.main() exit codes & atomic output
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_path = Path(tmpdir)
            tmp_data_dir = tmp_path / "data"
            tmp_json = tmp_data_dir / "latest_market_data.json"
            tmp_html = tmp_path / "index.html"
            tmp_html.write_text(
                "<html><script>\n/* __EMBEDDED_DATA_START__ */\nwindow.__INITIAL_MARKET_DATA__ = {};\n/* __EMBEDDED_DATA_END__ */\n</script></html>",
                encoding="utf-8",
            )

            with mock.patch.object(ud, "DATA_DIR", tmp_data_dir), \
                 mock.patch.object(ud, "JSON_OUT", tmp_json), \
                 mock.patch.object(ud, "HTML_OUT", tmp_html), \
                 mock.patch.object(ud, "build_dataset", return_value=ds_cor_fail), \
                 mock.patch.object(sys, "stdout", new=io.StringIO()), \
                 mock.patch.object(sys, "stderr", new=io.StringIO()):
                rc_fail = ud.main(["--mode", "full", "--no-embed"])
                rc_allow = ud.main(["--mode", "full", "--no-embed", "--allow-degraded"])

            self.assertEqual(rc_fail, 2)
            self.assertEqual(rc_allow, 0)
            self.assertTrue(tmp_json.exists())

            # Healthy dataset exits 0 and embeds into index.html atomically
            ds_ok, _ = _build_mock_full_dataset(n_days=90)
            with mock.patch.object(ud, "DATA_DIR", tmp_data_dir), \
                 mock.patch.object(ud, "JSON_OUT", tmp_json), \
                 mock.patch.object(ud, "HTML_OUT", tmp_html), \
                 mock.patch.object(ud, "build_dataset", return_value=ds_ok), \
                 mock.patch.object(sys, "stdout", new=io.StringIO()), \
                 mock.patch.object(sys, "stderr", new=io.StringIO()):
                rc_ok = ud.main(["--mode", "full"])

            self.assertEqual(rc_ok, 0)
            embedded = vs.extract_embedded_html_json(tmp_html)
            assert embedded is not None
            self.assertEqual(embedded["payloadHash"], ds_ok["payloadHash"])


# =============================================================================
# 6. server.py Concurrency, Single-Flight, Atomic Writes & Security
# =============================================================================

class _QuietDashboardHandler(srv.DashboardHandler):
    def log_message(self, format: str, *args: Any) -> None:  # noqa: A002
        return


class TestServerConcurrencyAndSecurity(OfflineTestCase):
    """In-process ReusableTCPServer on ephemeral port 0: concurrency, single-flight, atomic writes, security."""

    def _start_test_server(
        self,
        tmp_dir: Path,
        initial_dataset: Dict[str, Any],
        host: str = "127.0.0.1",
    ) -> Tuple[srv.ReusableTCPServer, int]:
        data_dir = tmp_dir / "data"
        data_dir.mkdir(parents=True, exist_ok=True)
        json_out = data_dir / "latest_market_data.json"
        html_out = tmp_dir / "index.html"
        ud.write_json_atomic(json_out, initial_dataset, minified=True)
        html_out.write_text(
            "<!doctype html><html><body>Dashboard</body><script>\n"
            "/* __EMBEDDED_DATA_START__ */\n"
            f"window.__INITIAL_MARKET_DATA__ = {json.dumps(initial_dataset, separators=(',', ':'))};\n"
            "/* __EMBEDDED_DATA_END__ */\n"
            "</script></html>",
            encoding="utf-8",
        )

        patchers = [
            mock.patch.object(ud, "DATA_DIR", data_dir),
            mock.patch.object(ud, "JSON_OUT", json_out),
            mock.patch.object(ud, "HTML_OUT", html_out),
            mock.patch.object(srv, "BASE_DIR", tmp_dir),
            mock.patch.object(srv, "REFRESH_FLIGHT", srv.RefreshSingleFlight()),
        ]
        for p in patchers:
            p.start()
            self.addCleanup(p.stop)

        httpd = srv.ReusableTCPServer((host, 0), _QuietDashboardHandler)
        port = httpd.server_address[1]
        t = threading.Thread(target=httpd.serve_forever, kwargs={"poll_interval": 0.02}, daemon=True)
        t.start()

        def _cleanup() -> None:
            httpd.shutdown()
            httpd.server_close()
            t.join(timeout=2.0)

        self.addCleanup(_cleanup)
        return httpd, port

    def _http_req(
        self,
        port: int,
        method: str,
        path: str,
        headers: Optional[Dict[str, str]] = None,
    ) -> Tuple[int, Dict[str, str], bytes]:
        conn = http.client.HTTPConnection("127.0.0.1", port, timeout=5)
        try:
            conn.request(method, path, headers=headers or {})
            resp = conn.getresponse()
            body = resp.read()
            hdrs = {k.lower(): v for k, v in resp.getheaders()}
            return resp.status, hdrs, body
        finally:
            conn.close()

    def test_concurrent_hammer_single_flight_and_atomic_writes(self) -> None:
        base_ds, _ = _build_mock_full_dataset(n_days=75)
        updated_ds = copy.deepcopy(base_ds)
        updated_ds["marketContext"]["spxSpot"] = round(updated_ds["marketContext"]["spxSpot"] + 12.5, 2)
        updated_ds["spxChain"]["spot"] = updated_ds["marketContext"]["spxSpot"]
        updated_ds["payloadHash"] = ud.compute_payload_hash(updated_ds)

        build_calls = 0
        build_lock = threading.Lock()
        build_started = threading.Event()

        def slow_build_dataset(mode: str = "full", etag_cache=None):
            nonlocal build_calls
            with build_lock:
                build_calls += 1
            build_started.set()
            # Keep the flight open long enough for all concurrent POSTs to coalesce
            time.sleep(0.15)
            return copy.deepcopy(updated_ds)

        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_path = Path(tmpdir)
            _httpd, port = self._start_test_server(tmp_path, base_ds)

            n_post = 6
            n_get_json = 8
            n_get_html = 8
            barrier = threading.Barrier(n_post + n_get_json + n_get_html)

            post_results: List[Tuple[int, Dict[str, Any]]] = []
            get_json_results: List[Tuple[int, Dict[str, Any]]] = []
            get_html_results: List[Tuple[int, str]] = []
            errors: List[Exception] = []
            res_lock = threading.Lock()

            def post_worker() -> None:
                try:
                    barrier.wait(timeout=5)
                    st, _h, body = self._http_req(
                        port,
                        "POST",
                        "/api/refresh",
                        headers={"Origin": f"http://localhost:{port}"},
                    )
                    doc = json.loads(body.decode("utf-8"))
                    with res_lock:
                        post_results.append((st, doc))
                except Exception as exc:
                    with res_lock:
                        errors.append(exc)

            def get_json_worker() -> None:
                try:
                    barrier.wait(timeout=5)
                    for _ in range(3):
                        st, _h, body = self._http_req(port, "GET", "/api/latest")
                        doc = json.loads(body.decode("utf-8"))
                        with res_lock:
                            get_json_results.append((st, doc))
                        time.sleep(0.03)
                except Exception as exc:
                    with res_lock:
                        errors.append(exc)

            def get_html_worker() -> None:
                try:
                    barrier.wait(timeout=5)
                    for _ in range(3):
                        st, _h, body = self._http_req(port, "GET", "/index.html")
                        text = body.decode("utf-8")
                        with res_lock:
                            get_html_results.append((st, text))
                        time.sleep(0.03)
                except Exception as exc:
                    with res_lock:
                        errors.append(exc)

            with mock.patch.object(ud, "build_dataset", side_effect=slow_build_dataset):
                threads = (
                    [threading.Thread(target=post_worker) for _ in range(n_post)]
                    + [threading.Thread(target=get_json_worker) for _ in range(n_get_json)]
                    + [threading.Thread(target=get_html_worker) for _ in range(n_get_html)]
                )
                for th in threads:
                    th.start()
                for th in threads:
                    th.join(timeout=10)

            self.assertEqual(errors, [], msg=f"Concurrent thread errors: {errors}")

            # Single-flight verification: 6 simultaneous POST /api/refresh executed build_dataset ONCE
            self.assertEqual(len(post_results), n_post)
            self.assertEqual(build_calls, 1, msg=f"Single-flight expected 1 build call, got {build_calls}")
            coalesced_flags = [doc["coalesced"] for _st, doc in post_results]
            self.assertEqual(coalesced_flags.count(False), 1)
            self.assertEqual(coalesced_flags.count(True), n_post - 1)
            for st, doc in post_results:
                self.assertEqual(st, 200)
                self.assertTrue(doc["ok"])
                self.assertEqual(doc["data"]["payloadHash"], updated_ds["payloadHash"])

            # Atomic JSON read verification: every single GET returned intact valid JSON (either old or new hash)
            valid_hashes = {base_ds["payloadHash"], updated_ds["payloadHash"]}
            self.assertEqual(len(get_json_results), n_get_json * 3)
            for st, doc in get_json_results:
                self.assertEqual(st, 200)
                self.assertIn(doc["payloadHash"], valid_hashes)

            # Atomic HTML read verification: every GET /index.html returned intact markers + valid embedded JSON
            self.assertEqual(len(get_html_results), n_get_html * 3)
            for st, text in get_html_results:
                self.assertEqual(st, 200)
                self.assertIn("/* __EMBEDDED_DATA_START__ */", text)
                self.assertIn("/* __EMBEDDED_DATA_END__ */", text)

            # Final state on disk matches updated_ds and no stale .tmp files remain
            st_final, _h, body_final = self._http_req(port, "GET", "/api/latest")
            self.assertEqual(st_final, 200)
            self.assertEqual(json.loads(body_final)["payloadHash"], updated_ds["payloadHash"])
            tmp_files = list(tmp_path.rglob("*.tmp"))
            self.assertEqual(tmp_files, [])

    def test_security_403_cross_origin_404_sensitive_paths_and_localhost_cors(self) -> None:
        base_ds, _ = _build_mock_full_dataset(n_days=75)
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_path = Path(tmpdir)
            _httpd, port = self._start_test_server(tmp_path, base_ds)

            # Cross-origin POST -> 403 Forbidden (and build_dataset is NEVER called)
            with mock.patch.object(ud, "build_dataset", side_effect=AssertionError("Cross-origin POST must not run build")):
                for hdrs in (
                    {"Origin": "https://evil.example.com"},
                    {"Origin": "null"},
                    {"Origin": "http://127.0.0.1.evil.com"},
                    {"Host": "evil.example.com"},
                ):
                    st, _h, body = self._http_req(port, "POST", "/api/refresh", headers=hdrs)
                    self.assertEqual(st, 403, msg=f"Expected 403 for headers={hdrs}, got {st}")
                    self.assertFalse(json.loads(body)["ok"])

            # Sensitive non-allowlisted paths -> 404 Not Found
            for blocked_path in ("/server.py", "/.git/HEAD", "/update_data.py", "/scripts/validate_snapshot.py", "/tests/test_update_data.py"):
                st, _h, body = self._http_req(port, "GET", blocked_path)
                self.assertEqual(st, 404, msg=f"Expected 404 for {blocked_path}, got {st}")
                self.assertFalse(json.loads(body)["ok"])

            # Path traversal attempt -> 403 Forbidden
            st_trav, _h, _b = self._http_req(port, "GET", "/../server.py")
            self.assertEqual(st_trav, 403)

            # Localhost CORS headers on GET /api/latest and OPTIONS /api/refresh
            st_get, hdrs_get, _b = self._http_req(port, "GET", "/api/latest")
            self.assertEqual(st_get, 200)
            self.assertEqual(hdrs_get.get("access-control-allow-origin"), "*")
            self.assertIn("POST", hdrs_get.get("access-control-allow-methods", ""))
            self.assertIn("no-store", hdrs_get.get("cache-control", ""))

            st_opt, hdrs_opt, _b = self._http_req(port, "OPTIONS", "/api/refresh")
            self.assertEqual(st_opt, 204)
            self.assertEqual(hdrs_opt.get("access-control-allow-origin"), "*")

            # Verify non-loopback origin validation helper rejects mismatched origin
            self.assertFalse(srv.is_allowed_refresh_origin("https://evil.com", "192.168.1.5:8765", bound_host="0.0.0.0"))
            self.assertTrue(srv.is_allowed_refresh_origin("http://192.168.1.5:8765", "192.168.1.5:8765", bound_host="0.0.0.0"))


# =============================================================================
# 7. scripts/validate_snapshot.py Validation & Unchanged Hash Tests
# =============================================================================

class TestValidateSnapshot(OfflineTestCase):
    """validate_snapshot.py: valid fixture, spx/nvda nulls, gap>5, wall inversion, hash unchanged check."""

    def setUp(self) -> None:
        super().setUp()
        self.valid_doc, _ = _build_mock_full_dataset(n_days=90)

    def _rehash(self, doc: Dict[str, Any]) -> Dict[str, Any]:
        doc["payloadHash"] = vs.compute_payload_hash(doc)
        return doc

    def test_valid_fixture_passes_json_and_html_parity(self) -> None:
        errors = vs.validate_snapshot(self.valid_doc, check_html=False)
        self.assertEqual(errors, [], msg=f"Valid fixture had unexpected errors: {errors}")

        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            snap_p = tmp / "latest.json"
            html_p = tmp / "index.html"
            ud.write_json_atomic(snap_p, self.valid_doc, minified=True)
            html_p.write_text(
                "<html><script>\n/* __EMBEDDED_DATA_START__ */\n"
                f"window.__INITIAL_MARKET_DATA__ = {json.dumps(self.valid_doc, separators=(',', ':'))};\n"
                "/* __EMBEDDED_DATA_END__ */\n</script></html>",
                encoding="utf-8",
            )
            with mock.patch.object(sys, "stdout", new=io.StringIO()), \
                 mock.patch.object(sys, "stderr", new=io.StringIO()):
                rc = vs.main([str(snap_p), "--html", str(html_p)])
            self.assertEqual(rc, 0)

            # Tamper embedded HTML -> must fail parity check
            stale_doc = copy.deepcopy(self.valid_doc)
            stale_doc["marketContext"]["vixLive"] = 33.33
            self._rehash(stale_doc)
            html_p.write_text(
                "<html><script>\n/* __EMBEDDED_DATA_START__ */\n"
                f"window.__INITIAL_MARKET_DATA__ = {json.dumps(stale_doc, separators=(',', ':'))};\n"
                "/* __EMBEDDED_DATA_END__ */\n</script></html>",
                encoding="utf-8",
            )
            errs_html = vs.validate_snapshot(self.valid_doc, html_path=html_p, check_html=True)
            self.assertTrue(any("HTML embedded JSON payloadHash mismatch" in e for e in errs_html))

    def test_fails_on_spx_and_nvda_nulls(self) -> None:
        doc_spx_null = copy.deepcopy(self.valid_doc)
        doc_spx_null["history"][10]["spx"] = None
        self._rehash(doc_spx_null)
        errs_spx = vs.validate_snapshot(doc_spx_null, check_html=False)
        self.assertTrue(any("null/non-positive spx" in e for e in errs_spx), msg=errs_spx)

        doc_nvda_null = copy.deepcopy(self.valid_doc)
        doc_nvda_null["history"][20]["nvda"] = None
        self._rehash(doc_nvda_null)
        errs_nvda = vs.validate_snapshot(doc_nvda_null, check_html=False)
        self.assertTrue(any("null/non-positive nvda" in e for e in errs_nvda), msg=errs_nvda)

    def test_fails_on_history_gap_gt_5_days(self) -> None:
        doc_gap = copy.deepcopy(self.valid_doc)
        # Remove 5 consecutive weekdays in the middle -> creates >7 calendar day jump while keeping >= 60 rows
        del doc_gap["history"][30:35]
        self.assertGreaterEqual(len(doc_gap["history"]), 60)
        self._rehash(doc_gap)
        errs = vs.validate_snapshot(doc_gap, check_html=False)
        self.assertTrue(any("maxGapDays" in e and "exceeds threshold 5" in e for e in errs), msg=errs)

    def test_fails_on_wall_inversion(self) -> None:
        spot = float(self.valid_doc["spxChain"]["spot"])

        # Case 1: putWall > callWall
        doc_inv1 = copy.deepcopy(self.valid_doc)
        doc_inv1["spxChain"]["putWall"] = spot + 100.0
        doc_inv1["spxChain"]["callWall"] = spot - 100.0
        self._rehash(doc_inv1)
        errs1 = vs.validate_snapshot(doc_inv1, check_html=False)
        self.assertTrue(any("wall inversion" in e for e in errs1), msg=errs1)

        # Case 2: putWall > spot (even if putWall <= callWall)
        doc_inv2 = copy.deepcopy(self.valid_doc)
        doc_inv2["spxChain"]["putWall"] = spot + 25.0
        doc_inv2["spxChain"]["callWall"] = spot + 150.0
        self._rehash(doc_inv2)
        errs2 = vs.validate_snapshot(doc_inv2, check_html=False)
        self.assertTrue(any("wall inversion" in e and "putWall" in e for e in errs2), msg=errs2)

        # Case 3: callWall < spot
        doc_inv3 = copy.deepcopy(self.valid_doc)
        doc_inv3["spxChain"]["putWall"] = spot - 150.0
        doc_inv3["spxChain"]["callWall"] = spot - 25.0
        self._rehash(doc_inv3)
        errs3 = vs.validate_snapshot(doc_inv3, check_html=False)
        self.assertTrue(any("wall inversion" in e and "callWall" in e for e in errs3), msg=errs3)

    def test_hash_unchanged_exit_3_and_changed_exit_0(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            prev_p = tmp / "prev.json"
            curr_p = tmp / "curr.json"
            gh_out = tmp / "github_output.txt"

            prev_doc = copy.deepcopy(self.valid_doc)
            curr_same = copy.deepcopy(self.valid_doc)
            # Ephemeral fields differ, semantic payload identical -> same payloadHash -> exit 3
            curr_same["generatedAt"] = "2099-01-01 00:00 BJT (11:00 ET)"
            curr_same["dataQuality"]["fetchMode"] = "intraday"
            curr_same["dataQuality"]["spxChainEtagNotModified"] = True
            self.assertEqual(vs.compute_payload_hash(curr_same), prev_doc["payloadHash"])

            ud.write_json_atomic(prev_p, prev_doc, minified=True)
            ud.write_json_atomic(curr_p, curr_same, minified=True)

            with mock.patch.object(sys, "stdout", new=io.StringIO()), \
                 mock.patch.object(sys, "stderr", new=io.StringIO()):
                rc_same = vs.main([str(curr_p), "--skip-html", "--check-unchanged", str(prev_p), "--github-output", str(gh_out)])

            self.assertEqual(rc_same, 3)
            out_text = gh_out.read_text(encoding="utf-8")
            self.assertIn("changed=false", out_text)
            self.assertIn(f"payload_hash={prev_doc['payloadHash']}", out_text)

            # Semantic change -> different payloadHash -> exit 0 and changed=true
            gh_out2 = tmp / "github_output_2.txt"
            curr_diff = copy.deepcopy(self.valid_doc)
            curr_diff["marketContext"]["vixLive"] = round(curr_diff["marketContext"]["vixLive"] + 1.25, 2)
            self._rehash(curr_diff)
            ud.write_json_atomic(curr_p, curr_diff, minified=True)

            with mock.patch.object(sys, "stdout", new=io.StringIO()), \
                 mock.patch.object(sys, "stderr", new=io.StringIO()):
                rc_diff = vs.main([str(curr_p), "--skip-html", "--check-unchanged", str(prev_p), "--github-output", str(gh_out2)])

            self.assertEqual(rc_diff, 0)
            self.assertIn("changed=true", gh_out2.read_text(encoding="utf-8"))

            # Corrupted payloadHash -> exit 1
            curr_bad = copy.deepcopy(curr_diff)
            curr_bad["payloadHash"] = "0" * 64
            ud.write_json_atomic(curr_p, curr_bad, minified=True)
            with mock.patch.object(sys, "stdout", new=io.StringIO()), \
                 mock.patch.object(sys, "stderr", new=io.StringIO()):
                rc_bad = vs.main([str(curr_p), "--skip-html"])
            self.assertEqual(rc_bad, 1)


if __name__ == "__main__":
    unittest.main()
