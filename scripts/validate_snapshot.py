#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Standalone snapshot validator for macro-option-monitor (Python 3.12 stdlib only).

Checks:
  1. Schema completeness (top-level, marketContext, spxChain, riskControlSignal, scenarios, pcHistory, history)
  2. Domain bounds & payloadHash integrity
  3. History continuity (len >= 60, ascending, no weekends, maxGapDays <= 5, zero spx/nvda nulls)
  4. Cross-source sanity (|cnbc_spx - chain_spot| / chain_spot <= 0.03)
  5. HTML embedded JSON parity (when embedded snapshot markers exist)
  6. Idempotent payloadHash comparison via --check-unchanged PREV_JSON

Exit codes:
  0: Valid (and changed, if --check-unchanged was provided)
  1: Validation failed
  3: Valid AND unchanged vs PREV_JSON (--check-unchanged)
"""

from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import math
import re
import sys
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence

BASE_DIR = Path(__file__).resolve().parent.parent
DEFAULT_JSON = BASE_DIR / "data" / "latest_market_data.json"
DEFAULT_HTML = BASE_DIR / "index.html"

REQUIRED_TOP_KEYS = (
    "generatedAt",
    "payloadHash",
    "alignedIndexDate",
    "intradayVixDate",
    "putCallDate",
    "marketContext",
    "marketContextMeta",
    "dataQuality",
    "spxChain",
    "pcHistory",
    "history",
    "scenarios",
    "riskControlSignal",
)

REQUIRED_MC_KEYS = (
    "spxSpot",
    "nvdaSpot",
    "nvdaSma50",
    "nvdaHigh60",
    "nvdaVsSma50Pct",
    "nvdaDrawdown60Pct",
    "vixCloseAligned",
    "vixLive",
    "vix9d",
    "vix3m",
    "vvix",
    "skew",
    "dspxOfficial",
    "dspxImpliedFromFormula",
    "vixeq",
    "cor1m",
    "cor3m",
    "corTerm",
    "rv10",
    "rv20",
    "vrp20",
    "vixRvRatio",
    "ddDiv",
    "nvdaRv20",
    "rc20SpxNvda",
    "fragilityScore",
    "stressScore",
)

REQUIRED_CHAIN_KEYS = (
    "spot",
    "activeContracts",
    "effectiveDealerGammaB",
    "gammaFlipStrike",
    "tacticalFlipStrike",
    "spotVsFlipPct",
    "spotVsFlipSigma1d",
    "putWall",
    "callWall",
    "tacticalPutWall",
    "tacticalCallWall",
    "boxStrippedPutWall",
    "boxStrippedCallWall",
    "nearTermGammaSharePct",
    "nearTermVolGammaSharePct",
    "estVannaPerVolPtB",
    "estCharmPerDayB",
    "estSpeedPer1PctB",
    "volSurface",
    "dteBuckets",
    "strikeBuckets",
    "expiryBreakdown",
)

REQUIRED_RISK_KEYS = (
    "lockdownLevel",
    "netLeverageCap",
    "shortPutAllowed",
    "recommendedRho",
    "volScale",
    "stressIvShockPts",
    "stressMmAdder",
)

REQUIRED_SCENARIOS = ("live", "pre_opex_1118", "stage1", "stage2", "stage3_ext", "stage4")
VALID_LOCK_STATES = frozenset({"L0", "L1", "L2", "L3", "L4"})


def compute_payload_hash(doc: Dict[str, Any]) -> str:
    clone = {k: v for k, v in doc.items() if k not in ("generatedAt", "payloadHash")}
    dq = clone.get("dataQuality")
    if isinstance(dq, dict):
        clone["dataQuality"] = {
            k: v for k, v in dq.items() if k not in ("fetchMode", "spxChainEtagNotModified")
        }
    canonical = json.dumps(clone, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(canonical.encode("utf-8")).hexdigest()


def _is_finite_num(v: Any) -> bool:
    return isinstance(v, (int, float)) and not isinstance(v, bool) and math.isfinite(float(v))


def _check_bounds(errors: List[str], name: str, val: Any, lo: float, hi: float) -> None:
    if not _is_finite_num(val):
        errors.append(f"{name}: expected finite number, got {val!r}")
        return
    f = float(val)
    if f < lo or f > hi:
        errors.append(f"{name}: {f} out of domain bounds [{lo}, {hi}]")


def extract_embedded_html_json(html_path: Path) -> Optional[Dict[str, Any]]:
    if not html_path.exists():
        return None
    text = html_path.read_text(encoding="utf-8")
    start_tag = "/* __EMBEDDED_DATA_START__ */"
    end_tag = "/* __EMBEDDED_DATA_END__ */"
    if start_tag not in text or end_tag not in text:
        return None
    s_idx = text.index(start_tag) + len(start_tag)
    e_idx = text.index(end_tag)
    block = text[s_idx:e_idx].strip()
    m = re.search(r"window\.__INITIAL_MARKET_DATA__\s*=\s*(\{.*\})\s*;?", block, re.DOTALL)
    if not m:
        raise ValueError("Embedded marker block found in HTML, but JSON assignment could not be parsed")
    return json.loads(m.group(1))


def validate_snapshot(
    doc: Dict[str, Any],
    html_path: Optional[Path] = None,
    check_html: bool = True,
) -> List[str]:
    errors: List[str] = []

    if not isinstance(doc, dict):
        return ["Root JSON document must be an object"]

    # 1. Schema completeness
    for k in REQUIRED_TOP_KEYS:
        if k not in doc:
            errors.append(f"Missing required top-level key: {k}")

    mc = doc.get("marketContext")
    if isinstance(mc, dict):
        for k in REQUIRED_MC_KEYS:
            if k not in mc:
                errors.append(f"marketContext missing key: {k}")
    else:
        errors.append("marketContext must be an object")
        mc = {}

    chain = doc.get("spxChain")
    if isinstance(chain, dict):
        for k in REQUIRED_CHAIN_KEYS:
            if k not in chain:
                errors.append(f"spxChain missing key: {k}")
    else:
        errors.append("spxChain must be an object")
        chain = {}

    rcs = doc.get("riskControlSignal")
    if isinstance(rcs, dict):
        for k in REQUIRED_RISK_KEYS:
            if k not in rcs:
                errors.append(f"riskControlSignal missing key: {k}")
    else:
        errors.append("riskControlSignal must be an object")
        rcs = {}

    scenarios = doc.get("scenarios")
    if isinstance(scenarios, dict):
        for sk in REQUIRED_SCENARIOS:
            if sk not in scenarios:
                errors.append(f"scenarios missing key: {sk}")
    else:
        errors.append("scenarios must be an object")

    # 2. payloadHash integrity
    declared_hash = doc.get("payloadHash")
    if not isinstance(declared_hash, str) or len(declared_hash) != 64:
        errors.append(f"payloadHash invalid format: {declared_hash!r}")
    else:
        expected_hash = compute_payload_hash(doc)
        if declared_hash != expected_hash:
            errors.append(f"payloadHash mismatch: declared={declared_hash[:12]} computed={expected_hash[:12]}")

    # 3. Domain bounds
    _check_bounds(errors, "marketContext.spxSpot", mc.get("spxSpot"), 1000.0, 25000.0)
    _check_bounds(errors, "marketContext.nvdaSpot", mc.get("nvdaSpot"), 5.0, 5000.0)
    _check_bounds(errors, "marketContext.vixCloseAligned", mc.get("vixCloseAligned"), 5.0, 150.0)
    _check_bounds(errors, "marketContext.vixLive", mc.get("vixLive"), 5.0, 150.0)
    _check_bounds(errors, "marketContext.vix9d", mc.get("vix9d"), 5.0, 180.0)
    _check_bounds(errors, "marketContext.vix3m", mc.get("vix3m"), 5.0, 150.0)
    _check_bounds(errors, "marketContext.vvix", mc.get("vvix"), 40.0, 300.0)
    _check_bounds(errors, "marketContext.skew", mc.get("skew"), 90.0, 250.0)
    _check_bounds(errors, "marketContext.cor1m", mc.get("cor1m"), 1.0, 100.0)
    _check_bounds(errors, "marketContext.cor3m", mc.get("cor3m"), 1.0, 100.0)
    _check_bounds(errors, "marketContext.fragilityScore", mc.get("fragilityScore"), 0.0, 100.0)
    _check_bounds(errors, "marketContext.stressScore", mc.get("stressScore"), 0.0, 100.0)

    _check_bounds(errors, "spxChain.spot", chain.get("spot"), 1000.0, 25000.0)
    _check_bounds(errors, "spxChain.activeContracts", chain.get("activeContracts"), 100.0, 200000.0)
    _check_bounds(errors, "spxChain.nearTermGammaSharePct", chain.get("nearTermGammaSharePct"), 0.0, 100.0)
    _check_bounds(errors, "spxChain.nearTermVolGammaSharePct", chain.get("nearTermVolGammaSharePct"), 0.0, 100.0)

    # Wall ordering & inversion checks (putWall <= ref_spot <= callWall)
    ref_spot = chain.get("chainSpot") if _is_finite_num(chain.get("chainSpot")) else chain.get("spot")
    for pw_key, cw_key in (
        ("putWall", "callWall"),
        ("tacticalPutWall", "tacticalCallWall"),
        ("boxStrippedPutWall", "boxStrippedCallWall"),
    ):
        pw = chain.get(pw_key)
        cw = chain.get(cw_key)
        if _is_finite_num(pw) and _is_finite_num(cw):
            if float(pw) > float(cw):
                errors.append(f"spxChain wall inversion: {pw_key}={pw} > {cw_key}={cw}")
            if _is_finite_num(ref_spot):
                rs = float(ref_spot)
                if float(pw) > rs:
                    errors.append(f"spxChain wall inversion: {pw_key}={pw} > chainSpot={rs}")
                if float(cw) < rs:
                    errors.append(f"spxChain wall inversion: {cw_key}={cw} < chainSpot={rs}")

    dte_buckets = chain.get("dteBuckets")
    if isinstance(dte_buckets, list) and len(dte_buckets) == 5:
        oi_sum = sum(float(b.get("oiSharePct", 0.0)) for b in dte_buckets if isinstance(b, dict))
        if not (98.5 <= oi_sum <= 101.5):
            errors.append(f"spxChain.dteBuckets oiSharePct sum={oi_sum:.2f} outside [98.5, 101.5]")
    else:
        errors.append("spxChain.dteBuckets must be a 5-element list")

    if rcs:
        lvl = rcs.get("lockdownLevel")
        if lvl not in VALID_LOCK_STATES:
            errors.append(f"riskControlSignal.lockdownLevel invalid: {lvl!r}")
        _check_bounds(errors, "riskControlSignal.netLeverageCap", rcs.get("netLeverageCap"), 0.5, 1.65)
        _check_bounds(errors, "riskControlSignal.recommendedRho", rcs.get("recommendedRho"), 0.35, 0.92)
        _check_bounds(errors, "riskControlSignal.volScale", rcs.get("volScale"), 0.1, 5.0)
        if not isinstance(rcs.get("shortPutAllowed"), bool):
            errors.append(f"riskControlSignal.shortPutAllowed must be bool, got {rcs.get('shortPutAllowed')!r}")

    # 4. History continuity (len >= 60, ascending, no weekends, maxGapDays <= 5, zero spx/nvda nulls)
    history = doc.get("history")
    if not isinstance(history, list):
        errors.append("history must be a list")
    else:
        if len(history) < 60:
            errors.append(f"history length {len(history)} < 60")
        prev_date: Optional[dt.date] = None
        max_gap = 0
        spx_nulls = 0
        nvda_nulls = 0
        for idx, row in enumerate(history):
            if not isinstance(row, dict):
                errors.append(f"history[{idx}] is not an object")
                continue
            d_raw = row.get("date")
            try:
                d_obj = dt.date.fromisoformat(str(d_raw))
            except ValueError:
                errors.append(f"history[{idx}].date invalid ISO date: {d_raw!r}")
                continue
            if d_obj.weekday() >= 5:
                errors.append(f"history[{idx}].date is a weekend: {d_raw}")
            if prev_date is not None:
                if d_obj <= prev_date:
                    errors.append(f"history dates not strictly ascending at index {idx}: {prev_date} -> {d_obj}")
                gap = (d_obj - prev_date).days
                if gap > max_gap:
                    max_gap = gap
            prev_date = d_obj

            spx_v = row.get("spx")
            nvda_v = row.get("nvda")
            if not _is_finite_num(spx_v) or float(spx_v) <= 0.0:
                spx_nulls += 1
            if not _is_finite_num(nvda_v) or float(nvda_v) <= 0.0:
                nvda_nulls += 1

            ls = row.get("lockState")
            if ls not in VALID_LOCK_STATES:
                errors.append(f"history[{idx}].lockState invalid: {ls!r}")

        if max_gap > 5:
            errors.append(f"history maxGapDays={max_gap} exceeds threshold 5")
        if spx_nulls > 0:
            errors.append(f"history contains {spx_nulls} null/non-positive spx rows")
        if nvda_nulls > 0:
            errors.append(f"history contains {nvda_nulls} null/non-positive nvda rows")

    # 5. Cross-source sanity: |cnbc_spx - chain_spot| / chain_spot <= 0.03
    chain_spot = chain.get("chainSpot") or chain.get("spot")
    cnbc_spx = mc.get("spxSpot")
    if _is_finite_num(chain_spot) and _is_finite_num(cnbc_spx) and float(chain_spot) > 0:
        rel_diff = abs(float(cnbc_spx) - float(chain_spot)) / float(chain_spot)
        if rel_diff > 0.03:
            errors.append(
                f"Cross-source SPX divergence {rel_diff:.2%} exceeds 3.0% "
                f"(marketContext.spxSpot={cnbc_spx}, spxChain.chainSpot={chain_spot})"
            )

    if isinstance(history, list) and history and _is_finite_num(cnbc_spx):
        last_spx = history[-1].get("spx")
        if _is_finite_num(last_spx) and float(last_spx) > 0:
            rel_hist = abs(float(cnbc_spx) - float(last_spx)) / float(last_spx)
            if rel_hist > 0.15:
                errors.append(
                    f"SPX spot vs last history close divergence {rel_hist:.2%} exceeds 15% "
                    f"(spot={cnbc_spx}, last_hist={last_spx})"
                )

    # 6. HTML embedded JSON parity (when embedded)
    if check_html and html_path is not None and html_path.exists():
        try:
            embedded = extract_embedded_html_json(html_path)
            if embedded is not None:
                emb_hash = embedded.get("payloadHash") or compute_payload_hash(embedded)
                cur_hash = doc.get("payloadHash") or compute_payload_hash(doc)
                if emb_hash != cur_hash:
                    errors.append(
                        f"HTML embedded JSON payloadHash mismatch ({html_path.name}): "
                        f"embedded={emb_hash[:12]} vs json={cur_hash[:12]}"
                    )
        except Exception as exc:
            errors.append(f"HTML embedded JSON check failed: {exc}")

    return errors


def _write_github_output(path: Optional[Path], pairs: Dict[str, str]) -> None:
    if not path:
        return
    with path.open("a", encoding="utf-8") as f:
        for k, v in pairs.items():
            f.write(f"{k}={v}\n")


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Validate macro-option-monitor market data snapshot")
    parser.add_argument(
        "snapshot",
        nargs="?",
        type=Path,
        default=DEFAULT_JSON,
        help="Path to snapshot JSON (default: data/latest_market_data.json)",
    )
    parser.add_argument(
        "--html",
        type=Path,
        default=DEFAULT_HTML,
        help="Path to index.html for embedded snapshot parity check",
    )
    parser.add_argument(
        "--skip-html",
        action="store_true",
        help="Skip HTML embedded JSON parity check",
    )
    parser.add_argument(
        "--check-unchanged",
        type=Path,
        default=None,
        metavar="PREV_JSON",
        help="Compare payloadHash against PREV_JSON; exit 3 if unchanged, 0 if changed",
    )
    parser.add_argument(
        "--github-output",
        type=Path,
        default=None,
        help="Optional GITHUB_OUTPUT file path to write changed=true|false and payload_hash=...",
    )
    args = parser.parse_args(argv)

    if not args.snapshot.exists():
        print(f"ERROR: Snapshot file not found: {args.snapshot}", file=sys.stderr)
        return 1

    try:
        doc = json.loads(args.snapshot.read_text(encoding="utf-8"))
    except Exception as exc:
        print(f"ERROR: Invalid JSON in {args.snapshot}: {exc}", file=sys.stderr)
        return 1

    errors = validate_snapshot(doc, html_path=args.html, check_html=not args.skip_html)
    if errors:
        print(f"VALIDATION FAILED ({len(errors)} errors):", file=sys.stderr)
        for err in errors:
            print(f"  - {err}", file=sys.stderr)
        return 1

    cur_hash = doc.get("payloadHash") or compute_payload_hash(doc)
    print(
        f"VALIDATION OK: {args.snapshot} "
        f"(rows={len(doc['history'])}, activeContracts={doc['spxChain']['activeContracts']}, "
        f"lock={doc['riskControlSignal']['lockdownLevel']}, hash={cur_hash[:12]})"
    )

    if args.check_unchanged is not None:
        unchanged = False
        if args.check_unchanged.exists():
            try:
                prev_doc = json.loads(args.check_unchanged.read_text(encoding="utf-8"))
                prev_hash = prev_doc.get("payloadHash") or compute_payload_hash(prev_doc)
                unchanged = (cur_hash == prev_hash)
            except Exception as exc:
                print(f"WARN: Could not read PREV_JSON ({args.check_unchanged}): {exc}", file=sys.stderr)
                unchanged = False

        _write_github_output(
            args.github_output,
            {"changed": "false" if unchanged else "true", "payload_hash": cur_hash},
        )
        if unchanged:
            print(f"UNCHANGED: payloadHash {cur_hash[:12]} matches {args.check_unchanged}")
            return 3
        print(f"CHANGED: payloadHash {cur_hash[:12]} differs from {args.check_unchanged}")
        return 0

    _write_github_output(args.github_output, {"changed": "true", "payload_hash": cur_hash})
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
