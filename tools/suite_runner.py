#!/usr/bin/env python3
"""Official BurntSushi `toml-test` (TOML 1.0.0) conformance runner & oracle benchmark.

Evaluates any TOML 1.0.0 parser/encoder across all 679 official `files-toml-1.0.0`
cases (205 valid + 474 invalid):
  1. Accept/Reject parity (`valid/` accepted, `invalid/` rejected)
  2. BurntSushi Tagged JSON parity (`{"type": ..., "value": ...}`) with full nanosecond
     precision for Lean engines and microsecond precision for Python stdlib engines
  3. Optional Encoder round-trip check (`--check-encode`): encodes all 205 valid
     tagged JSON files to TOML, re-parses with `tomllib` (100% TOML 1.0.0 oracle),
     and verifies exact tagged JSON equality!
  4. Optional Real-World TOML corpus differential check (`--check-real-world`)

Usage:
  cd tools && uv run suite_runner.py --benchmark-oracles
  cd tools && uv run suite_runner.py --engine tomllib --check-real-world
  cd tools && uv run suite_runner.py --engine lean-batch --bin ../.lake/build/bin/toml-cli --check-encode --check-real-world
"""

from __future__ import annotations

import argparse
import json
import sys
import time
from collections import Counter
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any

from oracle import TomlEngine, TomllibEngine, make_engine
from tagged_json import tagged_json_equal

REPO_ROOT = Path(__file__).resolve().parent.parent
TOML_TEST_DIR = REPO_ROOT / "test-data" / "toml-test" / "tests"
REAL_WORLD_DIR = REPO_ROOT / "test-data" / "real-world"


@dataclass(frozen=True)
class TomlSuiteCase:
    case_id: str
    category: str
    is_valid: bool
    raw_bytes: bytes
    expected_json: Any | None


@dataclass
class CaseFailure:
    case_id: str
    kind: str  # false_reject, false_accept, json_mismatch, encode_error, encode_mismatch, crash, timeout
    category: str
    input_len: int
    raw_repr: str
    detail: str


@dataclass
class SuiteSummary:
    engine: str
    elapsed_s: float
    total_cases: int
    valid_total: int
    valid_accepted: int
    invalid_total: int
    invalid_rejected: int
    json_checked: int
    json_passed: int
    encode_checked: int
    encode_passed: int
    crashes: int
    timeouts: int
    failures_by_category: dict[str, int]
    failures: list[CaseFailure]

    @property
    def accept_reject_passed(self) -> int:
        return self.valid_accepted + self.invalid_rejected

    @property
    def all_passed(self) -> bool:
        return (
            self.accept_reject_passed == self.total_cases
            and self.json_passed == self.json_checked
            and self.encode_passed == self.encode_checked
            and self.crashes == 0
            and self.timeouts == 0
        )


def load_toml_test_cases(
    tests_dir: Path,
    *,
    category_filter: str | None = None,
    case_filters: set[str] | None = None,
) -> list[TomlSuiteCase]:
    manifest = tests_dir / "files-toml-1.0.0"
    if not manifest.is_file():
        raise FileNotFoundError(
            f"toml-test files-toml-1.0.0 not found at {manifest}. Run `uv run fetch_corpus.py`."
        )
    cases: list[TomlSuiteCase] = []
    for line in manifest.read_text(encoding="utf-8").splitlines():
        rel = line.strip()
        if not rel.endswith(".toml"):
            continue
        is_valid = rel.startswith("valid/")
        parts = Path(rel).parts
        cat = parts[1] if len(parts) >= 3 else parts[0]
        if category_filter and category_filter.lower() != cat.lower():
            continue
        if case_filters and rel not in case_filters:
            continue
        toml_path = tests_dir / rel
        if not toml_path.is_file():
            continue
        exp: Any | None = None
        if is_valid:
            jpath = toml_path.with_suffix(".json")
            if jpath.is_file():
                exp = json.loads(jpath.read_text(encoding="utf-8"))
        cases.append(
            TomlSuiteCase(
                case_id=rel,
                category=cat,
                is_valid=is_valid,
                raw_bytes=toml_path.read_bytes(),
                expected_json=exp,
            )
        )
    return cases


def evaluate_engine(
    engine: TomlEngine,
    cases: list[TomlSuiteCase],
    *,
    check_encode: bool = False,
    timeout_s: float = 10.0,
) -> SuiteSummary:
    t0 = time.perf_counter()
    items = [(c.case_id, c.raw_bytes) for c in cases]
    results = engine.decode_batch(items, timeout_s=timeout_s)

    valid_total = valid_accepted = 0
    invalid_total = invalid_rejected = 0
    json_checked = json_passed = 0
    encode_checked = encode_passed = 0
    crashes = timeouts = 0
    by_cat: Counter[str] = Counter()
    failures: list[CaseFailure] = []

    def add_fail(c: TomlSuiteCase, kind: str, detail: str) -> None:
        by_cat[c.category] += 1
        failures.append(
            CaseFailure(
                case_id=c.case_id,
                kind=kind,
                category=c.category,
                input_len=len(c.raw_bytes),
                raw_repr=repr(c.raw_bytes)[:140],
                detail=detail,
            )
        )

    for c in cases:
        r = results[c.case_id]
        if r.crashed:
            crashes += 1
            add_fail(c, "crash", r.error)
            continue
        if r.timed_out:
            timeouts += 1
            add_fail(c, "timeout", "timeout")
            continue

        if c.is_valid:
            valid_total += 1
            if r.ok:
                valid_accepted += 1
                if c.expected_json is not None:
                    json_checked += 1
                    if tagged_json_equal(
                        r.tagged_json,
                        c.expected_json,
                        max_frac_digits=engine.datetime_frac_digits,
                    ):
                        json_passed += 1
                    else:
                        exp_s = json.dumps(c.expected_json, ensure_ascii=False, sort_keys=True)
                        got_s = json.dumps(r.tagged_json, ensure_ascii=False, sort_keys=True)
                        add_fail(
                            c,
                            "json_mismatch",
                            f"expected: {exp_s[:220]}\nactual:   {got_s[:220]}",
                        )
            else:
                add_fail(c, "false_reject", r.error[:200])
                if c.expected_json is not None:
                    json_checked += 1
        else:
            invalid_total += 1
            if not r.ok:
                invalid_rejected += 1
            else:
                add_fail(c, "false_accept", "Expected invalid TOML error, but parser accepted input")

    if check_encode and engine.supports_encode:
        enc_cases = [c for c in cases if c.is_valid and c.expected_json is not None]
        enc_items = [(c.case_id, c.expected_json) for c in enc_cases]
        enc_res = engine.encode_batch(enc_items, timeout_s=timeout_s)
        verifier = TomllibEngine()
        reparse_items: list[tuple[str, bytes]] = []
        for c in enc_cases:
            encode_checked += 1
            er = enc_res[c.case_id]
            if not er.ok:
                add_fail(c, "encode_error", er.error[:200])
            else:
                reparse_items.append((c.case_id, er.toml_text.encode("utf-8")))
        reparsed = verifier.decode_batch(reparse_items, timeout_s=timeout_s)
        case_map = {c.case_id: c for c in enc_cases}
        for cid, _ in reparse_items:
            c = case_map[cid]
            rr = reparsed[cid]
            if rr.ok and tagged_json_equal(rr.tagged_json, c.expected_json, max_frac_digits=6):
                encode_passed += 1
            else:
                add_fail(
                    c,
                    "encode_mismatch",
                    f"reparse via tomllib failed or differed: ok={rr.ok} err={rr.error[:140]}",
                )

    elapsed = time.perf_counter() - t0
    failures.sort(key=lambda f: (f.input_len, f.case_id, f.kind))
    return SuiteSummary(
        engine=engine.name,
        elapsed_s=elapsed,
        total_cases=len(cases),
        valid_total=valid_total,
        valid_accepted=valid_accepted,
        invalid_total=invalid_total,
        invalid_rejected=invalid_rejected,
        json_checked=json_checked,
        json_passed=json_passed,
        encode_checked=encode_checked,
        encode_passed=encode_passed,
        crashes=crashes,
        timeouts=timeouts,
        failures_by_category=dict(by_cat.most_common()),
        failures=failures,
    )


def print_summary(s: SuiteSummary, *, show_failures: int = 15) -> None:
    def pct(a: int, b: int) -> str:
        return f"{(a / b * 100.0):6.2f}%" if b > 0 else "   N/A "

    print(f"=== BurntSushi toml-test (TOML 1.0.0) Report: engine={s.engine} ({s.elapsed_s:.3f}s) ===")
    print(
        f"  Accept/Reject:  {s.accept_reject_passed:3d}/{s.total_cases:<3d} "
        f"({pct(s.accept_reject_passed, s.total_cases)})  "
        f"[valid {s.valid_accepted}/{s.valid_total}, invalid {s.invalid_rejected}/{s.invalid_total}]"
    )
    print(
        f"  Tagged JSON:    {s.json_passed:3d}/{s.json_checked:<3d} "
        f"({pct(s.json_passed, s.json_checked)})"
    )
    if s.encode_checked > 0:
        print(
            f"  Encode Roundtr: {s.encode_passed:3d}/{s.encode_checked:<3d} "
            f"({pct(s.encode_passed, s.encode_checked)})"
        )
    if s.crashes or s.timeouts:
        print(f"  Crashes: {s.crashes}, Timeouts: {s.timeouts}")

    if s.failures_by_category:
        print("\n  Failures by TOML category:")
        for cat, cnt in list(s.failures_by_category.items())[:12]:
            print(f"    {cat:<18s} {cnt:4d}")

    if s.failures and show_failures > 0:
        print(f"\n  Shortest failing cases ({min(show_failures, len(s.failures))}/{len(s.failures)}):")
        for f in s.failures[:show_failures]:
            print(f"  - [{f.kind}] {f.case_id} ({f.input_len}B) raw={f.raw_repr}")
            for ln in f.detail.splitlines()[:5]:
                print(f"      {ln}")


def check_real_world_toml(engine: TomlEngine, oracle: TomlEngine) -> bool:
    paths: list[Path] = []
    for sub in ("alok-toml", "configs"):
        d = REAL_WORLD_DIR / sub
        if d.is_dir():
            paths.extend(sorted(d.glob("*.toml")))
    if not paths:
        print("[warn] No real-world TOML files found under test-data/real-world/")
        return True

    items = [(str(p.relative_to(REAL_WORLD_DIR)), p.read_bytes()) for p in paths]
    t0 = time.perf_counter()
    ores = oracle.decode_batch(items)
    tres = engine.decode_batch(items)
    dt = time.perf_counter() - t0

    frac = min(oracle.datetime_frac_digits, engine.datetime_frac_digits)
    matched = 0
    diffs: list[str] = []
    for cid, _ in items:
        o, t = ores[cid], tres[cid]
        if o.ok == t.ok and (not o.ok or tagged_json_equal(o.tagged_json, t.tagged_json, max_frac_digits=frac)):
            matched += 1
        else:
            diffs.append(f"  - {cid}: oracle ok={o.ok}, target ok={t.ok} ({t.error[:120]})")

    print(f"\n=== Real-World TOML Corpus Check ({len(items)} files, {dt:.3f}s) ===")
    print(f"  Matched oracle ({oracle.name}): {matched}/{len(items)}")
    for msg in diffs[:10]:
        print(msg)
    return matched == len(items)


def run_oracle_benchmark(cases: list[TomlSuiteCase]) -> int:
    engines: list[TomlEngine] = [
        make_engine("tomllib"),
        make_engine("tomli"),
        make_engine("rtoml"),
        make_engine("tomlkit"),
        make_engine("toml"),
    ]
    print(f"| Engine | Accept/Reject ({len(cases)}) | Valid (205) | Invalid (474) | Tagged JSON (205) | Time |")
    print("|---|---:|---:|---:|---:|---:|")
    for eng in engines:
        s = evaluate_engine(eng, cases)
        ar = f"{s.accept_reject_passed}/{s.total_cases} ({s.accept_reject_passed/s.total_cases*100:.2f}%)"
        js = f"{s.json_passed}/{s.json_checked} ({s.json_passed/s.json_checked*100:.2f}%)"
        print(
            f"| `{s.engine}` | {ar} | {s.valid_accepted}/{s.valid_total} | "
            f"{s.invalid_rejected}/{s.invalid_total} | {js} | {s.elapsed_s:.3f}s |"
        )
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Run BurntSushi toml-test (TOML 1.0.0) suite.")
    parser.add_argument(
        "--engine",
        default="tomllib",
        choices=["tomllib", "tomli", "rtoml", "tomlkit", "toml", "lean", "lean-batch", "broken-dummy"],
    )
    parser.add_argument("--bin", dest="binary", help="Path to Lean toml-cli binary.")
    parser.add_argument("--category", help="Filter cases by directory category (e.g. datetime, inline-table).")
    parser.add_argument("--case", action="append", help="Filter specific case ID(s).")
    parser.add_argument("--check-encode", action="store_true", help="Also verify tagged-JSON -> TOML encoder round-trip.")
    parser.add_argument("--check-real-world", action="store_true")
    parser.add_argument("--benchmark-oracles", action="store_true")
    parser.add_argument("--show-failures", type=int, default=15)
    parser.add_argument("--json-out", type=Path)
    parser.add_argument("--tests-dir", type=Path, default=TOML_TEST_DIR)
    args = parser.parse_args()

    case_filters = set(args.case) if args.case else None
    cases = load_toml_test_cases(
        args.tests_dir, category_filter=args.category, case_filters=case_filters
    )
    if not cases:
        print("No matching toml-test cases found.", file=sys.stderr)
        return 2

    if args.benchmark_oracles:
        return run_oracle_benchmark(cases)

    engine = make_engine(args.engine, binary=args.binary)
    summary = evaluate_engine(engine, cases, check_encode=args.check_encode)
    print_summary(summary, show_failures=args.show_failures)

    rw_ok = True
    if args.check_real_world:
        rw_ok = check_real_world_toml(engine, TomllibEngine())

    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(asdict(summary), indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    return 0 if (summary.all_passed and rw_ok) else 1


if __name__ == "__main__":
    raise SystemExit(main())
