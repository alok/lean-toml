#!/usr/bin/env python3
"""Differential `+++` Markdown TOML Front Matter test harness (Hugo/Zola style).

Tests `+++` front matter extraction + TOML 1.0.0 parsing across:
  1. Curated Hugo/Zola Markdown fixtures in `test-data/real-world/frontmatter/`
  2. A 14-case synthetic edge-case suite (UTF-8 BOM, CRLF, empty `+++`,
     whitespace-only, unclosed `+++`, `+++` not on line 1, `+++extra`,
     trailing spaces/tabs on `+++`, body containing `+++`, full TOML 1.0.0
     dates/ints/floats/tables/arrays, malformed TOML inside front matter).

Usage:
  cd tools && uv run frontmatter_test.py --target tomllib --oracle rtoml
  cd tools && uv run frontmatter_test.py --target lean-batch --bin ../.lake/build/bin/toml-cli
"""

from __future__ import annotations

import argparse
import json
import time
from dataclasses import dataclass
from pathlib import Path

from oracle import FrontMatterResult, make_engine
from tagged_json import tagged_json_equal

REPO_ROOT = Path(__file__).resolve().parent.parent
FM_FIXTURES_DIR = REPO_ROOT / "test-data" / "real-world" / "frontmatter"


@dataclass(frozen=True)
class SyntheticFMCase:
    case_id: str
    raw: bytes
    expect_ok: bool
    expect_has_fm: bool
    description: str


SYNTHETIC_CASES: list[SyntheticFMCase] = [
    SyntheticFMCase("synth/empty_file", b"", True, False, "Empty 0-byte markdown file"),
    SyntheticFMCase(
        "synth/no_frontmatter",
        b"# Title\n\nPlain markdown body.\n",
        True,
        False,
        "Markdown without +++ front matter",
    ),
    SyntheticFMCase(
        "synth/plus_not_line_1",
        b"\n+++\ntitle = 'nope'\n+++\nBody\n",
        True,
        False,
        "Leading blank line before +++ is NOT front matter",
    ),
    SyntheticFMCase(
        "synth/delim_with_text",
        b"+++notdelim\ntitle = 'nope'\n+++\n",
        True,
        False,
        "Opening +++ followed by non-whitespace is NOT front matter",
    ),
    SyntheticFMCase(
        "synth/unclosed_delim",
        b"+++\ntitle = 'unclosed'\nno closing delimiter\n",
        True,
        False,
        "Unclosed +++ treated as plain markdown",
    ),
    SyntheticFMCase(
        "synth/empty_frontmatter",
        b"+++\n+++\n# Body after empty front matter\n",
        True,
        True,
        "Empty +++ front matter block",
    ),
    SyntheticFMCase(
        "synth/whitespace_only_fm",
        b"+++\n  # comment only\n\n+++\nBody\n",
        True,
        True,
        "Comment/whitespace-only TOML front matter",
    ),
    SyntheticFMCase(
        "synth/utf8_bom",
        b"\xef\xbb\xbf+++\ntitle = \"BOM \xcf\x80\"\ndraft = false\n+++\nHello BOM\n",
        True,
        True,
        "UTF-8 BOM before opening +++",
    ),
    SyntheticFMCase(
        "synth/crlf_endings",
        b"+++\r\ntitle = 'CRLF Post'\r\ncount = 42\r\n+++\r\nLine 1\r\nLine 2\r\n",
        True,
        True,
        "CRLF line endings preserved verbatim in body",
    ),
    SyntheticFMCase(
        "synth/trailing_ws_delims",
        b"+++  \t \ntitle = 'Trailing WS'\n+++  \nBody starts on line 4\n",
        True,
        True,
        "Trailing spaces/tabs on opening and closing +++ lines",
    ),
    SyntheticFMCase(
        "synth/body_contains_plus",
        b"+++\ntitle = 'Has +++ in body'\n+++\nIntro\n\n+++\n\nSection 2\n",
        True,
        True,
        "Body contains +++ line that must not truncate body",
    ),
    SyntheticFMCase(
        "synth/toml_1_0_types",
        (
            b"+++\n"
            b"title = 'TOML 1.0 Types'\n"
            b"date = 2026-11-27T17:00:00Z\n"
            b"local_date = 2026-11-27\n"
            b"hex = 0x1a2b\n"
            b"oct = 0o755\n"
            b"ratio = 0.25\n"
            b"tags = ['lean4', 'toml']\n"
            b"[extra]\n"
            b"math = true\n"
            b"+++\n"
            b"Body content.\n"
        ),
        True,
        True,
        "Full TOML 1.0.0 types (dates, hex/oct, arrays, tables) inside +++ front matter",
    ),
    SyntheticFMCase(
        "synth/yaml_dashes_ignored",
        b"---\ntitle: YAML not TOML\n---\nBody\n",
        True,
        False,
        "YAML --- delimiters ignored by TOML +++ extractor",
    ),
    SyntheticFMCase(
        "synth/malformed_toml_in_fm",
        b"+++\ntitle = 'ok'\nbad = [1, 2\n+++\nBody\n",
        False,
        True,
        "Malformed TOML inside +++ front matter must fail",
    ),
]


def compare_fm(
    oracle: FrontMatterResult, target: FrontMatterResult, *, frac_digits: int
) -> list[str]:
    diffs: list[str] = []
    if target.crashed:
        return [f"target crashed: {target.error}"]
    if target.timed_out:
        return ["target timed out"]
    if oracle.ok != target.ok:
        return [
            f"ok mismatch: oracle={oracle.ok} ({oracle.error[:100]}) vs target={target.ok} ({target.error[:100]})"
        ]
    if not oracle.ok:
        return diffs
    if oracle.has_front_matter != target.has_front_matter:
        diffs.append(
            f"hasFrontMatter: oracle={oracle.has_front_matter} vs target={target.has_front_matter}"
        )
    if oracle.body_start_line != target.body_start_line:
        diffs.append(
            f"bodyStartLine: oracle={oracle.body_start_line} vs target={target.body_start_line}"
        )
    if oracle.body != target.body:
        diffs.append(
            f"body mismatch: oracle={oracle.body[:60]!r} vs target={target.body[:60]!r}"
        )
    if not tagged_json_equal(oracle.data, target.data, max_frac_digits=frac_digits):
        o_s = json.dumps(oracle.data, ensure_ascii=False, sort_keys=True)
        t_s = json.dumps(target.data, ensure_ascii=False, sort_keys=True)
        diffs.append(f"data mismatch:\n      oracle: {o_s[:220]}\n      target: {t_s[:220]}")
    return diffs


def main() -> int:
    parser = argparse.ArgumentParser(description="Differential +++ TOML front matter test harness.")
    parser.add_argument(
        "--target",
        default="tomllib",
        choices=["tomllib", "tomli", "rtoml", "tomlkit", "lean", "lean-batch", "broken-dummy"],
    )
    parser.add_argument(
        "--oracle",
        default="tomllib",
        choices=["tomllib", "rtoml"],
    )
    parser.add_argument("--bin", dest="binary", help="Path to Lean toml-cli binary.")
    parser.add_argument("--fixtures-dir", type=Path, default=FM_FIXTURES_DIR)
    args = parser.parse_args()

    oracle_eng = make_engine(args.oracle)
    target_eng = make_engine(args.target, binary=args.binary)
    frac_digits = min(oracle_eng.datetime_frac_digits, target_eng.datetime_frac_digits)

    fixture_items: list[tuple[str, bytes]] = []
    if args.fixtures_dir.is_dir():
        for md in sorted(args.fixtures_dir.glob("*.md")):
            fixture_items.append((f"fixture/{md.name}", md.read_bytes()))

    synth_items = [(sc.case_id, sc.raw) for sc in SYNTHETIC_CASES]
    all_items = fixture_items + synth_items

    t0 = time.perf_counter()
    ores = oracle_eng.frontmatter_batch(all_items)
    tres = target_eng.frontmatter_batch(all_items)
    dt = time.perf_counter() - t0

    fix_pass = 0
    failures: list[tuple[str, list[str]]] = []
    for cid, _ in fixture_items:
        diffs = compare_fm(ores[cid], tres[cid], frac_digits=frac_digits)
        if diffs:
            failures.append((cid, diffs))
        else:
            fix_pass += 1

    syn_pass = 0
    for sc in SYNTHETIC_CASES:
        diffs = compare_fm(ores[sc.case_id], tres[sc.case_id], frac_digits=frac_digits)
        t = tres[sc.case_id]
        if t.ok != sc.expect_ok:
            diffs.append(f"expected ok={sc.expect_ok} ({sc.description}), got {t.ok}")
        if sc.expect_ok and t.ok and t.has_front_matter != sc.expect_has_fm:
            diffs.append(f"expected hasFrontMatter={sc.expect_has_fm}, got {t.has_front_matter}")
        if diffs:
            failures.append((sc.case_id, diffs))
        else:
            syn_pass += 1

    print(
        f"=== TOML +++ Front Matter Differential Report: target={target_eng.name} vs oracle={oracle_eng.name} ({dt:.3f}s) ==="
    )
    print(f"  Curated fixtures:     {fix_pass}/{len(fixture_items)} matched")
    print(f"  Synthetic edge cases: {syn_pass}/{len(SYNTHETIC_CASES)} passed")
    for cid, diffs in failures[:15]:
        print(f"  - {cid}:")
        for d in diffs:
            print(f"      {d}")
    return 0 if not failures else 1


if __name__ == "__main__":
    raise SystemExit(main())
