#!/usr/bin/env python3
"""Grammar-guided + mutation-based TOML 1.0.0 differential fuzzer, DoS suite, & ddmin shrinker.

Features:
  - Grammar-guided TOML 1.0.0 generator covering bare/quoted/dotted keys, basic/ml-basic/
    literal/ml-literal strings with escapes & line-ending backslash trimming, dec/hex/oct/bin
    integers with underscores, floats + `±inf`/`±nan`, all 4 RFC-3339 / TOML datetime types,
    heterogeneous arrays, inline tables, `[table]` & `[[array.of.tables]]`, comments, CRLF,
    and adversarial malformed TOML 1.0.0 inputs (including TOML 1.1.0-only constructs that
    TOML 1.0.0 MUST reject!).
  - Seed mutator over official `toml-test` 1.0.0 + real-world TOML files.
  - TOML DoS & security stress suite (`--dos`): 500-deep nested arrays/inline tables/dotted
    keys, 10,000-key tables, 256KB strings, invalid UTF-8, UTF-8 surrogates, NUL bytes,
    illegal control chars, and `\\uD800` surrogate escapes.
  - Multi-stage `ddmin` minimizer saving shrunk counterexamples to `tools/regressions/`.

Usage:
  cd tools && uv run diff_fuzz.py --target lean-batch --bin ../.lake/build/bin/toml-cli --count 2000 --dos
  cd tools && uv run diff_fuzz.py --target tomllib --oracle tomllib --count 500 --dos --no-save
"""

from __future__ import annotations

import argparse
import hashlib
import json
import random
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Callable

from oracle import TomlEngine, make_engine
from tagged_json import tagged_json_equal

REPO_ROOT = Path(__file__).resolve().parent.parent
TOOLS_DIR = Path(__file__).resolve().parent
TOML_TEST_DIR = REPO_ROOT / "test-data" / "toml-test" / "tests"
REAL_WORLD_DIR = REPO_ROOT / "test-data" / "real-world"
DEFAULT_REGRESSIONS_DIR = TOOLS_DIR / "regressions"

BARE_KEYS = ["a", "b", "c", "key_1", "k-2", "1234", "foo", "bar", "type", "value"]
QUOTED_KEYS = ['""', '"a.b"', '"with space"', "'literal.key'", '"λ"', '"emoji-🚀"']


class TomlGrammarGenerator:
    def __init__(self, rng: random.Random) -> None:
        self.rng = rng

    def gen_key(self) -> str:
        r = self.rng
        if r.random() < 0.7:
            return r.choice(BARE_KEYS)
        return r.choice(QUOTED_KEYS)

    def gen_scalar(self) -> str:
        r = self.rng
        k = r.randrange(9)
        if k == 0:
            return r.choice(["true", "false"])
        if k == 1:
            return r.choice(
                [
                    "0",
                    "+42",
                    "-17",
                    "1_000_000",
                    "0xdead_beef",
                    "0o755",
                    "0b1010_0101",
                    "9223372036854775807",
                    "-9223372036854775808",
                ]
            )
        if k == 2:
            return r.choice(
                [
                    "0.0",
                    "-0.0",
                    "+1.0",
                    "3.14159",
                    "1e6",
                    "-2E-2",
                    "6.626e-34",
                    "1_000.5_0",
                    "inf",
                    "+inf",
                    "-inf",
                    "nan",
                    "+nan",
                    "-nan",
                ]
            )
        if k == 3:
            # Basic string with escapes
            escs = ["\\b", "\\t", "\\n", "\\f", "\\r", '\\"', "\\\\", "\\u03BB", "\\U0001F680", "hi", " "]
            return '"' + "".join(r.choice(escs) for _ in range(r.randint(0, 5))) + '"'
        if k == 4:
            # Literal string
            return "'" + r.choice(["raw\\path", 'has "quotes"', "abc 123", "", "λ 🚀"]) + "'"
        if k == 5:
            # Multiline basic string with line-ending backslash
            return '"""\nline 1 \\\n   joined\n""quotes""\n"""'
        if k == 6:
            # Multiline literal string
            return "'''\nraw line 1\nraw \\ line 2\n'''"
        if k == 7:
            # Datetimes (all 4 kinds)
            return r.choice(
                [
                    "1979-05-27T07:32:00Z",
                    "1979-05-27T00:32:00-07:00",
                    "1979-05-27T00:32:00.999999+05:30",
                    "1979-05-27 07:32:00Z",
                    "2024-02-29T12:00:00Z",  # leap year!
                    "1979-05-27T07:32:00",
                    "1979-05-27T07:32:00.123",
                    "1979-05-27",
                    "07:32:00",
                    "07:32:00.500000",
                ]
            )
        return '"hello"'

    def gen_value(self, depth: int = 0) -> str:
        r = self.rng
        if depth >= 2 or r.random() < 0.65:
            return self.gen_scalar()
        if r.random() < 0.55:
            # Array (can be multiline + trailing comma + comments)
            items = [self.gen_value(depth + 1) for _ in range(r.randint(0, 4))]
            trailing = "," if (items and r.random() < 0.35) else ""
            if r.random() < 0.35:
                return "[\n  " + ",\n  ".join(items) + trailing + "\n]"
            return "[" + ", ".join(items) + trailing + "]"
        # Inline table (strict TOML 1.0.0: single-line, NO trailing comma!)
        pairs: list[str] = []
        used: set[str] = set()
        for _ in range(r.randint(0, 3)):
            k = r.choice(["x", "y", "z", "k1", "k2"])
            if k in used:
                continue
            used.add(k)
            # Single-line scalar or nested inline
            val = self.gen_scalar() if r.random() < 0.8 else "{ a = 1 }"
            val = val.replace("\n", " ")
            if val.startswith('"""') or val.startswith("'''"):
                val = '"inline"'
            pairs.append(f"{k} = {val}")
        return "{ " + ", ".join(pairs) + " }"

    def gen_valid_doc(self) -> bytes:
        r = self.rng
        lines: list[str] = []
        if r.random() < 0.3:
            lines.append("# Top-level comment")

        # Root key-values (ensure unique keys)
        used_root: set[str] = set()
        for i in range(r.randint(1, 4)):
            k = f"k{i}" if r.random() < 0.5 else self.gen_key()
            norm = k.strip("\"'")
            if norm in used_root:
                continue
            used_root.add(norm)
            comment = " # c" if r.random() < 0.25 else ""
            lines.append(f"{k} = {self.gen_value(0)}{comment}")

        # Optionally add dotted keys
        if r.random() < 0.4:
            lines.append(f"dot.sub1 = {self.gen_scalar()}")
            lines.append(f"dot.sub2 = {self.gen_scalar()}")

        # Optionally add standard tables
        for t in range(r.randint(0, 2)):
            lines.append(f"\n[tbl{t}]")
            lines.append(f"a = {self.gen_value(0)}")
            lines.append(f"b = {self.gen_scalar()}")

        # Optionally add array of tables
        if r.random() < 0.4:
            for j in range(r.randint(1, 3)):
                lines.append("\n[[items]]")
                lines.append(f"idx = {j}")
                lines.append(f"val = {self.gen_value(1)}")

        text = "\n".join(lines) + "\n"
        if r.random() < 0.25:
            text = text.replace("\n", "\r\n")
        return text.encode("utf-8")

    def gen_malformed_doc(self) -> bytes:
        r = self.rng
        templates: list[bytes] = [
            b"a = 1\na = 2\n",  # duplicate key
            b"a.b = 1\na.b = 2\n",  # duplicate dotted key
            b"a = 1\na.b = 2\n",  # dotted into scalar
            b"a = { b = 1 }\na.c = 2\n",  # extending immutable inline table!
            b"[a]\nb = 1\n[a]\nc = 2\n",  # duplicate table header
            b"a = { x = 1, }\n",  # TOML 1.0.0 forbids trailing comma in inline table!
            b"a = {\n  x = 1\n}\n",  # TOML 1.0.0 forbids newline in inline table!
            b'a = "\\x41"\n',  # TOML 1.0.0 forbids \x escape!
            b'a = "\\e"\n',  # TOML 1.0.0 forbids \e escape!
            b'a = "\\q"\n',  # invalid escape
            b'a = "\\uD800"\n',  # surrogate escape
            b"a = 01\n",  # leading zero int
            b"a = 1__0\n",  # double underscore
            b"a = _1\n",  # leading underscore
            b"a = 1_\n",  # trailing underscore
            b"a = 1.\n",  # trailing dot float
            b"a = .5\n",  # leading dot float
            b"a = 1.e5\n",  # dot before exp
            b"a = 2023-02-29\n",  # non-leap Feb 29
            b"a = 2023-04-31\n",  # Apr 31
            b"a = 12:30\n",  # TOML 1.0.0 forbids time without seconds!
            b"a = 2023-01-01T12:30Z\n",  # TOML 1.0.0 forbids datetime without seconds!
            b"a = 25:00:00\n",  # invalid hour
            b"a = [1, 2\n",  # unclosed array
            b"a = [1,,2]\n",  # double comma
            b"a = 1 b = 2\n",  # two kv on one line
            b"[[a]]\n[a]\n",  # table conflicts with array of tables
            b"[a]\nb = 1\n[[a]]\n",  # array of tables conflicts with table
            b'a = "unterminated\n',
            b"a = 'unterminated\n",
            b'a = "ctrl\x07char"\n',  # raw C0 control in string
            b"# comment \x00 nul\n",  # raw NUL in comment
            b'a = "\xff\xfe"\n',  # invalid UTF-8
        ]
        return r.choice(templates)

    def generate(self) -> bytes:
        if self.rng.random() < 0.7:
            return self.gen_valid_doc()
        return self.gen_malformed_doc()


def load_mutation_seeds() -> list[bytes]:
    seeds: list[bytes] = []
    manifest = TOML_TEST_DIR / "files-toml-1.0.0"
    if manifest.is_file():
        for ln in manifest.read_text(encoding="utf-8").splitlines():
            rel = ln.strip()
            if rel.endswith(".toml"):
                p = TOML_TEST_DIR / rel
                if p.is_file():
                    raw = p.read_bytes()
                    if len(raw) <= 2048:
                        seeds.append(raw)
    cfg_dir = REAL_WORLD_DIR / "configs"
    if cfg_dir.is_dir():
        for p in sorted(cfg_dir.glob("*.toml")):
            raw = p.read_bytes()
            if len(raw) <= 4096:
                seeds.append(raw)
    return seeds


def mutate_toml(rng: random.Random, seed: bytes) -> bytes:
    buf = bytearray(seed)
    if not buf:
        return b"a = 1\n"
    for _ in range(rng.randint(1, 3)):
        if not buf:
            break
        op = rng.randrange(6)
        if op == 0 and len(buf) > 1:
            i = rng.randrange(len(buf))
            j = min(len(buf), i + rng.randint(1, min(6, len(buf) - i)))
            del buf[i:j]
        elif op == 1:
            tok = rng.choice(
                [b" = ", b".", b",", b"[", b"]", b"{", b"}", b'"', b"'", b'"""', b"'''", b"#", b"\n", b"\r\n", b"_", b"\\"]
            )
            pos = rng.randrange(len(buf) + 1)
            buf[pos:pos] = tok
        elif op == 2:
            pos = rng.randrange(len(buf))
            buf[pos] = rng.choice([0x00, 0x07, 0x09, 0x0A, 0x0D, 0x20, 0x22, 0x27, 0x2E, 0x3D, 0x5B, 0x5D, 0xFF])
        elif op == 3 and len(buf) > 2:
            buf = buf[: rng.randint(1, len(buf) - 1)]
        elif op == 4:
            lines = bytes(buf).splitlines(keepends=True)
            if lines:
                idx = rng.randrange(len(lines))
                lines.insert(idx, lines[idx])
                buf = bytearray(b"".join(lines))
        else:
            buf[0:0] = rng.choice([b"[t]\n", b"[[a]]\n", b"\xef\xbb\xbf", b"# c\n"])
    return bytes(buf)


# ---------------------------------------------------------------------------
# Discrepancy detection & Delta Minimization (ddmin)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Discrepancy:
    kind: str  # accept_reject, json_mismatch, crash, timeout
    detail: str


def check_batch_discrepancies(
    items: list[tuple[str, bytes]],
    oracle: TomlEngine,
    target: TomlEngine,
    *,
    timeout_s: float,
) -> dict[str, Discrepancy]:
    ores = oracle.decode_batch(items, timeout_s=timeout_s)
    tres = target.decode_batch(items, timeout_s=timeout_s)
    frac = min(oracle.datetime_frac_digits, target.datetime_frac_digits)
    out: dict[str, Discrepancy] = {}
    for cid, _ in items:
        o, t = ores[cid], tres[cid]
        if t.crashed:
            out[cid] = Discrepancy("crash", t.error)
        elif t.timed_out:
            out[cid] = Discrepancy("timeout", "timeout")
        elif o.ok != t.ok:
            out[cid] = Discrepancy(
                "accept_reject",
                f"oracle ok={o.ok} ({o.error[:120]}) vs target ok={t.ok} ({t.error[:120]})",
            )
        elif o.ok and not tagged_json_equal(o.tagged_json, t.tagged_json, max_frac_digits=frac):
            out[cid] = Discrepancy(
                "json_mismatch",
                f"oracle={json.dumps(o.tagged_json)[:140]} vs target={json.dumps(t.tagged_json)[:140]}",
            )
    return out


def _ddmin_bytes(
    chunks: list[bytes], predicate: Callable[[list[bytes]], bool], *, max_evals: int = 120
) -> list[bytes]:
    if len(chunks) <= 1:
        return chunks
    n = 2
    evals = 0
    cur = list(chunks)
    while len(cur) >= 2 and evals < max_evals:
        sz = max(1, len(cur) // n)
        reduced = False
        for start in range(0, len(cur), sz):
            if evals >= max_evals:
                break
            sub = cur[start : start + sz]
            if len(sub) < len(cur):
                evals += 1
                if predicate(sub):
                    cur = sub
                    n = 2
                    reduced = True
                    break
        if reduced:
            continue
        for start in range(0, len(cur), sz):
            if evals >= max_evals:
                break
            comp = cur[:start] + cur[start + sz :]
            if comp:
                evals += 1
                if predicate(comp):
                    cur = comp
                    n = max(n - 1, 2)
                    reduced = True
                    break
        if not reduced:
            if n >= len(cur):
                break
            n = min(len(cur), n * 2)
    return cur


def delta_minimize(
    raw: bytes,
    initial_kind: str,
    oracle: TomlEngine,
    target: TomlEngine,
    *,
    timeout_s: float = 5.0,
) -> tuple[bytes, Discrepancy]:
    cache: dict[bytes, Discrepancy | None] = {}

    def test_cand(cand: bytes) -> Discrepancy | None:
        if cand in cache:
            return cache[cand]
        res = check_batch_discrepancies([("min", cand)], oracle, target, timeout_s=timeout_s)
        d = res.get("min")
        cache[cand] = d
        return d

    def matches(cand: bytes) -> bool:
        d = test_cand(cand)
        return d is not None and d.kind == initial_kind

    cur = raw
    for tiny in (b"a=1", b"a=", b"[a]", b"="):
        if len(tiny) < len(cur) and matches(tiny):
            cur = tiny
            break

    lines = cur.splitlines(keepends=True)
    if len(lines) > 1:
        lines = _ddmin_bytes(lines, lambda ch: matches(b"".join(ch)), max_evals=80)
        cur = b"".join(lines)

    if 1 < len(cur) <= 256:
        bchunks = [cur[i : i + 1] for i in range(len(cur))]
        bchunks = _ddmin_bytes(bchunks, lambda ch: matches(b"".join(ch)), max_evals=100)
        cur = b"".join(bchunks)

    final_disc = test_cand(cur)
    assert final_disc is not None
    return cur, final_disc


# ---------------------------------------------------------------------------
# TOML DoS & Security Stress Suite
# ---------------------------------------------------------------------------


def build_dos_cases() -> list[tuple[str, bytes, bool, str]]:
    """Return `(case_id, payload, must_reject, description)`."""
    deep_arr = b"a = " + (b"[" * 500) + b"1" + (b"]" * 500) + b"\n"
    deep_tbl = b"a = " + (b"{k = " * 500) + b"1" + (b"}" * 500) + b"\n"
    deep_dotted = (".".join(f"k{i}" for i in range(500)) + " = 1\n").encode("utf-8")
    wide_table = "".join(f"k_{i} = {i}\n" for i in range(10_000)).encode("utf-8")
    huge_str = b"s = '''\n" + (b"x" * 262_144) + b"\n'''\n"
    invalid_utf8 = b'k = "\xff\xfe\xfd"\n'
    utf8_surrogate = b'k = "\xed\xa0\x80"\n'
    literal_nul = b'k = "a\x00b"\n'
    illegal_ctrl = b'k = "a\x07\x0b\x1fb"\n'
    surrogate_esc = b'k = "\\uD800"\n'

    return [
        ("dos/deep-array-500", deep_arr, False, "500-deep nested array (must not stack overflow)"),
        ("dos/deep-inline-table-500", deep_tbl, False, "500-deep nested inline table (must not stack overflow)"),
        ("dos/deep-dotted-key-500", deep_dotted, False, "500-segment dotted key"),
        ("dos/wide-table-10000", wide_table, False, "10,000-entry top-level table"),
        ("dos/huge-string-256k", huge_str, False, "256 KB multiline literal string"),
        ("dos/invalid-utf8", invalid_utf8, True, "Invalid UTF-8 bytes"),
        ("dos/utf8-surrogate", utf8_surrogate, True, "UTF-8 encoded surrogate U+D800"),
        ("dos/literal-nul", literal_nul, True, "Literal NUL byte in string"),
        ("dos/illegal-ctrl", illegal_ctrl, True, "Illegal C0 control chars in string"),
        ("dos/surrogate-escape", surrogate_esc, True, "Unicode surrogate escape \\uD800"),
    ]


def run_dos_suite(target: TomlEngine, *, timeout_s: float = 3.0) -> bool:
    cases = build_dos_cases()
    print(f"\n=== TOML DoS & Security Stress Suite: target={target.name} (timeout={timeout_s:.1f}s/case) ===")
    all_safe = True
    for cid, raw, must_reject, desc in cases:
        t0 = time.perf_counter()
        res = target.decode_batch([(cid, raw)], timeout_s=timeout_s)[cid]
        dt = time.perf_counter() - t0
        safe = (not res.crashed) and (not res.timed_out)
        if must_reject and res.ok:
            safe = False
            reason = "UNSAFE: accepted payload that MUST be rejected"
        elif res.timed_out:
            reason = "TIMEOUT"
        elif res.crashed:
            reason = f"CRASH ({res.error})"
        else:
            reason = (
                "accepted"
                if res.ok
                else f"rejected ({res.error.splitlines()[0][:65] if res.error else 'err'})"
            )
        if not safe:
            all_safe = False
        tag = "SAFE" if safe else "FAIL"
        print(f"  [{tag}] {cid:<26s} {dt*1000:6.1f}ms  {desc} -> {reason}")
    return all_safe


def save_regression(
    reg_dir: Path,
    raw: bytes,
    disc: Discrepancy,
    *,
    orig_len: int,
    seed: int,
    oracle_name: str,
    target_name: str,
) -> Path:
    reg_dir.mkdir(parents=True, exist_ok=True)
    digest = hashlib.sha1(raw).hexdigest()[:10]
    data_path = reg_dir / f"{disc.kind}-{digest}.toml"
    meta_path = reg_dir / f"{disc.kind}-{digest}.meta.json"
    data_path.write_bytes(raw)
    meta = {
        "kind": disc.kind,
        "detail": disc.detail,
        "minimized_bytes": len(raw),
        "original_bytes": orig_len,
        "seed": seed,
        "oracle": oracle_name,
        "target": target_name,
        "input_repr": repr(raw),
    }
    meta_path.write_text(json.dumps(meta, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return data_path


def replay_regressions(
    reg_dir: Path, oracle: TomlEngine, target: TomlEngine, *, timeout_s: float
) -> int:
    if not reg_dir.is_dir():
        print(f"No regressions directory at {reg_dir} (0 cases).")
        return 0
    files = sorted(p for p in reg_dir.iterdir() if p.suffix == ".toml")
    if not files:
        print(f"No saved TOML regressions in {reg_dir} (0 cases).")
        return 0
    items = [(p.name, p.read_bytes()) for p in files]
    discs = check_batch_discrepancies(items, oracle, target, timeout_s=timeout_s)
    passed = len(files) - len(discs)
    print(f"=== Regression Replay ({reg_dir}): {passed}/{len(files)} passed ===")
    for name, d in sorted(discs.items()):
        print(f"  - [{d.kind}] {name}: {d.detail[:180]}")
    return 0 if not discs else 1


def main() -> int:
    parser = argparse.ArgumentParser(description="Differential TOML 1.0.0 grammar + mutation fuzzer.")
    parser.add_argument(
        "--target",
        required=True,
        choices=["tomllib", "tomli", "rtoml", "tomlkit", "toml", "lean", "lean-batch", "broken-dummy"],
    )
    parser.add_argument("--oracle", default="tomllib", choices=["tomllib", "rtoml"])
    parser.add_argument("--bin", dest="binary", help="Path to Lean toml-cli binary.")
    parser.add_argument("--count", type=int, default=500)
    parser.add_argument("--batch-size", type=int, default=100)
    parser.add_argument("--seed", type=int, default=42)
    parser.add_argument("--max-failures", type=int, default=10)
    parser.add_argument("--timeout", type=float, default=5.0)
    parser.add_argument("--dos", action="store_true")
    parser.add_argument("--dos-timeout", type=float, default=3.0)
    parser.add_argument("--no-minimize", action="store_true")
    parser.add_argument("--no-save", action="store_true")
    parser.add_argument("--regressions-dir", type=Path, default=DEFAULT_REGRESSIONS_DIR)
    parser.add_argument("--replay-regressions", action="store_true")
    args = parser.parse_args()

    oracle = make_engine(args.oracle)
    target = make_engine(args.target, binary=args.binary)

    if args.replay_regressions:
        return replay_regressions(args.regressions_dir, oracle, target, timeout_s=args.timeout)

    rng = random.Random(args.seed)
    gen = TomlGrammarGenerator(rng)
    seeds = load_mutation_seeds()

    t0 = time.perf_counter()
    total_tested = 0
    total_discrepancies = 0
    saved_hashes: set[str] = set()
    kind_counts: dict[str, int] = {}

    while total_tested < args.count and len(saved_hashes) < args.max_failures:
        batch_n = min(args.batch_size, args.count - total_tested)
        batch: list[tuple[str, bytes]] = []
        for _ in range(batch_n):
            cid = f"tfuzz_{total_tested:06d}"
            total_tested += 1
            raw = mutate_toml(rng, rng.choice(seeds)) if (seeds and rng.random() < 0.35) else gen.generate()
            batch.append((cid, raw))

        discs = check_batch_discrepancies(batch, oracle, target, timeout_s=args.timeout)
        if not discs:
            continue

        batch_map = dict(batch)
        for cid, disc in discs.items():
            total_discrepancies += 1
            kind_counts[disc.kind] = kind_counts.get(disc.kind, 0) + 1
            if len(saved_hashes) >= args.max_failures:
                continue
            orig_raw = batch_map[cid]
            if args.no_minimize:
                min_raw, min_disc = orig_raw, disc
            else:
                min_raw, min_disc = delta_minimize(
                    orig_raw, disc.kind, oracle, target, timeout_s=args.timeout
                )
            h = hashlib.sha1(min_raw).hexdigest()[:10]
            if h in saved_hashes:
                continue
            saved_hashes.add(h)
            if not args.no_save:
                path = save_regression(
                    args.regressions_dir,
                    min_raw,
                    min_disc,
                    orig_len=len(orig_raw),
                    seed=args.seed,
                    oracle_name=oracle.name,
                    target_name=target.name,
                )
                loc = str(path.relative_to(REPO_ROOT))
            else:
                loc = "(not saved)"
            print(
                f"  [FOUND {min_disc.kind}] {cid}: shrunk {len(orig_raw)}B -> {len(min_raw)}B "
                f"input={min_raw!r} -> {loc}"
            )

    elapsed = time.perf_counter() - t0
    rate = total_tested / elapsed if elapsed > 0 else 0.0
    print(
        f"=== TOML Differential Fuzz Report: target={target.name} vs oracle={oracle.name} (seed={args.seed}) ==="
    )
    print(
        f"  Tested: {total_tested} inputs in {elapsed:.3f}s ({rate:.1f} inputs/s) | "
        f"Discrepancies: {total_discrepancies} | Unique minimized: {len(saved_hashes)}"
    )
    if kind_counts:
        print(f"  Breakdown: {kind_counts}")

    dos_ok = run_dos_suite(target, timeout_s=args.dos_timeout) if args.dos else True
    return 0 if (total_discrepancies == 0 and dos_ok) else 1


if __name__ == "__main__":
    raise SystemExit(main())
