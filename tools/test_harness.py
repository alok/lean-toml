"""Unit & end-to-end protocol tests for the lean-toml differential testing harness."""

from __future__ import annotations

import stat
import sys
from pathlib import Path

from diff_fuzz import delta_minimize, run_dos_suite
from oracle import (
    BrokenDummyEngine,
    LeanTomlCliEngine,
    TomllibEngine,
    _parse_batch_framed_stdout,
    extract_toml_frontmatter_reference,
)
from tagged_json import is_tagged_leaf, tagged_json_equal


def test_tagged_json_equality_and_nanoseconds() -> None:
    # Real TOML table with keys named "type" and "value" is NOT a leaf!
    tbl = {
        "type": {"type": "string", "value": "foo"},
        "value": {"type": "string", "value": "bar"},
    }
    assert not is_tagged_leaf(tbl)
    assert is_tagged_leaf(tbl["type"])
    assert tagged_json_equal(tbl, tbl)

    # Offset datetime UTC instant equality & nanosecond precision
    assert tagged_json_equal(
        {"type": "datetime", "value": "1979-05-27T07:32:00.123456789Z"},
        {"type": "datetime", "value": "1979-05-27T00:32:00.123456789-07:00"},
        max_frac_digits=9,
    )
    assert not tagged_json_equal(
        {"type": "datetime", "value": "1979-05-27T07:32:00.123456789Z"},
        {"type": "datetime", "value": "1979-05-27T07:32:00.123456788Z"},
        max_frac_digits=9,
    )
    # NaN == NaN, +inf == inf, -inf != +inf
    assert tagged_json_equal({"type": "float", "value": "nan"}, {"type": "float", "value": "-nan"})
    assert tagged_json_equal({"type": "float", "value": "+inf"}, {"type": "float", "value": "inf"})
    assert not tagged_json_equal({"type": "float", "value": "-inf"}, {"type": "float", "value": "inf"})


def test_frontmatter_plus_splitter() -> None:
    has_fm, pay, body, line = extract_toml_frontmatter_reference(
        b"\xef\xbb\xbf+++\r\ntitle = 'hi'\r\n+++\r\nBody\r\n+++\r\nMore\r\n"
    )
    assert has_fm is True
    assert pay == "title = 'hi'\r\n"
    assert body == "Body\r\n+++\r\nMore\r\n"
    assert line == 4


def test_dos_suite_safe_on_tomllib() -> None:
    assert run_dos_suite(TomllibEngine(), timeout_s=3.0) is True


def test_batch_protocol_and_mock_toml_cli(tmp_path: Path) -> None:
    p_ok = '{"k":{"type":"string","value":"λ🚀"}}'.encode("utf-8")
    p_err = "line 1: error".encode("utf-8")
    framed = (
        f"===CASE a OK {len(p_ok)}\n".encode("utf-8")
        + p_ok
        + b"\n"
        + f"===CASE b ERR {len(p_err)}\n".encode("utf-8")
        + p_err
        + b"\n"
    )
    assert _parse_batch_framed_stdout(framed) == {"a": (True, p_ok), "b": (False, p_err)}

    mock_cli = tmp_path / "mock-toml-cli"
    mock_cli.write_text(
        f"""#!{sys.executable}
import json, pathlib, sys
cmd = sys.argv[1]
def emit(cid, ok, data):
    tag = "OK" if ok else "ERR"
    sys.stdout.buffer.write(f"===CASE {{cid}} {{tag}} {{len(data)}}\\n".encode() + data + b"\\n")

if cmd == "decode":
    raw = sys.stdin.buffer.read()
    if b"BAD" in raw:
        sys.stderr.write("invalid toml\\n")
        sys.exit(1)
    sys.stdout.write(json.dumps({{"a": {{"type": "integer", "value": "1"}}}}) + "\\n")
elif cmd == "encode":
    sys.stdout.write("a = 1\\n")
elif cmd == "frontmatter":
    sys.stdout.write(json.dumps({{"hasFrontMatter": True, "data": {{"a": {{"type": "integer", "value": "1"}}}}, "body": "hi\\n", "bodyStartLine": 4}}))
elif cmd in ("batch-decode", "batch-encode", "batch-frontmatter"):
    for ln in pathlib.Path(sys.argv[2]).read_text().splitlines():
        if not ln.strip(): continue
        cid, fp = ln.split("\\t", 1)
        raw = pathlib.Path(fp).read_bytes()
        if b"BAD" in raw:
            emit(cid, False, b"invalid toml")
        elif cmd == "batch-decode":
            emit(cid, True, json.dumps({{"a": {{"type": "integer", "value": "1"}}}}).encode())
        elif cmd == "batch-encode":
            emit(cid, True, b"a = 1\\n")
        else:
            emit(cid, True, json.dumps({{"hasFrontMatter": True, "data": {{"a": {{"type": "integer", "value": "1"}}}}, "body": "hi\\n", "bodyStartLine": 4}}).encode())
""",
        encoding="utf-8",
    )
    mock_cli.chmod(mock_cli.stat().st_mode | stat.S_IEXEC)

    for batch_mode in (False, True):
        eng = LeanTomlCliEngine(mock_cli, batch=batch_mode)
        dec = eng.decode_batch([("ok", b"a = 1\n"), ("bad", b"BAD")])
        assert dec["ok"].ok and dec["ok"].tagged_json == {"a": {"type": "integer", "value": "1"}}
        assert not dec["bad"].ok

        enc = eng.encode_batch([("e1", {"a": {"type": "integer", "value": "1"}}), ("e2", {})])
        assert enc["e1"].ok and enc["e1"].toml_text == "a = 1\n"

        fm = eng.frontmatter_batch([("f1", b"+++\na = 1\n+++\nhi\n"), ("f2", b"+++\na = 1\n+++\nhi\n")])
        assert fm["f1"].ok and fm["f1"].has_front_matter and fm["f1"].body == "hi\n" and fm["f1"].body_start_line == 4


def test_delta_minimizer_shrinks_toml() -> None:
    oracle = TomllibEngine()
    target = BrokenDummyEngine()
    big = b"a = 1\nb = 2\nc = [1, 2, 3]\n[tbl]\nx = 'hello'\n"
    shrunk, disc = delta_minimize(big, "json_mismatch", oracle, target)
    assert disc.kind == "json_mismatch"
    assert len(shrunk) <= 4
    assert len(shrunk) < len(big)
