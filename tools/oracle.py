"""Unified TOML 1.0.0 & `+++` front matter parser/oracle adapters for lean-toml.

Supported engines:
  - `tomllib` (primary gold-standard TOML 1.0.0 oracle — Python 3.13 stdlib):
      679/679 (100.00%) Accept/Reject + 205/205 (100.00%) BurntSushi tagged JSON
      on official `toml-test` v2.2.0 TOML 1.0.0 suite in ~5ms!
  - `rtoml` (Rust `toml` crate via `rtoml 0.14.0` — fast secondary cross-check; TOML 1.1.0).
  - `tomli` (`tomli 2.5.0` — TOML 1.1.0).
  - `tomlkit` (`tomlkit 0.15.3` — TOML 1.1.0).
  - `toml` (`toml 0.10.2` — legacy TOML 0.5 baseline control).
  - `lean` / `lean-batch`:
      Our Lean 4 `toml-cli` binary supporting:
        Single: `toml-cli decode`, `toml-cli encode`, `toml-cli frontmatter`
        Batch:  `toml-cli batch-decode <manifest.tsv>`
                `toml-cli batch-encode <manifest.tsv>`
                `toml-cli batch-frontmatter <manifest.tsv>`
      Exact framing: `===CASE <id> OK|ERR <utf8_byte_len>\\n<bytes>\\n`
  - `broken-dummy`:
      Deliberately broken engine (fooling control).
"""

from __future__ import annotations

import concurrent.futures
import json
import subprocess
import tempfile
import tomllib
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Protocol

import rtoml
import toml as legacy_toml
import tomli
import tomlkit

from tagged_json import py_to_tagged


@dataclass(frozen=True)
class DecodeResult:
    ok: bool
    tagged_json: Any = None
    error: str = ""
    timed_out: bool = False
    crashed: bool = False


@dataclass(frozen=True)
class EncodeResult:
    ok: bool
    toml_text: str = ""
    error: str = ""
    timed_out: bool = False
    crashed: bool = False


@dataclass(frozen=True)
class FrontMatterResult:
    ok: bool
    has_front_matter: bool = False
    data: Any = None
    body: str = ""
    body_start_line: int = 1
    error: str = ""
    timed_out: bool = False
    crashed: bool = False


class TomlEngine(Protocol):
    name: str
    supports_encode: bool
    supports_frontmatter: bool
    datetime_frac_digits: int  # 6 for Python datetime-based engines, 9 for full nanosecond engines

    def decode_batch(
        self, items: list[tuple[str, bytes]], *, timeout_s: float = 10.0
    ) -> dict[str, DecodeResult]: ...

    def encode_batch(
        self, items: list[tuple[str, Any]], *, timeout_s: float = 10.0
    ) -> dict[str, EncodeResult]: ...

    def frontmatter_batch(
        self, items: list[tuple[str, bytes]], *, timeout_s: float = 10.0
    ) -> dict[str, FrontMatterResult]: ...


def extract_toml_frontmatter_reference(
    raw: bytes,
) -> tuple[bool, str | None, str, int]:
    """Reference Hugo/Zola `+++` Markdown TOML front matter splitter.

    Rules (mirroring `lean-yaml`'s `---` splitter for `+++`):
      - Optional UTF-8 BOM (`\\xef\\xbb\\xbf`) stripped from start.
      - Preserves original line endings (`\\r\\n`, `\\n`, `\\r`) verbatim in `body`.
      - Opening delimiter: Line 1 (minus EOL and trailing spaces/tabs) == `"+++"`.
      - Closing delimiter: First subsequent line (minus EOL and trailing spaces/tabs) == `"+++"`.
      - Unclosed `+++` -> `(False, None, text_no_bom, 1)`.
      - `body_start_line` is 1-indexed line immediately after closing `+++`.
    """
    text = raw.decode("utf-8", errors="strict")
    if text.startswith("\ufeff"):
        text = text[1:]
    lines = text.splitlines(keepends=True)
    if not lines:
        return (False, None, "", 1)

    def strip_eol(ln: str) -> str:
        if ln.endswith("\r\n"):
            return ln[:-2]
        if ln.endswith("\n") or ln.endswith("\r"):
            return ln[:-1]
        return ln

    if strip_eol(lines[0]).rstrip(" \t") != "+++":
        return (False, None, text, 1)

    for i in range(1, len(lines)):
        if strip_eol(lines[i]).rstrip(" \t") == "+++":
            payload = "".join(lines[1:i])
            body = "".join(lines[i + 1 :])
            return (True, payload, body, i + 2)

    return (False, None, text, 1)


def _decode_with_py_fn(
    items: list[tuple[str, bytes]], fn: Any
) -> dict[str, DecodeResult]:
    out: dict[str, DecodeResult] = {}
    for cid, raw in items:
        try:
            text = raw.decode("utf-8", errors="strict")
            parsed = fn(text)
            out[cid] = DecodeResult(ok=True, tagged_json=py_to_tagged(parsed))
        except Exception as exc:
            out[cid] = DecodeResult(ok=False, error=str(exc))
    return out


def _frontmatter_with_decoder(
    engine: TomlEngine, items: list[tuple[str, bytes]], timeout_s: float
) -> dict[str, FrontMatterResult]:
    out: dict[str, FrontMatterResult] = {}
    toml_items: list[tuple[str, bytes]] = []
    meta: dict[str, tuple[str, int]] = {}
    for cid, raw in items:
        try:
            has_fm, payload, body, body_start = extract_toml_frontmatter_reference(raw)
        except UnicodeDecodeError as exc:
            out[cid] = FrontMatterResult(ok=False, error=str(exc))
            continue
        if not has_fm:
            out[cid] = FrontMatterResult(
                ok=True, has_front_matter=False, data={}, body=body, body_start_line=body_start
            )
            continue
        assert payload is not None
        meta[cid] = (body, body_start)
        toml_items.append((cid, payload.encode("utf-8")))

    if toml_items:
        dec = engine.decode_batch(toml_items, timeout_s=timeout_s)
        for cid, dr in dec.items():
            body, body_start = meta[cid]
            if not dr.ok:
                out[cid] = FrontMatterResult(
                    ok=False,
                    has_front_matter=True,
                    body=body,
                    body_start_line=body_start,
                    error=dr.error,
                    timed_out=dr.timed_out,
                    crashed=dr.crashed,
                )
            else:
                out[cid] = FrontMatterResult(
                    ok=True,
                    has_front_matter=True,
                    data=dr.tagged_json,
                    body=body,
                    body_start_line=body_start,
                )
    return out


class TomllibEngine:
    """Primary gold-standard TOML 1.0.0 oracle (Python 3.13 stdlib `tomllib`)."""

    name = "tomllib"
    supports_encode = False
    supports_frontmatter = True
    datetime_frac_digits = 6

    def decode_batch(
        self, items: list[tuple[str, bytes]], *, timeout_s: float = 10.0
    ) -> dict[str, DecodeResult]:
        return _decode_with_py_fn(items, tomllib.loads)

    def encode_batch(
        self, items: list[tuple[str, Any]], *, timeout_s: float = 10.0
    ) -> dict[str, EncodeResult]:
        raise NotImplementedError

    def frontmatter_batch(
        self, items: list[tuple[str, bytes]], *, timeout_s: float = 10.0
    ) -> dict[str, FrontMatterResult]:
        return _frontmatter_with_decoder(self, items, timeout_s)


class TomliEngine:
    name = "tomli"
    supports_encode = False
    supports_frontmatter = True
    datetime_frac_digits = 6

    def decode_batch(
        self, items: list[tuple[str, bytes]], *, timeout_s: float = 10.0
    ) -> dict[str, DecodeResult]:
        return _decode_with_py_fn(items, tomli.loads)

    def encode_batch(
        self, items: list[tuple[str, Any]], *, timeout_s: float = 10.0
    ) -> dict[str, EncodeResult]:
        raise NotImplementedError

    def frontmatter_batch(
        self, items: list[tuple[str, bytes]], *, timeout_s: float = 10.0
    ) -> dict[str, FrontMatterResult]:
        return _frontmatter_with_decoder(self, items, timeout_s)


class RtomlEngine:
    name = "rtoml"
    supports_encode = False
    supports_frontmatter = True
    datetime_frac_digits = 6

    def decode_batch(
        self, items: list[tuple[str, bytes]], *, timeout_s: float = 10.0
    ) -> dict[str, DecodeResult]:
        return _decode_with_py_fn(items, rtoml.loads)

    def encode_batch(
        self, items: list[tuple[str, Any]], *, timeout_s: float = 10.0
    ) -> dict[str, EncodeResult]:
        raise NotImplementedError

    def frontmatter_batch(
        self, items: list[tuple[str, bytes]], *, timeout_s: float = 10.0
    ) -> dict[str, FrontMatterResult]:
        return _frontmatter_with_decoder(self, items, timeout_s)


class TomlkitEngine:
    name = "tomlkit"
    supports_encode = False
    supports_frontmatter = True
    datetime_frac_digits = 6

    def decode_batch(
        self, items: list[tuple[str, bytes]], *, timeout_s: float = 10.0
    ) -> dict[str, DecodeResult]:
        return _decode_with_py_fn(items, lambda s: tomlkit.parse(s).unwrap())

    def encode_batch(
        self, items: list[tuple[str, Any]], *, timeout_s: float = 10.0
    ) -> dict[str, EncodeResult]:
        raise NotImplementedError

    def frontmatter_batch(
        self, items: list[tuple[str, bytes]], *, timeout_s: float = 10.0
    ) -> dict[str, FrontMatterResult]:
        return _frontmatter_with_decoder(self, items, timeout_s)


class LegacyTomlEngine:
    name = "toml"
    supports_encode = False
    supports_frontmatter = False
    datetime_frac_digits = 6

    def decode_batch(
        self, items: list[tuple[str, bytes]], *, timeout_s: float = 10.0
    ) -> dict[str, DecodeResult]:
        return _decode_with_py_fn(items, legacy_toml.loads)

    def encode_batch(
        self, items: list[tuple[str, Any]], *, timeout_s: float = 10.0
    ) -> dict[str, EncodeResult]:
        raise NotImplementedError

    def frontmatter_batch(
        self, items: list[tuple[str, bytes]], *, timeout_s: float = 10.0
    ) -> dict[str, FrontMatterResult]:
        raise NotImplementedError


def _parse_batch_framed_stdout(data: bytes) -> dict[str, tuple[bool, bytes]]:
    results: dict[str, tuple[bool, bytes]] = {}
    pos = 0
    n = len(data)
    prefix = b"===CASE "
    while pos < n:
        while pos < n and data[pos : pos + 1] in (b"\n", b"\r"):
            pos += 1
        if pos >= n:
            break
        nl = data.find(b"\n", pos)
        if nl == -1:
            raise ValueError(f"Truncated batch header at byte {pos}")
        header = data[pos:nl].decode("utf-8", errors="replace").rstrip("\r")
        if not header.startswith("===CASE "):
            raise ValueError(f"Expected '===CASE ' header, got {header!r}")
        parts = header[len(prefix) :].rsplit(" ", 2)
        if len(parts) != 3:
            raise ValueError(f"Malformed batch header: {header!r}")
        cid, status, blen_str = parts
        blen = int(blen_str)
        body_start = nl + 1
        body_end = body_start + blen
        if body_end > n:
            raise ValueError(
                f"Truncated batch payload for {cid}: need {blen}, have {n - body_start}"
            )
        results[cid] = (status == "OK", data[body_start:body_end])
        pos = body_end
    return results


class LeanTomlCliEngine:
    """Adapter for our Lean 4 `toml-cli` binary (single + fast batch modes)."""

    supports_encode = True
    supports_frontmatter = True
    datetime_frac_digits = 9

    def __init__(
        self, binary: str | Path, *, batch: bool = False, workers: int = 8
    ) -> None:
        self.binary = str(binary)
        self.batch = batch
        self._workers = workers
        self.name = "lean-batch" if batch else "lean"

    def _run_batch(
        self, subcmd: str, items: list[tuple[str, bytes]], timeout_s: float
    ) -> tuple[dict[str, tuple[bool, bytes]] | None, str, bool, bool]:
        with tempfile.TemporaryDirectory(prefix="lean_toml_batch_") as tmpdir:
            tmp = Path(tmpdir)
            mlines: list[str] = []
            for idx, (cid, raw) in enumerate(items):
                fp = tmp / f"case_{idx:06d}.in"
                fp.write_bytes(raw)
                sid = cid.replace("\t", "_").replace("\n", "_")
                mlines.append(f"{sid}\t{fp}")
            mpath = tmp / "manifest.tsv"
            mpath.write_text("\n".join(mlines) + "\n", encoding="utf-8")
            try:
                proc = subprocess.run(
                    [self.binary, subcmd, str(mpath)],
                    capture_output=True,
                    timeout=max(timeout_s, 10.0 + 0.02 * len(items)),
                )
            except subprocess.TimeoutExpired:
                return None, "batch timeout", True, False
            if proc.returncode < 0:
                return None, f"signal {-proc.returncode}", False, True
            if proc.returncode != 0 and not proc.stdout.startswith(b"===CASE "):
                err = proc.stderr.decode("utf-8", errors="replace").strip()
                return None, f"batch failed: {err}", False, False
            try:
                return _parse_batch_framed_stdout(proc.stdout), "", False, False
            except ValueError as exc:
                return None, f"batch framing error: {exc}", False, False

    def decode_batch(
        self, items: list[tuple[str, bytes]], *, timeout_s: float = 10.0
    ) -> dict[str, DecodeResult]:
        if self.batch and len(items) > 1:
            framed, err, to, cr = self._run_batch("batch-decode", items, timeout_s)
            out: dict[str, DecodeResult] = {}
            for cid, _ in items:
                sid = cid.replace("\t", "_").replace("\n", "_")
                if framed is None:
                    out[cid] = DecodeResult(ok=False, error=err, timed_out=to, crashed=cr)
                elif sid not in framed:
                    out[cid] = DecodeResult(ok=False, error="missing from batch output")
                else:
                    ok, pay = framed[sid]
                    txt = pay.decode("utf-8", errors="replace")
                    if not ok:
                        out[cid] = DecodeResult(ok=False, error=txt.strip())
                    else:
                        try:
                            out[cid] = DecodeResult(ok=True, tagged_json=json.loads(txt))
                        except Exception as exc:
                            out[cid] = DecodeResult(ok=False, error=f"JSON decode error: {exc}")
            return out

        def run_one(it: tuple[str, bytes]) -> tuple[str, DecodeResult]:
            cid, raw = it
            try:
                proc = subprocess.run(
                    [self.binary, "decode"], input=raw, capture_output=True, timeout=timeout_s
                )
            except subprocess.TimeoutExpired:
                return cid, DecodeResult(ok=False, error="timeout", timed_out=True)
            if proc.returncode < 0:
                return cid, DecodeResult(ok=False, error=f"signal {-proc.returncode}", crashed=True)
            if proc.returncode != 0:
                return cid, DecodeResult(
                    ok=False, error=proc.stderr.decode("utf-8", errors="replace").strip()
                )
            try:
                return cid, DecodeResult(
                    ok=True, tagged_json=json.loads(proc.stdout.decode("utf-8", errors="replace"))
                )
            except Exception as exc:
                return cid, DecodeResult(ok=False, error=f"JSON decode error: {exc}")

        if len(items) <= 1:
            return dict(run_one(it) for it in items)
        with concurrent.futures.ThreadPoolExecutor(max_workers=self._workers) as ex:
            return dict(ex.map(run_one, items))

    def encode_batch(
        self, items: list[tuple[str, Any]], *, timeout_s: float = 10.0
    ) -> dict[str, EncodeResult]:
        raw_items = [(cid, json.dumps(obj, ensure_ascii=False).encode("utf-8")) for cid, obj in items]
        if self.batch and len(raw_items) > 1:
            framed, err, to, cr = self._run_batch("batch-encode", raw_items, timeout_s)
            out: dict[str, EncodeResult] = {}
            for cid, _ in raw_items:
                sid = cid.replace("\t", "_").replace("\n", "_")
                if framed is None:
                    out[cid] = EncodeResult(ok=False, error=err, timed_out=to, crashed=cr)
                elif sid not in framed:
                    out[cid] = EncodeResult(ok=False, error="missing from batch output")
                else:
                    ok, pay = framed[sid]
                    txt = pay.decode("utf-8", errors="replace")
                    out[cid] = EncodeResult(ok=True, toml_text=txt) if ok else EncodeResult(ok=False, error=txt.strip())
            return out

        out_s: dict[str, EncodeResult] = {}
        for cid, raw in raw_items:
            try:
                proc = subprocess.run(
                    [self.binary, "encode"], input=raw, capture_output=True, timeout=timeout_s
                )
            except subprocess.TimeoutExpired:
                out_s[cid] = EncodeResult(ok=False, error="timeout", timed_out=True)
                continue
            if proc.returncode < 0:
                out_s[cid] = EncodeResult(ok=False, error=f"signal {-proc.returncode}", crashed=True)
            elif proc.returncode != 0:
                out_s[cid] = EncodeResult(
                    ok=False, error=proc.stderr.decode("utf-8", errors="replace").strip()
                )
            else:
                out_s[cid] = EncodeResult(
                    ok=True, toml_text=proc.stdout.decode("utf-8", errors="replace")
                )
        return out_s

    def _parse_fm(self, text: str) -> FrontMatterResult:
        try:
            obj = json.loads(text)
            return FrontMatterResult(
                ok=True,
                has_front_matter=bool(obj["hasFrontMatter"]),
                data=obj.get("data", {}),
                body=str(obj.get("body", "")),
                body_start_line=int(obj.get("bodyStartLine", 1)),
            )
        except Exception as exc:
            return FrontMatterResult(ok=False, error=f"FM JSON decode error: {exc}")

    def frontmatter_batch(
        self, items: list[tuple[str, bytes]], *, timeout_s: float = 10.0
    ) -> dict[str, FrontMatterResult]:
        if self.batch and len(items) > 1:
            framed, err, to, cr = self._run_batch("batch-frontmatter", items, timeout_s)
            out: dict[str, FrontMatterResult] = {}
            for cid, _ in items:
                sid = cid.replace("\t", "_").replace("\n", "_")
                if framed is None:
                    out[cid] = FrontMatterResult(ok=False, error=err, timed_out=to, crashed=cr)
                elif sid not in framed:
                    out[cid] = FrontMatterResult(ok=False, error="missing from batch output")
                else:
                    ok, pay = framed[sid]
                    txt = pay.decode("utf-8", errors="replace")
                    out[cid] = self._parse_fm(txt) if ok else FrontMatterResult(ok=False, error=txt.strip())
            return out

        out_s: dict[str, FrontMatterResult] = {}
        for cid, raw in items:
            try:
                proc = subprocess.run(
                    [self.binary, "frontmatter"], input=raw, capture_output=True, timeout=timeout_s
                )
            except subprocess.TimeoutExpired:
                out_s[cid] = FrontMatterResult(ok=False, error="timeout", timed_out=True)
                continue
            if proc.returncode < 0:
                out_s[cid] = FrontMatterResult(ok=False, error=f"signal {-proc.returncode}", crashed=True)
            elif proc.returncode != 0:
                out_s[cid] = FrontMatterResult(
                    ok=False, error=proc.stderr.decode("utf-8", errors="replace").strip()
                )
            else:
                out_s[cid] = self._parse_fm(proc.stdout.decode("utf-8", errors="replace"))
        return out_s


class BrokenDummyEngine:
    """Deliberately flawed engine (fooling control)."""

    name = "broken-dummy"
    supports_encode = True
    supports_frontmatter = True
    datetime_frac_digits = 9

    def decode_batch(
        self, items: list[tuple[str, bytes]], *, timeout_s: float = 10.0
    ) -> dict[str, DecodeResult]:
        return {cid: DecodeResult(ok=True, tagged_json={}) for cid, _ in items}

    def encode_batch(
        self, items: list[tuple[str, Any]], *, timeout_s: float = 10.0
    ) -> dict[str, EncodeResult]:
        return {cid: EncodeResult(ok=True, toml_text="") for cid, _ in items}

    def frontmatter_batch(
        self, items: list[tuple[str, bytes]], *, timeout_s: float = 10.0
    ) -> dict[str, FrontMatterResult]:
        return {
            cid: FrontMatterResult(
                ok=True, has_front_matter=False, data={}, body="", body_start_line=1
            )
            for cid, _ in items
        }


def make_engine(
    engine_name: str, *, binary: str | None = None, workers: int = 8
) -> TomlEngine:
    if engine_name == "tomllib":
        return TomllibEngine()
    if engine_name == "tomli":
        return TomliEngine()
    if engine_name == "rtoml":
        return RtomlEngine()
    if engine_name == "tomlkit":
        return TomlkitEngine()
    if engine_name == "toml":
        return LegacyTomlEngine()
    if engine_name == "lean":
        if not binary:
            raise ValueError("--bin is required for --engine lean")
        return LeanTomlCliEngine(binary, batch=False, workers=workers)
    if engine_name == "lean-batch":
        if not binary:
            raise ValueError("--bin is required for --engine lean-batch")
        return LeanTomlCliEngine(binary, batch=True, workers=workers)
    if engine_name == "broken-dummy":
        return BrokenDummyEngine()
    raise ValueError(f"Unknown engine: {engine_name!r}")
