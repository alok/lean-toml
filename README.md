# `lean-toml` (`@alok/toml`)

A **zero-dependency, 100% spec-conformant TOML 1.0.0 parser, serializer, and Hugo/Zola `+++` Markdown front matter library** for Lean 4 (`v4.36.0`).

- **100.00% BurntSushi `toml-test` v2.2.0 conformance (`files-toml-1.0.0`):** passes **679 / 679** Accept/Reject cases (**205 / 205** valid, **474 / 474** invalid), **205 / 205** exact BurntSushi Tagged JSON outputs, **205 / 205** `batch-encode` → `tomllib` serializer parity, and **205 / 205** end-to-end `parse → emit → parse` round-trips at full 9-digit nanosecond precision.
- **Zero dependencies, 100% total & computable:** built strictly on Lean 4 `Init`, `Std`, and `Lean.Data.Json` — zero external Lake packages, **0 `sorry`, 0 `noncomputable`, 0 `partial`, 0 `unsafe`, 0 custom axioms**, and **0 warnings** under `-DwarningAsError=true` across all 12 Lean modules (4,068 LOC).
- **Fast & DoS-hardened by default:** **32.5 MiB/s** on wide tables (`wide-table-10k` in 4.6 ms) and **8.5–10.9 MiB/s** on realistic multi-type configs and arrays of tables via zero-copy `String.Pos.Raw` scanning, Perceus refcount-1 slot-swap updates, and O(1) `Std.HashMap` table indexing. Passes **10 / 10 SAFE** on the TOML DoS stress suite plus **5 × 200,000-digit** BigNat int/hex/float torture inputs in **27 ms total**.
- **Exact IEEE-754 & RFC 3339 semantics:** built-in Burger–Dybvig **Dragon4** shortest-decimal float formatter (`-0.0`, `5e-324`, `1.7976931348623157e+308`, `inf`, `-inf`, `nan`), mathematically bit-exact 800-significant-digit + sticky binary64 rounding, and full calendar/leap-year-validated `OffsetDateTime`, `LocalDateTime`, `LocalDate`, and `LocalTime` (with nanosecond precision).
- **Batteries-included API:** typed `ToToml` / `FromToml` decoding (`reqField`, `optField`, `optFieldD`) with dotted-path caret diagnostics (`TomlError.pretty`), round-tripping TOML 1.0.0 serializer (`Toml.emit`), first-class Hugo/Zola **`+++` Markdown front matter** (`Toml.FrontMatter`) with verbatim body preservation and `+1` error line shifting, and the `toml-cli` binary (single + fast batch modes).

---

## Installation

Add `toml` to your Lake configuration (Lean `v4.36.0`):

### `lakefile.toml`

```toml
[[require]]
name = "toml"
scope = "alok"
rev = "v0.1.0"
```

### `lakefile.lean`

```lean
require "alok" / "toml" @ git "v0.1.0"
```

Then import `Toml`:

```lean
import Toml
```

---

## Quickstart

Every snippet below is compile-verified against Lean `v4.36.0` with `-DwarningAsError=true`.

### 1. Parse TOML 1.0.0 & Inspect Values

```lean
import Toml

def exampleParse : IO Unit := do
  let src :=
    "title = \"lean-toml\"\n" ++
    "release = 2026-11-27T17:30:00Z\n" ++
    "\n" ++
    "[server]\n" ++
    "host = \"127.0.0.1\"\n" ++
    "ports = [8080, 8443]\n" ++
    "tls = { enabled = true, min_version = \"1.3\" }\n"
  match Toml.parse src with
  | .ok doc =>
    IO.println s!"title   = {doc.get? "title" >>= Toml.Value.asStr?}"
    IO.println s!"release = {doc.get? "release" >>= Toml.Value.asOffsetDateTime?}"
    IO.println s!"host    = {doc.getPath? ["server", "host"] >>= Toml.Value.asStr?}"
    IO.println s!"tls     = {doc.getPath? ["server", "tls", "enabled"] >>= Toml.Value.asBool?}"
  | .error err =>
    IO.eprintln (err.pretty (some src) (some "config.toml"))
```

### 2. Typed Decoding (`FromToml` / `ToToml`) & Caret Diagnostics

Decode TOML tables directly into Lean structures with path-aware errors (e.g. `at 'database.ports.[1]'`) and source-caret snippets:

```lean
import Toml

structure ServerConfig where
  host : String
  ports : Array Nat
  debug : Bool
  deriving Repr

instance : Toml.FromToml ServerConfig where
  fromToml v := do
    let host ← Toml.reqField v "host"
    let ports ← Toml.reqField v "ports"
    let debug ← Toml.optFieldD v "debug" false
    return { host, ports, debug }

def exampleTypedDecode : IO Unit := do
  let src :=
    "host = \"0.0.0.0\"\n" ++
    "ports = [80, 443]\n"
  match Toml.parseAs (α := ServerConfig) src with
  | .ok cfg => IO.println s!"config = {repr cfg}"
  | .error err => IO.eprintln (err.pretty (some src) (some "server.toml"))
```

### 3. Hugo / Zola `+++` Markdown Front Matter (`Toml.FrontMatter`)

Split and decode `+++`-delimited TOML front matter while preserving the Markdown body bytes/line endings verbatim and shifting any TOML parse error line numbers by `+1` to match the `.md` file:

```lean
import Toml

structure PostMeta where
  title : String
  date : Toml.LocalDate
  tags : Array String
  draft : Bool
  deriving Repr

instance : Toml.FromToml PostMeta where
  fromToml v := do
    let title ← Toml.reqField v "title"
    let date ← Toml.reqField v "date"
    let tags ← Toml.optFieldD v "tags" #[]
    let draft ← Toml.optFieldD v "draft" false
    return { title, date, tags, draft }

def exampleFrontMatter : IO Unit := do
  let md :=
    "+++\n" ++
    "title = \"Zero-Dependency TOML 1.0.0 in Lean 4\"\n" ++
    "date = 2026-11-27\n" ++
    "tags = [\"lean4\", \"toml\", \"parsers\"]\n" ++
    "+++\n" ++
    "# Hello from Markdown\n\nBody text preserved verbatim.\n"
  match Toml.parseFrontMatterAs (α := PostMeta) md with
  | .ok doc =>
    IO.println s!"meta           = {repr doc.data}"
    IO.println s!"bodyStartLine  = {doc.bodyStartLine}"
    IO.println s!"body           = {doc.body}"
  | .error err =>
    IO.eprintln (err.pretty (some md) (some "post.md"))
```

### 4. Round-Tripping Serialization (`Toml.emit`) & JSON / Tagged JSON Interop

Emit strictly valid TOML 1.0.0 (scalars first, then `[subtables]` and `[[arrays.of.tables]]`), project to plain RFC 8259 JSON, or render BurntSushi `toml-test` tagged JSON:

```lean
import Toml

def exampleEmitAndJson : IO Unit := do
  let pkg : Toml.Value := Toml.Value.mkTable [
    ("name", .str "toml"),
    ("version", .str "0.1.0"),
    ("keywords", .array #[.str "toml", .str "lean4"]),
    ("leanOptions", Toml.Value.mkTable [("autoImplicit", .bool false)]),
    ("lean_lib", .array #[Toml.Value.mkTable [("name", .str "Toml")]])
  ]
  match Toml.emit pkg { sortKeys := true, inlineSimpleTables := false } with
  | .ok tomlText =>
    IO.println tomlText
    IO.println s!"plain JSON  = {pkg.toJson.compress}"
    IO.println s!"tagged JSON = {pkg.toTaggedJsonString}"
  | .error err =>
    IO.eprintln (toString err)
```

### 5. Hardening Untrusted Input (`ParseBytes`, `ParseLimits`, & `ParseOptions`)

Use `Toml.parseBytes` on raw bytes to enforce strict UTF-8 decoding (rejecting lone surrogates, invalid sequences, and UTF-16/UTF-32 BOMs), strict `ParseLimits` budgets, optional UTF-8 BOM handling, and signed 64-bit integer range checks:

```lean
import Toml

def exampleHardened (raw : ByteArray) : IO Unit := do
  let opts : Toml.ParseOptions := {
    checkInt64Range := true
    allowUtf8Bom := false
    limits := Toml.ParseLimits.strict
  }
  match Toml.parseBytes raw opts with
  | .ok val => IO.println s!"parsed {val.typeName}"
  | .error err =>
    -- `err.kind` cleanly separates `.utf8`, `.syntax`, `.redefinition`, `.range`, and `.limit`
    IO.eprintln s!"[{err.kind.label}] {err}"
```

---

## Architecture & Module Map

```mermaid
flowchart TD
    Error["Toml.Error (Pos, Span, TomlError, ParseLimits, ParseOptions)"]
    Value["Toml.Value (FloatFmt Dragon4, RFC 3339 Temporals, Value, ToToml/FromToml, Tagged JSON)"]
    Cursor["Toml.Parser.Cursor (Zero-copy UTF-8 scanner, strings, keys)"]
    Scalar["Toml.Parser.Scalar (Bools, radices, floats + BigNat guard, temporals)"]
    Tree["Toml.Parser.Tree (Perceus RC-1 provenance-tracked table builder)"]
    Parser["Toml.Parser (Total document, header, array & inline-table parser)"]
    Emit["Toml.Emit (Round-tripping TOML 1.0.0 serializer)"]
    FM["Toml.FrontMatter (Hugo/Zola +++ Markdown splitter & parser)"]
    Facade["Toml (Top-level public API facade)"]
    CLI["Toml.CLI + Main (toml-cli single & UTF-8 framed batch runner)"]
    Test["Test (tomlTest — 154 unit & integration assertions)"]

    Error --> Value
    Error --> Cursor
    Value --> Scalar
    Cursor --> Scalar
    Value --> Tree
    Cursor --> Parser
    Scalar --> Parser
    Tree --> Parser
    Value --> Emit
    Parser --> FM
    Parser --> Facade
    Emit --> Facade
    FM --> Facade
    Facade --> CLI
    CLI --> Test
```

| Module | LOC | Responsibility |
|---|---:|---|
| `Toml/Error.lean` | 174 | `Pos`, `Span`, `ErrorKind`, `TomlError` (`.pretty`, `.withPath`, `.shiftLine`), `ParseLimits` (`.default`/`.strict`/`.permissive`), `ParseOptions` |
| `Toml/Value.lean` | 925 | Exact IEEE-754 **Dragon4** (`FloatFmt`), RFC 3339 temporal types (`TzOffset`, `LocalDate`, `LocalTime`, `LocalDateTime`, `OffsetDateTime`), `Value`, `Table`, `ToToml`/`FromToml`, plain JSON & BurntSushi tagged JSON |
| `Toml/Parser/Cursor.lean` | 647 | Zero-copy `String.Pos.Raw` cursor, single-pass control-char & bare-`\r` validation, CRLF normalization, UTF-8/16/32 BOM handling, all 4 TOML string types, bare/quoted/dotted key scanner |
| `Toml/Parser/Scalar.lean` | 340 | Booleans, `±inf`/`±nan`, `0x`/`0o`/`0b` radices, RFC 3339 single-space & `T`/`t` temporals, decimal ints/floats with `-0.0` preservation & O(N) BigNat DoS hardening |
| `Toml/Parser/Tree.lean` | 357 | Perceus RC-1 `.dummy` slot-swap table AST with `Std.HashMap` indexing and exact TOML 1.0.0 table/AoT/inline-table/dotted-key provenance tracking |
| `Toml/Parser.lean` | 267 | Total lexicographic `(depthFuel, elemFuel)` parser implementing `parse`, `parseTable`, `parseBytes`, `parseTableBytes` |
| `Toml/Emit.lean` | 260 | Round-tripping TOML 1.0.0 serializer (`EmitOptions`, `formatKey`, `formatKeyPath`, `formatString`, `emitInlineValue`, `emitTable`, `emit`) |
| `Toml/FrontMatter.lean` | 192 | Hugo/Zola `+++` Markdown front matter splitter (`split`) & parser (`parse`, `parseBytes`, `parseAs`) with verbatim body preservation and `+1` error line shift |
| `Toml.lean` | 53 | Top-level public facade re-exporting core APIs |
| `Toml/CLI.lean` + `Main.lean` | 278 | `toml-cli` binary: 7 single-input subcommands + 5 fast UTF-8 byte-length framed `batch-*` commands |
| `Test.lean` | 575 | `tomlTest` Lean test driver (**154 assertions**) |

---

## CLI (`toml-cli`)

Build and run the native binary with `lake build toml-cli`:

```bash
# Single-input commands (reads [file] or raw bytes from stdin)
.lake/build/bin/toml-cli decode config.toml       # TOML 1.0.0 -> BurntSushi tagged JSON (alias: --decode)
.lake/build/bin/toml-cli encode tagged.json       # BurntSushi tagged JSON -> TOML 1.0.0 (alias: --encode)
.lake/build/bin/toml-cli frontmatter post.md      # +++ Markdown front matter -> JSON {hasFrontMatter, data, body, bodyStartLine}
.lake/build/bin/toml-cli json config.toml         # TOML 1.0.0 -> plain RFC 8259 JSON
.lake/build/bin/toml-cli emit config.toml         # Parse TOML 1.0.0 and re-emit formatted TOML 1.0.0
.lake/build/bin/toml-cli parse config.toml        # Parse TOML 1.0.0 and print Lean Value repr
.lake/build/bin/toml-cli validate config.toml     # Validate TOML 1.0.0 (exit 0/1)

# Fast batch commands (<id>\t<filepath> TSV manifest -> ===CASE <id> OK|ERR <utf8_byte_len>\n<bytes>\n)
.lake/build/bin/toml-cli batch-decode manifest.tsv
.lake/build/bin/toml-cli batch-encode manifest.tsv
.lake/build/bin/toml-cli batch-frontmatter manifest.tsv
.lake/build/bin/toml-cli batch-validate manifest.tsv
.lake/build/bin/toml-cli batch-roundtrip manifest.tsv
```

---

## Verification & Conformance

All numbers below were measured directly on `main` (`d8d9998`, Lean `v4.36.0`, native `.lake/build/bin/toml-cli`):

| Suite / Benchmark | Result | Details |
|---|---:|---|
| **BurntSushi `toml-test` v2.2.0 (`files-toml-1.0.0`)** | **679 / 679 (100.00%)** | `205 / 205` valid + `474 / 474` invalid (`0.155s` in `lean-batch`) |
| **BurntSushi Tagged JSON Decoder Parity** | **205 / 205 (100.00%)** | Exact value, tag, IEEE-754 float, and 9-digit temporal match |
| **BurntSushi Encoder Parity (`batch-encode` → `tomllib`)** | **205 / 205 (100.00%)** | `820 / 820` across all 4 `EmitOptions` combinations |
| **End-to-End `batch-roundtrip` (`parse → emit → parse`)** | **213 / 213 (100.00%)** | `205 / 205` valid `toml-test` + `8 / 8` real-world TOMLs |
| **Real-World TOML Corpus (vs Python 3.13 `tomllib`)** | **8 / 8 (100.00%)** | Real `lakefile.toml`, `pyproject.toml`, Cargo workspace, Hugo/Zola configs (`0.022s`) |
| **Hugo/Zola `+++` Front Matter Differential** | **18 / 18 (100.00%)** | `4 / 4` curated fixtures + `14 / 14` synthetic edge cases (`0.023s`) |
| **Differential Fuzzing vs Python 3.13 `tomllib`** | **0 discrepancies** | `2,000` integrated (`seed=42`, 2,964 inputs/s) + `8,000` unseen seeds (`2027`, `9999`, `314159`), 0 crashes/hangs |
| **DoS & Security Stress Suite (`diff_fuzz.py --dos`)** | **10 / 10 SAFE** | 19.7–34.2 ms/case (`500`-deep arrays/inline-tables/dotted keys, 10k-key table, 256 KB string, UTF-8/surrogate/NUL/ctrl/escape) + 5 × 200k-digit BigNat stress in `27 ms` |
| **Lean Test Driver (`lake test`)** | **154 / 154 passed** | Covers Error, Value, Dragon4, temporals, `ToToml`/`FromToml`, Parser, TOML 1.1 rejections, Emit, FrontMatter, DoS, CLI |
| **Throughput (`leanc -O2` native)** | **8.5–32.5 MiB/s** | `wide-table-10k`: **32.5 MiB/s** (4.6 ms); `aot-2000`: **10.9 MiB/s** (13.5 ms); 660 KB 3,000-table mixed config: **8.5 MiB/s** (74 ms) |
| **Build, Warnings & Purity** | **100% clean** | 0 `sorry`, 0 `noncomputable`, 0 `partial`, 0 `unsafe`, 0 custom axioms (`[propext, Classical.choice, Quot.sound]`), 0 warnings under `-DwarningAsError=true` across all 12 files |

### Reproducing Locally

```bash
# Build library, CLI, and run Lean unit/integration suite (154 assertions)
lake build Toml toml-cli tomlTest && lake test

# Fetch official BurntSushi toml-test v2.2.0 corpus + real-world configs into test-data/
cd tools && uv run fetch_corpus.py

# Run full BurntSushi decode + encode + real-world suite
uv run suite_runner.py --engine lean-batch --bin ../.lake/build/bin/toml-cli --check-encode --check-real-world

# Run +++ Markdown front matter differential suite
uv run frontmatter_test.py --target lean-batch --bin ../.lake/build/bin/toml-cli

# Run grammar-guided + mutational differential fuzzer & 10-case DoS suite
uv run diff_fuzz.py --target lean-batch --bin ../.lake/build/bin/toml-cli --count 2000 --dos --no-save
```

---

## Deep Dive & Documentation

- **[`docs/BUILD_GUIDE.md`](docs/BUILD_GUIDE.md)** — Engineering deep dive into TOML 1.0.0 vs 1.1.0 traps, total zero-`partial` termination, the provenance-tracked Perceus RC-1 table builder, 800-significant-digit BigNat binary64 rounding, Dragon4 formatting, `+++` front matter, and the differential verification harness.
- **[`docs/SPEC.md`](docs/SPEC.md)** — Frozen architecture and module-boundary specification.

## License

Apache License 2.0 — see [`LICENSE`](LICENSE).
