# `lean-toml` (`@alok/toml`) — Architecture & Frozen Interface Specification

> **Status:** Frozen contract for parallel implementation (`toml-parser`, `toml-api`, `oracle`).
> **Target Toolchain:** `leanprover/lean4:v4.36.0`.
> **Dependencies:** **Zero** external Lake packages (`Init`, `Std`, and `Lean.Data.Json` from stdlib only).
> **License:** `Apache-2.0` (canonical SPDX text in root `LICENSE`).
> **Rules:** All production Lean definitions MUST be computable (`noncomputable` forbidden), `sorry`-free, `partial`-free, `unsafe`-free, custom-axiom-free, and safe against untrusted TOML (500-deep nested arrays/inline-tables, 100k dotted keys, huge strings, invalid UTF-8 / control characters / lone surrogates).

---

## 1. Package Configuration & Reservoir Metadata

### 1.1 `lean-toolchain`

```text
leanprover/lean4:v4.36.0
```

### 1.2 `lakefile.toml`

```toml
name = "toml"
version = "0.1.0"
description = "Zero-dependency TOML 1.0.0 parser, serializer, and Markdown +++ front matter library for Lean 4"
keywords = ["toml", "parser", "config", "frontmatter", "serialization"]
license = "Apache-2.0"
licenseFiles = ["LICENSE"]
readmeFile = "README.md"
reservoir = true
defaultTargets = ["Toml"]
testDriver = "tomlTest"

[leanOptions]
autoImplicit = false

[[lean_lib]]
name = "Toml"

[[lean_exe]]
name = "toml-cli"
root = "Main"

[[lean_exe]]
name = "tomlTest"
root = "Test"
```

---

## 2. Module DAG & Parallel Worker Ownership

Every module has **exactly one owner** for zero file/merge conflicts during parallel work:

```text
                       Toml/Error.lean     (Layer 0 — frozen foundation)
                              │
                       Toml/Value.lean     (Layer 0 — frozen foundation)
                      ╱               ╲
        ┌────────────┘                 └──────────────────┐
        ▼                                                 ▼
Toml/Parser.lean      [toml-parser]               Toml/Emit.lean         [toml-api]
(+ Toml/Parser/*.lean)                                    │
        │                                                 ▼
        ├────────────────────────────────────────► Toml/FrontMatter.lean [toml-api]
        │                                                 │
        └────────────────────┬────────────────────────────┘
                             ▼
                         Toml.lean         [toml-api]
                             │
                             ▼
                Toml/CLI.lean + Main.lean  [toml-api]
                             │
                             ▼
                         Test.lean         [toml-api]
```

### Strict Ownership Boundaries

- **Layer 0 (`Toml/Error.lean`, `Toml/Value.lean`, frozen stub `Toml/Parser.lean`, `docs/SPEC.md`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `LICENSE`):** Frozen on `main`.
- **`toml-parser` owns ONLY:** `Toml/Parser.lean` (and optional `Toml/Parser/*.lean`).
- **`toml-api` owns ONLY:** `Toml/Emit.lean`, `Toml/FrontMatter.lean`, `Toml.lean`, `Toml/CLI.lean`, `Main.lean`, `Test.lean`.
- **`oracle` owns ONLY:** `tools/`, `test-data/`, `.gitignore`.

---

## 3. Layer 0: `Toml/Error.lean` (Frozen Contract)

Imports: none (`Init` only).

- `Pos`: 1-based `line`, 1-based `col` (Unicode scalar values), 0-based `offset` (UTF-8 bytes); `ToString Pos` renders `"{line}:{col}"`.
- `Span`: half-open `[start, stop)`.
- `ErrorKind`: `.utf8 | .syntax | .redefinition | .range | .limit | .decode | .serialize` with `.label`.
- `TomlError`: `{ kind, message, pos, span, path }` with:
  - `TomlError.mkAt`, `TomlError.mkSpan`
  - `TomlError.withPath`, `TomlError.formatPath` (`.`-joined)
  - `TomlError.shiftLine (delta : Nat)` (shifts `pos.line` and `span` lines for `+++` Markdown front matter)
  - `TomlError.pretty (source? := none) (fileName? := none)` (caret snippet)
- `ParseLimits`: `maxInputBytes` (16 MiB), `maxDepth` (128), `maxNodes` (250,000), `maxStringBytes` (4 MiB), `maxKeyBytes` (4096), with `.default`, `.strict`, `.permissive`.
- `ParseOptions`: `checkInt64Range := true`, `allowUtf8Bom := false`, `limits := {}`.

---

## 4. Layer 0: `Toml/Value.lean` (Frozen Contract)

Imports: `Lean.Data.Json`, `Toml.Error`.

- **Exact IEEE-754 Dragon4 (`Toml.FloatFmt`):**
  - `posInf`, `negInf`, `nan`, `negZero`, `isNegZero`
  - `toDecimalParts`, `formatFinite`, `formatForToml`, `toJsonNumber`, `parseFloat?`
- **Calendar & Temporal Types (TOML 1.0.0 / RFC 3339):**
  - `isLeapYear`, `daysInMonth`
  - `TzOffset` (`.utc` → `Z`, `.offset minutes` → `±HH:MM`, `.negZero` → `-00:00`) with `.isValid`, `.toIsoString`, `.parse?`
  - `LocalDate` (`year`, `month`, `day`) with `.isValid`, `.toIsoString`, `.parse?`
  - `LocalTime` (`hour`, `minute`, `second`, `nanosecond`) with `.isValid`, `.toIsoString`, `.parse?` (truncates fractional precision beyond 9 digits per TOML 1.0.0)
  - `LocalDateTime` (`date`, `time`) with `.isValid`, `.toIsoString`, `.parse?` (accepts `T`/`t`/` ` separator)
  - `OffsetDateTime` (`date`, `time`, `offset`) with `.isValid`, `.toIsoString`, `.parse?`
- **Value & Table:**
  - `Value`: `.str | .int | .float | .bool | .offsetDateTime | .localDateTime | .localDate | .localTime | .array | .table`
  - `abbrev Table := Array (String × Value)`
  - Total, `sorry`-free `BEq Value` (`NaN == NaN` is `true`; order-independent table comparison).
  - Lookup/accessors: `Table.get?`, `Table.set`, `Table.contains`, `Table.keys`; `Value.get?`, `Value.getPath?`, `Value.getIdx?`, `Value.asStr?`, `Value.asInt?`, etc.
- **`ToToml` / `FromToml` Typeclasses:**
  - `toToml`, `fromToml`, `withDecodePath`, `reqField`, `optField`, `optFieldD`
  - Built-in instances for `Value`, `String`, `Int`, `Nat`, `Int64`, `Bool`, `Float`, `OffsetDateTime`, `LocalDateTime`, `LocalDate`, `LocalTime`, `Array α`, `List α`.
- **JSON & BurntSushi `toml-test` Tagged JSON Interop:**
  - Plain JSON: `Value.toJson`, `Value.fromJson` (rejects JSON `null`).
  - BurntSushi `toml-test` tagged JSON:
    - `Value.toTaggedJson`, `Value.toTaggedJsonString`
    - `Value.fromTaggedJson`, `Value.fromTaggedJsonString`
    - Exact tag table:
      - `.str s` ↔ `{"type": "string", "value": s}`
      - `.int n` ↔ `{"type": "integer", "value": toString n}`
      - `.float f` ↔ `{"type": "float", "value": FloatFmt.formatForToml f}` (`"inf"`, `"-inf"`, `"nan"`, or exact decimal)
      - `.bool b` ↔ `{"type": "bool", "value": "true" | "false"}`
      - `.offsetDateTime dt` ↔ `{"type": "datetime", "value": dt.toIsoString}`
      - `.localDateTime dt` ↔ `{"type": "datetime-local", "value": dt.toIsoString}`
      - `.localDate d` ↔ `{"type": "date-local", "value": d.toIsoString}`
      - `.localTime t` ↔ `{"type": "time-local", "value": t.toIsoString}`
      - `.array xs` ↔ JSON array `[...]`
      - `.table es` ↔ JSON object `{...}`

---

## 5. Layer 1A: `Toml/Parser.lean` (Owned by `toml-parser`)

### 5.1 Frozen Public Entry Points

```lean
namespace Toml.Parser

def parse (input : String) (opts : ParseOptions := {}) : Except TomlError Value
def parseTable (input : String) (opts : ParseOptions := {}) : Except TomlError Table
def parseBytes (bytes : ByteArray) (opts : ParseOptions := {}) : Except TomlError Value
def parseTableBytes (bytes : ByteArray) (opts : ParseOptions := {}) : Except TomlError Table

end Toml.Parser
```

### 5.2 TOML 1.0.0 Conformance Requirements (Target: 100% on BurntSushi `toml-test` v1.0.0)

1. **Encoding & Whitespace / Control Chars:**
   - Strict UTF-8 validation in `parseBytes` (reject invalid UTF-8, UTF-16/32 BOMs, lone surrogates; reject UTF-8 BOM unless `opts.allowUtf8Bom = true`).
   - Whitespace `ws` is ONLY space (`0x20`) and tab (`0x09`) — NEVER vertical tab, form feed, or NBSP!
   - Newline is LF (`0x0A`) or CRLF (`0x0D 0x0A`) — reject bare CR (`0x0D` not followed by `0x0A`) everywhere (including inside comments and strings)!
   - Reject illegal control chars (`0x00..0x08`, `0x0A..0x1F` where disallowed, `0x7F` DEL) in comments, basic strings, literal strings, and multiline strings per TOML 1.0.0 ABNF.
2. **Keys:**
   - Bare keys: `[A-Za-z0-9_-]+` (ASCII only!).
   - Quoted keys: basic string `"..."` or literal string `'...'` (single-line only — multiline strings are NEVER valid keys!).
   - Dotted keys: `key (ws? '.' ws? key)*`; empty bare segment forbidden; whitespace allowed around `.`.
3. **Strings:**
   - Basic `"..."`: escapes `\b`, `\t`, `\n`, `\f`, `\r`, `\"`, `\\`, `\uXXXX` (4 hex), `\UXXXXXXXX` (8 hex); reject lone UTF-16 surrogates (`0xD800..0xDFFF`) and `> 0x10FFFF` in `\u`/`\U`!
   - Multiline basic `"""..."""`: trim immediate newline (`\n` or `\r\n`) after opening `"""`; support line-ending backslash `\` followed by `ws* newline (ws | newline)*`; allow up to 2 unescaped `"` inside and up to 2 extra `"` immediately before closing `"""` (i.e. 4 or 5 quotes at end: `""""` / `"""""`!).
   - Literal `'...'`: no escaping, no newline, no control chars except tab.
   - Multiline literal `'''...'''`: trim immediate newline after opening `'''`, allow up to 2 extra `'` immediately before closing `'''` (`''''` / `'''''`).
4. **Integers & Floats:**
   - Decimal: optional `+/-`, no leading zeros (`0` ok, `00`/`+01`/`-01` forbidden!).
   - Hex `0x`, Octal `0o`, Binary `0b`: lowercase prefix only (`0X`/`0O`/`0B` forbidden!), NO leading sign (`+0x1`/`-0x1` forbidden!), leading zeros after prefix ARE allowed (`0x00ff`).
   - Underscores: must be surrounded by valid digits on BOTH sides (`_1`, `1_`, `1__2`, `0x_1`, `1_.2`, `1._2`, `1_e2`, `1e_2` all forbidden!).
   - Signed 64-bit range `[-2^63, 2^63 - 1]` enforced when `opts.checkInt64Range = true` (return `.range`).
   - Floats: decimal with fractional part and/or exponent (`e`/`E`, optional `+/-`, digits required on both sides of `.`), no leading zeros on integer part (`0.5` ok, `00.5` forbidden); `inf`, `+inf`, `-inf`, `nan`, `+nan`, `-nan` (lowercase ONLY — `Inf`, `NaN`, `INF` forbidden!). Preserve `-0.0` sign bit!
5. **Booleans & Date-Times:**
   - `true` / `false` (lowercase only).
   - Offset Date-Time, Local Date-Time, Local Date, Local Time: exact 4-digit year, 2-digit month/day/hour/minute/second, calendar & leap-year validation, `T`/`t`/` ` date-time separator (space ONLY between date and time when parsing datetime!), fractional seconds ≥1 digit (truncated beyond 9 digits), `Z`/`z`/`±HH:MM` (`00..23`, `00..59`), reject `second >= 60` (`range`).
6. **Arrays & Inline Tables:**
   - Arrays `[...]`: heterogeneous types allowed in TOML 1.0.0; multiline, comments, and trailing comma allowed; reject leading/double commas.
   - Inline tables `{...}`: single-line ONLY (no newlines inside `{}` in TOML 1.0.0!), NO trailing comma (`{a = 1,}` forbidden in TOML 1.0.0!), immutable once closed (cannot add keys to an inline table later via `[table]` or dotted keys!).
7. **Tables `[a.b]` & Array of Tables `[[a.b]]` — Exact TOML 1.0.0 Mutability/Redefinition Rules:**
   - Track table provenance (`explicit`, `implicitHeader`, `dottedImplicit`, `inlineTable`, `arrayOfTables`, `staticArray`):
     - Cannot redefine an explicitly defined `[a]` table (`[a]\n[a]`).
     - Cannot redefine a key already defined (`a = 1\na = 2`).
     - Cannot open `[a]` if `a` was already defined via dotted keys (`a.b = 1\n[a]` is forbidden! Wait: `[a.b]\n[a]` IS allowed because `a` was a super-table created implicitly by header `[a.b]`, NOT by dotted key!).
     - Cannot add keys via dotted key into a previously explicitly defined table header (`[a]\nb = 1\n[c]\n` then reopening `a.d = 2` is forbidden; within `[a]`, `b.c = 1\nb.d = 2` IS allowed because `b` is dotted-implicit within the same scope!).
     - Cannot append `[[a]]` to a static array `a = []` or non-array table.
     - Cannot define `[a]` when `a` is an array of tables `[[a]]`.
     - Inline tables are completely sealed (cannot extend via dotted keys inside or outside `{}`).
8. **Security & Performance:**
   - Enforce `limits.maxInputBytes`, `limits.maxDepth`, `limits.maxNodes`, `limits.maxStringBytes`, `limits.maxKeyBytes` returning `ErrorKind.limit`.
   - Zero `partial`, zero `sorry`, zero `noncomputable`, zero `unsafe`.

---

## 6. Layer 1B: `Toml/Emit.lean` & `Toml/FrontMatter.lean` (Owned by `toml-api`)

### 6.1 `Toml/Emit.lean` (Round-Tripping TOML 1.0.0 Serializer)

```lean
namespace Toml

structure EmitOptions where
  indent : Nat := 0
  sortKeys : Bool := false
  inlineSimpleTables : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

namespace Emit

/-- Format a bare or quoted TOML key segment. -/
def formatKey (k : String) : String

/-- Format a dotted TOML key path. -/
def formatKeyPath (path : List String) : String

/-- Escape and quote a TOML basic string (`"..."`). -/
def formatString (s : String) : String

/-- Emit a root `Table` as valid TOML 1.0.0 (scalars & arrays first, then `[subtables]` and `[[arrays.of.tables]]`). -/
def emitTable (t : Table) (opts : EmitOptions := {}) : Except TomlError String

/-- Emit a `Value` as valid TOML 1.0.0 (root MUST be `.table`, else `.serialize` error). -/
def emit (v : Value) (opts : EmitOptions := {}) : Except TomlError String

/-- Emit a single inline TOML value (scalar, array, or inline table). -/
def emitInlineValue (v : Value) (opts : EmitOptions := {}) : Except TomlError String

end Emit
end Toml
```

### 6.2 `Toml/FrontMatter.lean` (`+++` Markdown TOML Front Matter)

Mirrors `lean-yaml`'s `Yaml.FrontMatter` ergonomics and guarantees verbatim body preservation and exact `+1` error line remapping:

```lean
namespace Toml

structure FrontMatterSplit where
  hasFrontMatter : Bool
  rawToml : Option String
  body : String
  /-- 1-based line number in the original file where `body` starts (`1` if no front matter). -/
  bodyStartLine : Nat
  hadBom : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

structure FrontMatterDoc (α : Type u) where
  hasFrontMatter : Bool
  data : α
  body : String
  bodyStartLine : Nat
  rawToml : Option String := none
  deriving Repr, BEq, Inhabited

namespace FrontMatter

/-- Split a Markdown document on opening `+++` (line 1, optional UTF-8 BOM, optional trailing spaces/tabs)
    and closing `+++` line, preserving body bytes & line endings verbatim. -/
def split (input : String) : FrontMatterSplit

/-- Extract and parse `+++` TOML front matter into `FrontMatterDoc Value` (shifting any `TomlError`
    line numbers by `+1` to match the original `.md` file!). If no front matter is present, returns
    `hasFrontMatter := false`, `data := .table #[]`, `body := input`, `bodyStartLine := 1`. -/
def parse (input : String) (opts : ParseOptions := {}) : Except TomlError (FrontMatterDoc Value)

/-- Decode raw UTF-8 bytes and parse `+++` Markdown TOML front matter. -/
def parseBytes (bytes : ByteArray) (opts : ParseOptions := {}) :
    Except TomlError (FrontMatterDoc Value)

/-- Parse `+++` front matter and decode metadata into typed `α` via `FromToml`. -/
def parseAs {α : Type u} [FromToml α] (input : String) (opts : ParseOptions := {}) :
    Except TomlError (FrontMatterDoc α)

end FrontMatter
end Toml
```

---

## 7. Layer 2: `Toml.lean` Facade & `Toml/CLI.lean` + `Main.lean` (Owned by `toml-api`)

### 7.1 `Toml.lean` Top-Level Public API

```lean
namespace Toml

def parse (input : String) (opts : ParseOptions := {}) : Except TomlError Value
def parseTable (input : String) (opts : ParseOptions := {}) : Except TomlError Table
def parseBytes (bytes : ByteArray) (opts : ParseOptions := {}) : Except TomlError Value
def parseTableBytes (bytes : ByteArray) (opts : ParseOptions := {}) : Except TomlError Table
def parseAs {α : Type u} [FromToml α] (input : String) (opts : ParseOptions := {}) :
    Except TomlError α
def emit (v : Value) (opts : EmitOptions := {}) : Except TomlError String
def emitTable (t : Table) (opts : EmitOptions := {}) : Except TomlError String
def parseFrontMatter (input : String) (opts : ParseOptions := {}) :
    Except TomlError (FrontMatterDoc Value)
def parseFrontMatterAs {α : Type u} [FromToml α] (input : String) (opts : ParseOptions := {}) :
    Except TomlError (FrontMatterDoc α)

end Toml
```

### 7.2 `Toml/CLI.lean` & `Main.lean` — Exact Protocol Aligned with `oracle` & BurntSushi `toml-test`

`Main.lean`:
```lean
import Toml.CLI
def main (args : List String) : IO UInt32 := Toml.CLI.main args
```

#### Single-Input Subcommands (read raw bytes from `[file]` or stdin)

| Subcommand | Stdout on Success (Exit `0`) | On Error (Exit `1`) |
|---|---|---|
| `toml-cli decode [file]` | BurntSushi `toml-test` tagged JSON (`Value.toTaggedJsonString v ++ "\n"`) | Formatted `TomlError` to stderr |
| `toml-cli encode [file]` | Emitted TOML 1.0.0 decoded from BurntSushi tagged JSON (`Emit.emit v`) | Formatted `TomlError` to stderr |
| `toml-cli parse [file]` | Pretty-printed `reprStr v ++ "\n"` | Formatted `TomlError` to stderr |
| `toml-cli json [file]` | Plain RFC 8259 JSON (`v.toJson.compress ++ "\n"`) | Formatted `TomlError` to stderr |
| `toml-cli emit [file]` | Parse TOML and re-emit TOML 1.0.0 (`Emit.emit v`) | Formatted `TomlError` to stderr |
| `toml-cli validate [file]` | Empty stdout (exit `0` if valid TOML 1.0.0) | Formatted `TomlError` to stderr |
| `toml-cli frontmatter [file]` | `{"hasFrontMatter":bool,"data":<tagged_json>,"body":str,"bodyStartLine":nat}\n` | Formatted `TomlError` to stderr |

*(Note: `toml-cli` also accepts bare `--decode` / `--encode` aliases for direct `toml-test` binary invocation!)*

#### Fast Batch Subcommands (Exact UTF-8 Byte-Length Framing Matching `tools/oracle.py`)

- `toml-cli batch-decode <manifest.tsv>`
- `toml-cli batch-encode <manifest.tsv>`
- `toml-cli batch-frontmatter <manifest.tsv>`
- `toml-cli batch-validate <manifest.tsv>`
- `toml-cli batch-roundtrip <manifest.tsv>`

**Manifest input format:** UTF-8 lines `<id>\t<filepath>\n` (skip blank lines, strip trailing `\r`).

**Stdout framing format:**
```text
===CASE <id> OK <utf8_byte_len>\n
<exact UTF-8 payload bytes>\n
```
or on failure:
```text
===CASE <id> ERR <utf8_byte_len>\n
<exact UTF-8 error message bytes>\n
```
where `<utf8_byte_len>` is `payloadBytes.size` (`payload.utf8ByteSize`). Batch commands always exit `0` after processing all manifest entries (nonzero only on CLI usage error or unreadable manifest).

---

## 8. Verification & Quality Gates

1. **Zero `sorry` / Zero `noncomputable` / Zero `partial` / Zero `unsafe` / Zero custom axioms / Zero external deps.**
2. **Official BurntSushi `toml-test` v1.0.0 Conformance Suite:**
   - Decoder mode (`batch-decode`): 100% valid + invalid parity against `toml-test` tagged JSON expected outputs + Python `tomllib`.
   - Encoder mode (`batch-encode`): 100% round-trip parity (`tagged JSON → TOML → re-parse → identical tagged JSON`).
3. **Real-World TOML & `+++` Front Matter Corpus:** 100% parity on real `lakefile.toml`, `pyproject.toml`, and Hugo/Zola `+++` Markdown front matter documents.
4. **Differential Fuzzing & DoS Suite:** 2,000+ grammar-guided & mutated TOML documents vs gold-standard oracle + DoS stress suite (500-deep nested arrays/inline-tables, 100k dotted keys, huge strings, invalid UTF-8/control chars/surrogates) with 0 crashes or hangs.
5. **Lean test driver (`lake test`):** Comprehensive `tomlTest` covering `Error`, `Value`, Dragon4 float formatting, temporal validation, BurntSushi tagged JSON, `ToToml`/`FromToml`, `Parser`, `Emit`, `FrontMatter`, and `CLI` batch framing.
