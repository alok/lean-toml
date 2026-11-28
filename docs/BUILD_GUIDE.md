# `lean-toml` (`@alok/toml`) — Engineering & Build Guide

This guide documents the architecture, TOML 1.0.0 specification traps, totality proofs, Perceus memory-reuse engineering, IEEE-754 numeric hardening, and differential verification pipeline behind `lean-toml`.

---

## 1. Design Goals & Non-Negotiable Constraints

`lean-toml` is engineered to be a drop-in, Reservoir-ready TOML 1.0.0 library for Lean 4 (`v4.36.0`) with five hard invariants:

1. **Zero external dependencies:** `lake-manifest.json` contains `"packages": []`. Everything builds strictly on Lean 4's `Init`, `Std` (`Std.Data.HashMap`), and `Lean.Data.Json`.
2. **100% total, computable, and safe:** Zero `sorry`, zero `noncomputable`, zero `partial`, zero `unsafe`, zero custom axioms (`#print axioms` across all 10 top-level functions reports only `[propext, Classical.choice, Quot.sound]`), and zero warnings under `-DwarningAsError=true`.
3. **Strict TOML 1.0.0 conformance:** Targets and achieves **679 / 679 (100.00%)** on the official BurntSushi `toml-test` v2.2.0 `files-toml-1.0.0` suite (both decode and encode) — explicitly rejecting TOML 1.1.0-only extensions.
4. **DoS-hardened for untrusted inputs:** Enforces `ParseLimits` (`maxInputBytes`, `maxDepth`, `maxNodes`, `maxStringBytes`, `maxKeyBytes`), rejects invalid UTF-8 / surrogates / control characters / bare `\r`, and eliminates O(N²) table copying and O(N²) BigNat multiplication attacks.
5. **First-class Lean ergonomics:** Typed `ToToml`/`FromToml` decoding with dotted-path caret diagnostics (`TomlError.pretty`), round-tripping TOML 1.0.0 serialization (`Toml.Emit`), and Hugo/Zola `+++` Markdown front matter (`Toml.FrontMatter`).

---

## 2. Repository Layout & Module Architecture

```text
lean-toml/
├── lakefile.toml                # Reservoir package metadata (@alok/toml v0.1.0, autoImplicit = false)
├── lean-toolchain               # leanprover/lean4:v4.36.0
├── Toml.lean                    # Top-level facade (53 LOC)
├── Main.lean                    # toml-cli entrypoint (8 LOC)
├── Test.lean                    # tomlTest suite — 154 assertions (575 LOC)
├── Toml/
│   ├── Error.lean               # Pos, Span, ErrorKind, TomlError, ParseLimits, ParseOptions (174 LOC)
│   ├── Value.lean               # Dragon4 FloatFmt, RFC 3339 temporals, Value, FromToml/ToToml, Tagged JSON (925 LOC)
│   ├── Parser.lean              # Total document, header, array & inline-table parser (267 LOC)
│   ├── Parser/
│   │   ├── Cursor.lean          # Zero-copy UTF-8 cursor, validation, 4 string types, key scanner (647 LOC)
│   │   ├── Scalar.lean          # Booleans, radices, floats + BigNat guard, RFC 3339 temporals (340 LOC)
│   │   └── Tree.lean            # Perceus RC-1 provenance-tracked table AST (357 LOC)
│   ├── Emit.lean                # Round-tripping TOML 1.0.0 serializer (260 LOC)
│   ├── FrontMatter.lean         # Hugo/Zola +++ Markdown splitter & parser (192 LOC)
│   └── CLI.lean                 # Single & fast UTF-8 byte-length framed batch CLI (270 LOC)
├── docs/
│   ├── SPEC.md                  # Frozen layer contracts
│   └── BUILD_GUIDE.md           # This document
└── tools/                       # Python 3.13 + uv differential oracle, BurntSushi runner, fuzzer & DoS suite
```

Total production + test Lean codebase: **12 files, 4,068 LOC**.

---

## 3. TOML 1.0.0 vs TOML 1.1.0 Specification Traps

Many TOML libraries quietly conflate TOML 1.0.0 with draft TOML 1.1.0 features or loosen RFC 3339 rules. `lean-toml` enforces the exact TOML 1.0.0 ABNF:

| Construct | TOML 1.0.0 (`lean-toml`) | TOML 1.1.0 / Lax Parsers | Implementation Site |
|---|---|---|---|
| `\e` (ESC) and `\xNN` string escapes | **Rejected** (only `\b \t \n \f \r \" \\ \uXXXX \UXXXXXXXX`) | Allowed in 1.1 | `Toml/Parser/Cursor.lean` |
| Newlines or comments inside `{ ... }` inline tables | **Rejected** at inline-table punctuation level (still allowed *inside* a multiline string or array value) | Allowed in 1.1 | `Toml/Parser.lean` (`parseInlineEntries`) |
| Trailing comma in inline table `{ a = 1, }` | **Rejected** (trailing comma allowed ONLY in arrays `[1, 2,]`) | Allowed in 1.1 | `Toml/Parser.lean` (`parseInlineEntries`) |
| Omitted seconds (`12:30`, `2020-01-01T12:30Z`) | **Rejected** (`HH:MM:SS` mandatory) | Allowed in 1.1 | `Toml/Value.lean` (`LocalTime.parse?`) |
| Bare `\r` (`0x0D` not followed by `0x0A`) | **Rejected everywhere** (strings, multiline strings, comments, whitespace) | Often normalized | `Toml/Parser/Cursor.lean` (`validateTomlChars`) |
| Control chars `0x00–0x08`, `0x0B–0x0C`, `0x0E–0x1F`, `0x7F` | **Rejected literally everywhere** (allowed only via escapes in basic strings) | Often missed in comments or `0x7F` DEL | `Toml/Parser/Cursor.lean` (`validateTomlChars`) |
| Leading UTF-8 BOM (`EF BB BF`) | **Rejected by default** (opt-in via `allowUtf8Bom := true`; double BOM always rejected) | Silently stripped | `Toml/Parser/Cursor.lean` (`prepareString` / `prepareBytes`) |
| UTF-16 / UTF-32 BOMs & lone surrogates | **Rejected** with `ErrorKind.utf8` (`\uD800..\uDFFF` rejected with `.syntax`) | Varies | `Toml/Parser/Cursor.lean` |
| Multiline strings as keys (`"""a""" = 1`, `'''a''' = 1`) | **Rejected** (only bare, `"..."`, `'...'` allowed as keys) | Sometimes accepted | `Toml/Parser/Cursor.lean` (`readKeySegment`) |
| 4 or 5 quotes closing multiline string (`"""a""""`, `""""""`) | **Accepted** (up to 2 extra quotes before closing `"""`/`'''`; 6+ quotes rejected) | Frequently buggy | `Toml/Parser/Cursor.lean` (`countQuotes` / `countTicks`) |
| Line-ending backslash with comment (`"""a \ # c\n"""`) | **Rejected** (only `[ \t]*\n` may follow line-ending `\`) | Sometimes accepted | `Toml/Parser/Cursor.lean` |
| RFC 3339 date-time space separator | Single ASCII space `0x20` only (`2020-01-01\t12:00:00` rejected; `2020-01-01 ` before `#`/EOL is `LocalDate`) | Often allows tab or multiple spaces | `Toml/Parser/Scalar.lean` (`scanScalarToken`) |
| Leap second `23:59:60` | **Rejected** (`second ≤ 59` in TOML 1.0.0 / `tomllib`) | Sometimes accepted | `Toml/Value.lean` (`LocalTime.isValid`) |
| Radix prefixes & signs (`+0x1`, `-0x1`, `0X1`, `0x_1`) | **Rejected** (lowercase `0x`/`0o`/`0b`, unsigned only, leading zeros allowed after prefix) | Often lax | `Toml/Parser/Scalar.lean` (`parseRadixInt`) |
| Leading zeros in decimals (`00`, `+01`, `00.5`) | **Rejected** (`0`, `-0`, `+0`, `0.5`, `1e06` allowed) | Sometimes accepted | `Toml/Parser/Scalar.lean` (`validateDecDigits`) |
| Special float case (`Inf`, `NaN`, `INF`) | **Rejected** (strictly lowercase `inf`, `+inf`, `-inf`, `nan`, `+nan`, `-nan`) | Often case-insensitive | `Toml/Parser/Scalar.lean` (`parseUnquotedScalar`) |
| Float `-0.0` / `-0e0` sign bit | **Preserved** as IEEE-754 `0x8000000000000000` (`FloatFmt.negZero`) | Often collapses to `+0.0` | `Toml/Parser/Scalar.lean` & `Toml/Value.lean` |

### Subtle Bug Caught During Development: `looksTemporal` vs Negative-Exponent Floats

A naive temporal-dispatch heuristic checking `"starts with digit and has '-' at byte offset 4"` misclassifies valid floats like `1.2e-500` and `100e-100` (both start with a digit, have length ≥ 8, and have `'-'` at byte index 4!). `Scalar.lean` avoids this completely by dispatching to temporal parsing strictly on `tok.contains ':' || isDatePrefix10 tok 0` (exact `dddd-dd-dd` prefix check), which is disjoint from all valid float literals.

---

## 4. Zero-Copy Cursor & Total (Zero-`partial`) Termination

### 4.1 Single-Pass Input Preparation (`Toml/Parser/Cursor.lean`)

1. **`prepareBytes`** rejects inputs exceeding `limits.maxInputBytes`, rejects UTF-16/UTF-32 BOMs (`00 00 FE FF`, `FF FE 00 00`, `FE FF`, `FF FE`) with `ErrorKind.utf8`, checks leading UTF-8 BOM (`EF BB BF`) against `opts.allowUtf8Bom`, and decodes strictly via `String.fromUTF8?` (which rejects invalid UTF-8 sequences and UTF-8-encoded UTF-16 surrogates `ED A0 80`..`ED BF BF`).
2. **`validateTomlChars`** walks raw UTF-8 bytes in a single zero-allocation loop:
   - Accepts `0x09` (TAB), `0x0A` (LF), `0x20..0x7E` (printable ASCII), `>= 0x80` (validated UTF-8 non-ASCII), and `0x0D` **only** when immediately followed by `0x0A`.
   - Rejects bare `\r` and every forbidden control character (`0x00..0x08`, `0x0B`, `0x0C`, `0x0E..0x1F`, `0x7F`) with accurate 1-based `(line, col, offset)` computed lazily on the cold error path (`posAtOffset`).
   - Returns `hasCr : Bool`: when `false` (the overwhelmingly common LF-only case), `stripCrBeforeLf` is skipped entirely for **zero-copy** parsing.
3. Because TOML 1.0.0 specifies that `\r\n` normalizes to `\n` everywhere (including multiline basic and multiline literal strings) and bare `\r` is illegal everywhere, validating first and stripping `\r` before `\n` globally is 100% equivalent to per-production CRLF handling while keeping every hot scanner branch free of CR special cases.

### 4.2 Total Lexicographic Termination (`Toml/Parser.lean`)

Every recursive function in the parser is proved terminating to the Lean 4 kernel — zero `partial` definitions anywhere:

- Byte scanners (`validateTomlChars`, `skipWs`, `skipCommentIfPresent`, `skipWsNewlinesComments`, `scanClean`, `countQuotes`, `skipLineEndingTrim`, `scanScalarToken`) terminate structurally on `src.utf8ByteSize - i` (with `decreasing_by simp [advanceAscii, advanceNewline]; omega`).
- Mutually recursive value parsing (`parseValue`, `parseArrayItems`, `parseInlineEntries`) terminates on the lexicographic pair:
  - `parseValue depthFuel ...` → `(depthFuel, 0)`
  - `parseArrayItems depthFuel elemFuel ...` → `(depthFuel, elemFuel + 1)`
  - `parseInlineEntries depthFuel entryFuel ...` → `(depthFuel, entryFuel + 1)`

Every call edge strictly decreases the measure:
- Entering `[` or `{` from `parseValue (d + 1)` invokes `parseArrayItems d ...` / `parseInlineEntries d ...` — first component strictly decreases (`d < d + 1`).
- When `parseValue 0` encounters `[` or `{`, it immediately returns `ErrorKind.limit` (`nesting depth exceeds maxDepth`).
- Inside `parseInlineEntries`, dotted keys `{ a.b.c = { ... } }` deduct `keyPath.length - 1` from `depthFuel` before recursing into `parseValue`, ensuring even nested dotted-inline-table bombs cannot exceed `maxDepth` or bypass tree conversion bounds.
- `NodeVal.toValue` receives `finalNodeCount + 16` as depth fuel: because every AST node increments `nodeCount`, the height of any constructed tree is strictly bounded by `finalNodeCount`, making truncation mathematically impossible.

---

## 5. Provenance-Tracked Perceus RC-1 Table Builder (`Toml/Parser/Tree.lean`)

TOML 1.0.0's hardest semantic rules live in the interaction between `[headers]`, `[[arrays.of.tables]]`, dotted keys, super-tables, and immutable inline tables.

### 5.1 Complete Provenance State-Transition Matrix

Every internal table node carries a `TableKind`:

```lean
inductive TableKind where
  | root
  | superTable
  | dotted (scopeId : Nat)
  | explicitHeader
  | aotElement
  | inlineTable
```

A monotonic `scopeId : Nat` increments on every `[header]`, `[[header]]`, and `{ inline }` table. The transition rules (verified against all 679 `toml-test` cases and 33 dedicated provenance probes against `tomllib`):

| Existing Node | As `[h]`/`[[h]]` Prefix | As `[h]` Final Target | As `[[h]]` Final Target | As Dotted-Key Prefix in `scope S` |
|---|---|---|---|---|
| *(absent)* | Create `.superTable` | Create `.explicitHeader` | Create `.aot #[.aotElement]` | Create `.dotted S` |
| `.superTable` | Descend (stays `.superTable`) | **OK → upgrade to `.explicitHeader`** | `ERR` (`.redefinition`) | **OK → upgrade to `.dotted S`** |
| `.dotted sid` | Descend (stays `.dotted sid`) | `ERR` (`.redefinition`) | `ERR` (`.redefinition`) | **OK iff `sid == S`**, else `ERR` |
| `.explicitHeader` / `.aotElement` | Descend | `ERR` (`.redefinition`) | `ERR` (`.redefinition`) | `ERR` (`.redefinition`) |
| `.inlineTable` | `ERR` (`.redefinition`) | `ERR` (`.redefinition`) | `ERR` (`.redefinition`) | `ERR` (`.redefinition`) |
| `.aot` | Descend into **last** element | `ERR` (`.redefinition`) | **OK → append `.aotElement`** | `ERR` (`.redefinition`) |
| `.staticArray` / `.scalar` | `ERR` (`.redefinition`) | `ERR` (`.redefinition`) | `ERR` (`.redefinition`) | `ERR` (`.redefinition`) |

Key consequences captured cleanly by this 6-state machine:
- **Super-table defined later:** `[a.b]\nx = 1\n[a]\ny = 2` → valid (`a` upgrades `.superTable` → `.explicitHeader`).
- **Dotted extension of super-table then lock-out:** `[a.b.c]\nx = 1\n[a]\nb.d = 2` → valid (`b` upgrades `.superTable` → `.dotted S`), while a subsequent `[a.b]` → **rejected** because `b` is now `.dotted S`!
- **Subtable of dotted table:** `a.b = 1\n[a.c]\nd = 2` → valid (`.dotted` allowed as header prefix), while `a.b = 1\n[a]` → **rejected** (`.dotted` forbidden as header target).
- **Inline table sealing:** Inside `{ a.b = 1, a.c = 2 }`, the table starts as `.dotted inlineScope` so internal sibling dotted keys succeed, then `sealInlineTable` freezes the root to `.inlineTable` upon `}`, making external `[a.d]` or `a.d = 2` impossible while nested `{ x = { b = 1 }, x.c = 2 }` also fails immediately.

### 5.2 Perceus Refcount-1 Slot Swapping & O(1) Table Indexing

A purely functional recursive descent through `Array (String × NodeVal)` normally triggers O(N²) array copying in Lean 4: extracting `let (_, child) := entries[idx]` bumps `child`'s reference count to 2 (one in `entries`, one in `child`), forcing every recursive mutation of `child` to clone its array!

`Toml/Parser/Tree.lean` eliminates this completely using two techniques:
1. **`Std.HashMap String Nat` side-index** inside every `.table` node gives O(1) duplicate checks and lookups (critical for `wide-table-10000`).
2. **Perceus RC-1 `.dummy` slot swap:** Before recursing on `child`, we overwrite slot `idx` in `entries` with `(k, .dummy)` (in-place, since `entries` has RC=1), dropping the slot's reference so `child` drops back to **RC=1** and mutates in place; the same trick applies to the last element of `.aot`:
   ```lean
   let (_, child) := entries[idx]
   let entriesCleared := entries.set idx (k, .dummy)
   -- `child` now has refcount 1 -> recursive updates mutate in place!
   let (child', count') ← recurse child ...
   let entries' := entriesCleared.set! idx (k, child')
   ```

Result: `wide-table-10000` parses at **32.5 MiB/s** (`4.6 ms`), and `aot-2000` parses at **10.9 MiB/s** (`13.5 ms`).

---

## 6. Numeric Precision & BigNat DoS Hardening (`Scalar.lean` & `Value.lean`)

### 6.1 Eliminating O(N²) BigNat DoS on Huge Numeric Literals

Without explicit guards, a 200,000–4,000,000-digit integer or float literal (under the 4 MiB `maxStringBytes` cap) causes O(N²) `BigNat` limb multiplications in both radix/decimal accumulation and `Lean.Json.parse`:

1. **Decimal integers (`parseDecIntOrFloat`):** `validateDecDigits` validates syntax and forbids leading zeros in O(N); when `opts.checkInt64Range = true`, any `cleanDigits.length > 19` immediately returns `ErrorKind.range` in O(1) without constructing a `BigNat`.
2. **Radix integers (`parseRadixInt`):** Tracks `overflowed : Bool`; once `acc > 9223372036854775807` under `checkInt64Range = true`, accumulation stops while the loop continues validating remaining digits and underscores in O(N) time and O(1) memory (preserving accurate `.syntax` vs `.range` classification).
3. **Floats (`parseDecIntOrFloat`):**
   - Computes the exact base-10 scientific exponent `effExp = mantSciOffset + signedExp` in O(N), correctly handling huge cancelled mantissas like `1000...0e-200000` (`= 1.0`) and `0.000...5e200000` (`= 5.0`), while clamping `effExp > 400` → `±inf` and `effExp < -400` → `±0.0`.
   - **800-significant-digit + sticky digit truncation:** Caps significant mantissa digits passed to `FloatFmt.parseFloat?` at 800, appending a sticky `'1'` if any discarded trailing digit is non-zero. Because the smallest exact IEEE-754 binary64 halfway midpoint `(2k + 1) · 2⁻¹⁰⁷⁵` (with `2k + 1 < 2⁵⁴`) has at most `⌈log₁₀(2⁵⁴ · 5¹⁰⁷⁵)⌉ = 768` significant decimal digits, 800 digits + 1 sticky digit is **mathematically bit-for-bit identical** to unbounded precision for every binary64 value, while bounding `Json.parse` work to O(1).

Measured on 5 × 200,000-digit BigNat torture inputs (decimal int, hex int, `1.555...`, `1000...e-200000`, `0.000...5e200000`): **all 5 pass in 27 ms total**, and 34 IEEE-754 boundary cases (including subnormals `5e-324`, `2.51e-324`, `2.49e-324`, `1.7976931348623157e+308`, `-0.0`) match `tomllib` down to exact 64-bit IEEE-754 bit patterns.

### 6.2 Shortest-Decimal Float Formatting: Burger–Dybvig Dragon4 (`Toml/Value.lean`)

`Toml.FloatFmt` implements exact Burger–Dybvig Dragon4 (`toDecimalParts`, `formatFinite`, `formatForToml`) directly from the raw IEEE-754 binary64 bit representation (`Float.toBits`):
- Separates sign bit, 11-bit biased exponent, and 52-bit significand (handling both normal and subnormal values with unequal lower-boundary adjustment when `rawFrac == 0 && rawExp > 1`).
- Emits the shortest decimal representation that round-trips back to the exact original 64-bit `Float`, preserving `-0.0`, always including `.` or `e` so TOML parses finite floats back as `.float`, and formatting non-finite values as `inf`, `-inf`, and `nan`.

---

## 7. Serializer (`Emit.lean`) & `+++` Front Matter (`FrontMatter.lean`)

### 7.1 Round-Tripping TOML 1.0.0 Serializer (`Toml/Emit.lean`)

`Emit` guarantees that any valid `Value.table` emits strictly valid TOML 1.0.0 that parses back to an identical value:
- **Section ordering:** Within each table, partitions entries into direct leaves (scalars, inline arrays, and optionally simple flat tables when `inlineSimpleTables := true`), `[subtables]`, and `[[arrays.of.tables]]`, emitting direct leaves first so no key is ever accidentally captured by a preceding subtable header.
- **Key & string escaping:** Bare keys strictly match `[A-Za-z0-9_-]+`; all other keys (empty `""`, spaces, dots, quotes, Unicode, controls) are emitted as escaped basic strings. All control characters `< 0x20` and `0x7F` (DEL) are escaped (`\b \t \n \f \r` or `\uXXXX`).
- **Validation:** Rejects non-table roots, duplicate keys at any nesting level, and invalid temporal structs with `ErrorKind.serialize`.
- **Verified parity:** **205 / 205 (100.00%)** on BurntSushi `toml-test` `batch-encode` → `tomllib` (and **820 / 820** across all 4 `EmitOptions` combinations: `default`, `sortKeys`, `inlineSimpleTables`, and `indent=2 + sortKeys + inlineSimpleTables`).

### 7.2 Hugo / Zola `+++` Markdown Front Matter (`Toml/FrontMatter.lean`)

`FrontMatter.split` matches `tools/oracle.py`'s reference extractor byte-for-byte (**18 / 18** on 4 curated Hugo/Zola fixtures + 14 edge cases):
- Detects and strips a single optional leading UTF-8 BOM (`\uFEFF`, recording `hadBom := true`).
- Uses `splitLinesKeepEnds` to preserve original `\r\n`, `\n`, and `\r` line endings verbatim in the Markdown `body`.
- Requires line 1 to be `+++` (with optional trailing spaces/tabs) and scans for a closing `+++` line (EOF-terminated closing delimiter supported; unclosed `+++` falls back cleanly to `hasFrontMatter := false` with verbatim `body`).
- `FrontMatter.parse` / `parseAs` shifts any TOML `TomlError` line number and `Span` by **`+1`** (`e.shiftLine 1`) so caret diagnostics point to the exact line in the original `.md` file.

---

## 8. Verification Pipeline & Developer Commands

### 8.1 Lean Build, Strict Warnings, Purity, and Axiom Audit

```bash
# Full build & 154-assertion Lean test suite
lake build Toml toml-cli tomlTest
lake test

# Zero-warning check across all 12 Lean files
for f in Toml.lean Main.lean Test.lean Toml/*.lean Toml/Parser/*.lean; do
  lake lean "$f" -- -DwarningAsError=true || exit 1
done

# Strict purity sweep (must return 0 matches)
rg -n '\b(sorry|noncomputable|partial|unsafe|axiom|implemented_by)\b' \
  Toml.lean Main.lean Toml/

# Verify zero external dependencies in lake-manifest.json
cat lake-manifest.json   # "packages": []
```

### 8.2 BurntSushi `toml-test` v2.2.0, Differential Fuzzing, & DoS Harness (`tools/`)

The `tools/` directory (managed with `uv`, strictly typed with `mypy --strict`, self-tested with `pytest`) cross-checks `toml-cli` against Python 3.13 stdlib `tomllib` (gold-standard oracle), `tomli`, `rtoml`, and `tomlkit`:

```bash
cd tools

# 1. Fetch BurntSushi toml-test v2.2.0 + curated real-world configs into test-data/ (gitignored)
uv run fetch_corpus.py

# 2. Verify Python harness itself (mypy strict + pytest)
uv run mypy *.py && uv run pytest -v test_harness.py

# 3. Official BurntSushi toml-test (679 decode + 205 encode + 8 real-world TOMLs)
uv run suite_runner.py --engine lean-batch --bin ../.lake/build/bin/toml-cli \
  --check-encode --check-real-world --show-failures 30

# 4. Hugo/Zola +++ front matter differential suite (18 cases)
uv run frontmatter_test.py --target lean-batch --bin ../.lake/build/bin/toml-cli

# 5. Grammar-guided + mutational differential fuzzing & 10-case DoS stress suite
uv run diff_fuzz.py --target lean-batch --oracle tomllib \
  --bin ../.lake/build/bin/toml-cli --count 2000 --seed 42 --dos --no-save
```

### 8.3 Batch Protocol Framing

To avoid per-case process-spawn overhead across thousands of fuzz/conformance cases, `toml-cli batch-*` reads a UTF-8 TSV manifest (`<case_id>\t<filepath>\n`) and writes deterministic UTF-8 byte-length framed records to stdout:

```text
===CASE <case_id> OK <utf8_byte_len>
<exact UTF-8 payload bytes>
```

or on rejection:

```text
===CASE <case_id> ERR <utf8_byte_len>
<exact UTF-8 error message bytes>
```

This protocol processes the entire 679-case BurntSushi `toml-test` suite in **~0.15s** and fuzzes at **~3,000 inputs/sec** end-to-end against `tomllib`.
