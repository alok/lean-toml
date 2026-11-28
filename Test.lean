/-
Copyright (c) 2026 Alok Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Toml
import Toml.CLI

namespace TomlTest

open Toml

structure TestState where
  passed : Nat := 0
  failed : Nat := 0
  failures : Array String := #[]

abbrev TestM := StateRefT TestState IO

def check (name : String) (cond : Bool) (detail : String := "") : TestM Unit := do
  if cond then
    modify fun s => { s with passed := s.passed + 1 }
  else
    let msg := if detail.isEmpty then s!"FAIL: {name}" else s!"FAIL: {name} — {detail}"
    modify fun s => { s with failed := s.failed + 1, failures := s.failures.push msg }

def checkEq {α : Type _} [BEq α] [Repr α] (name : String) (actual expected : α) : TestM Unit :=
  check name (actual == expected)
    s!"expected {reprStr expected}, got {reprStr actual}"

def checkOk {α : Type _} [Repr α] (name : String) (r : Except TomlError α) (k : α → TestM Unit) :
    TestM Unit :=
  match r with
  | .ok v => k v
  | .error e => check name false s!"unexpected error: {e}"

def checkErr {α : Type _} [Repr α] (name : String) (r : Except TomlError α)
    (expectedKind? : Option ErrorKind := none) : TestM Unit :=
  match r with
  | .ok v => check name false s!"expected error, got ok: {reprStr v}"
  | .error e =>
    match expectedKind? with
    | none => check name true
    | some k =>
      check name (e.kind == k)
        s!"expected error kind {k.label}, got {e.kind.label} ({e.message})"

-- ---------------------------------------------------------------------------
-- 1. Toml.Error tests
-- ---------------------------------------------------------------------------
def testError : TestM Unit := do
  let p : Pos := { line := 4, col := 9, offset := 30 }
  checkEq "Pos.toString" (toString p) "4:9"
  checkEq "ErrorKind.label utf8" ErrorKind.utf8.label "utf8"
  checkEq "ErrorKind.label syntax" ErrorKind.syntax.label "syntax"
  checkEq "ErrorKind.label redefinition" ErrorKind.redefinition.label "redefinition"
  checkEq "ErrorKind.label range" ErrorKind.range.label "range"
  checkEq "ErrorKind.label limit" ErrorKind.limit.label "limit"
  checkEq "ErrorKind.label decode" ErrorKind.decode.label "decode"
  checkEq "ErrorKind.label serialize" ErrorKind.serialize.label "serialize"

  let sp : Span := { start := { line := 2, col := 7, offset := 14 }, stop := { line := 2, col := 12, offset := 19 } }
  let err := (TomlError.mkSpan .decode sp "expected integer").withPath "port" |>.withPath "server"
  checkEq "TomlError.formatPath" (TomlError.formatPath err.path) "server.port"
  let shifted := err.shiftLine 1
  checkEq "TomlError.shiftLine pos" shifted.pos.line 3
  checkEq "TomlError.shiftLine span.start" (shifted.span.map (·.start.line)) (some 3)
  checkEq "TomlError.shiftLine span.stop" (shifted.span.map (·.stop.line)) (some 3)

  let src := "[server]\nport = \"abc\"\n"
  let pretty := err.pretty (some src) (some "config.toml")
  check "TomlError.pretty filename" (pretty.contains "config.toml:2:7")
  check "TomlError.pretty path" (pretty.contains "server.port")
  check "TomlError.pretty source line" (pretty.contains "2 | port = \"abc\"")
  check "TomlError.pretty 5 carets" (pretty.contains "^^^^^")

  check "ParseLimits strict < default < permissive"
    (ParseLimits.strict.maxDepth < ParseLimits.default.maxDepth &&
     ParseLimits.default.maxDepth < ParseLimits.permissive.maxDepth)

-- ---------------------------------------------------------------------------
-- 2. Toml.Value, Dragon4 Floats, Temporal Validation & BurntSushi Tagged JSON
-- ---------------------------------------------------------------------------
def testValueAndTaggedJson : TestM Unit := do
  -- Dragon4 float formatting & sign preservation
  checkEq "FloatFmt 0.0" (FloatFmt.formatForToml 0.0) "0.0"
  checkEq "FloatFmt -0.0" (FloatFmt.formatForToml FloatFmt.negZero) "-0.0"
  checkEq "FloatFmt +inf" (FloatFmt.formatForToml FloatFmt.posInf) "inf"
  checkEq "FloatFmt -inf" (FloatFmt.formatForToml FloatFmt.negInf) "-inf"
  checkEq "FloatFmt nan" (FloatFmt.formatForToml FloatFmt.nan) "nan"
  checkEq "FloatFmt pi" (FloatFmt.formatForToml 3.141592653589793) "3.141592653589793"
  checkEq "FloatFmt 1e20" (FloatFmt.formatForToml 1e20) "1e+20"
  check "FloatFmt parseFloat? -0.0 preserves sign bit"
    (match FloatFmt.parseFloat? "-0.0" with | some f => FloatFmt.isNegZero f | none => false)
  check "Value.beq NaN == NaN" (Value.float FloatFmt.nan == Value.float FloatFmt.nan)

  -- Calendar & temporal parsing / validation
  check "leap year 2024" (isLeapYear 2024)
  check "non-leap year 1900" (!isLeapYear 1900)
  check "leap year 2000" (isLeapYear 2000)
  check "LocalDate 2024-02-29 valid" (LocalDate.parse? "2024-02-29").isSome
  check "LocalDate 2023-02-29 invalid" (LocalDate.parse? "2023-02-29").isNone
  check "LocalDate 2026-04-31 invalid" (LocalDate.parse? "2026-04-31").isNone
  check "LocalTime second=60 rejected" (LocalTime.parse? "23:59:60").isNone
  checkEq "LocalTime fractional truncation beyond 9 digits"
    ((LocalTime.parse? "07:32:00.123456789999").map (·.toIsoString))
    (some "07:32:00.123456789")
  checkEq "LocalTime trailing zeros stripped"
    ((LocalTime.parse? "07:32:00.500000").map (·.toIsoString))
    (some "07:32:00.5")
  checkEq "OffsetDateTime space sep + -00:00"
    ((OffsetDateTime.parse? "1979-05-27 00:32:00-00:00").map (·.toIsoString))
    (some "1979-05-27T00:32:00-00:00")
  checkEq "OffsetDateTime lowercase z -> Z"
    ((OffsetDateTime.parse? "1979-05-27t07:32:00z").map (·.toIsoString))
    (some "1979-05-27T07:32:00Z")
  check "TzOffset +24:00 rejected" (TzOffset.parse? "+24:00").isNone

  -- Order-independent table BEq
  let t1 := Value.mkTable [("a", .int 1), ("b", .str "x")]
  let t2 := Value.mkTable [("b", .str "x"), ("a", .int 1)]
  check "Table BEq order-independent" (t1 == t2)
  checkEq "Value.getPath?" (Value.mkTable [("p", t1)] |>.getPath? ["p", "b"]) (some (.str "x"))

  -- BurntSushi tagged JSON round-trip (all 10 types + table with literal keys "type"/"value"!)
  let trickyTable := Value.mkTable [
    ("type", .str "custom-type"),
    ("value", .int 7)
  ]
  let odt := (OffsetDateTime.parse? "1979-05-27T00:32:00.999999-07:00").get!
  let ldt := (LocalDateTime.parse? "1979-05-27T07:32:00.25").get!
  let ld := (LocalDate.parse? "2026-11-27").get!
  let lt := (LocalTime.parse? "07:32:00.005").get!
  let fullVal := Value.mkTable [
    ("str", .str "hello \"λ\" \n 🚀"),
    ("int", .int (-9223372036854775808)),
    ("flt", .float 3.141592653589793),
    ("nz", .float FloatFmt.negZero),
    ("inf", .float FloatFmt.posInf),
    ("ninf", .float FloatFmt.negInf),
    ("nan", .float FloatFmt.nan),
    ("bool", .bool false),
    ("odt", .offsetDateTime odt),
    ("ldt", .localDateTime ldt),
    ("ld", .localDate ld),
    ("lt", .localTime lt),
    ("arr", .array #[.int 1, .str "two", trickyTable]),
    ("meta", trickyTable)
  ]
  let tj := fullVal.toTaggedJsonString
  checkOk "fromTaggedJsonString full roundtrip" (Value.fromTaggedJsonString tj) fun decoded => do
    checkEq "tagged JSON Value equality" decoded fullVal
    check "tagged JSON preserves -0.0 sign bit"
      (match decoded.get? "nz" |>.bind (·.asFloat?) with | some f => FloatFmt.isNegZero f | none => false)

  -- Plain JSON interop rejects null
  checkErr "Value.fromJson rejects null" (Value.fromJson .null) (some .decode)
  checkOk "Value.fromJson roundtrip" (Value.fromJson (Value.mkTable [("k", .int 5), ("s", .str "ok")]).toJson) fun v =>
    checkEq "fromJson k" (v.get? "k") (some (.int 5))

-- ---------------------------------------------------------------------------
-- 3. ToToml / FromToml tests (realistic LakePackage & HugoPostFrontMatter)
-- ---------------------------------------------------------------------------
private structure LakeLibSpec where
  name : String
  deriving Repr, BEq

private instance : ToToml LakeLibSpec where
  toToml l := Value.mkTable [("name", toToml l.name)]

private instance : FromToml LakeLibSpec where
  fromToml v := do
    let name ← reqField v "name"
    pure { name }

private structure LakePackageSpec where
  name : String
  version : String
  reservoir : Bool
  keywords : Array String
  libs : Array LakeLibSpec
  readmeFile? : Option String := none
  deriving Repr, BEq

private instance : ToToml LakePackageSpec where
  toToml p :=
    let base : List (String × Value) := [
      ("name", toToml p.name),
      ("version", toToml p.version),
      ("reservoir", toToml p.reservoir),
      ("keywords", toToml p.keywords),
      ("lean_lib", toToml p.libs)
    ]
    let entries := match p.readmeFile? with
      | some r => base ++ [("readmeFile", toToml r)]
      | none => base
    Value.mkTable entries

private instance : FromToml LakePackageSpec where
  fromToml v := do
    let name ← reqField v "name"
    let version ← reqField v "version"
    let reservoir ← optFieldD v "reservoir" false
    let keywords ← optFieldD v "keywords" #[]
    let libs ← optFieldD v "lean_lib" #[]
    let readmeFile? ← optField v "readmeFile"
    pure { name, version, reservoir, keywords, libs, readmeFile? }

private structure HugoPostMeta where
  title : String
  date : LocalDate
  draft : Bool := false
  tags : Array String := #[]
  deriving Repr, BEq

private instance : ToToml HugoPostMeta where
  toToml m := Value.mkTable [
    ("title", toToml m.title),
    ("date", toToml m.date),
    ("draft", toToml m.draft),
    ("tags", toToml m.tags)
  ]

private instance : FromToml HugoPostMeta where
  fromToml v := do
    let title ← reqField v "title"
    let date ← reqField v "date"
    let draft ← optFieldD v "draft" false
    let tags ← optFieldD v "tags" #[]
    pure { title, date, draft, tags }

def testToFromToml : TestM Unit := do
  let pkg : LakePackageSpec := {
    name := "toml"
    version := "0.1.0"
    reservoir := true
    keywords := #["toml", "parser", "frontmatter"]
    libs := #[{ name := "Toml" }]
    readmeFile? := some "README.md"
  }
  checkOk "LakePackageSpec FromToml roundtrip" (fromToml (α := LakePackageSpec) (toToml pkg)) fun dec =>
    checkEq "LakePackageSpec eq" dec pkg

  let post : HugoPostMeta := {
    title := "Zero-Dep TOML in Lean 4"
    date := { year := 2026, month := 11, day := 27 }
    draft := false
    tags := #["lean4", "toml"]
  }
  checkOk "HugoPostMeta FromToml roundtrip" (fromToml (α := HugoPostMeta) (toToml post)) fun dec =>
    checkEq "HugoPostMeta eq" dec post

  -- Path-aware error diagnostics on nested array-of-tables element
  let badPkgVal := Value.mkTable [
    ("name", .str "toml"),
    ("version", .str "0.1.0"),
    ("lean_lib", .array #[Value.mkTable [("name", .str "Ok")], Value.mkTable [("name", .int 99)]])
  ]
  match fromToml (α := LakePackageSpec) badPkgVal with
  | .ok _ => check "badPkgVal should fail" false
  | .error e =>
    checkEq "badPkgVal error kind" e.kind .decode
    checkEq "badPkgVal error path" (TomlError.formatPath e.path) "lean_lib.[1].name"

-- ---------------------------------------------------------------------------
-- 4. Toml.Emit tests
-- ---------------------------------------------------------------------------
def testEmit : TestM Unit := do
  checkEq "formatKey bare" (Emit.formatKey "lean_lib-1") "lean_lib-1"
  checkEq "formatKey empty quoted" (Emit.formatKey "") "\"\""
  checkEq "formatKey dotted quoted" (Emit.formatKey "a.b") "\"a.b\""
  checkEq "formatKey unicode quoted" (Emit.formatKey "λ") "\"λ\""
  checkEq "formatKeyPath" (Emit.formatKeyPath ["a", "b c", ""]) "a.\"b c\".\"\""

  let ctrlStr := "a\"b\\c\n\t\r" ++ String.singleton (Char.ofNat 0) ++ String.singleton (Char.ofNat 0x7F)
  checkEq "formatString escapes all controls"
    (Emit.formatString ctrlStr)
    "\"a\\\"b\\\\c\\n\\t\\r\\u0000\\u007F\""

  -- Emit realistic lakefile.toml structure (scalars, subtable, array of tables)
  let lakeVal := Value.mkTable [
    ("name", .str "toml"),
    ("version", .str "0.1.0"),
    ("keywords", .array #[.str "toml", .str "parser"]),
    ("empty_arr", .array #[]),
    ("leanOptions", Value.mkTable [("autoImplicit", .bool false)]),
    ("empty_tbl", Value.emptyTable),
    ("lean_lib", .array #[Value.mkTable [("name", .str "Toml")]]),
    ("lean_exe", .array #[
      Value.mkTable [("name", .str "toml-cli"), ("root", .str "Main")],
      Value.mkTable [("name", .str "tomlTest"), ("root", .str "Test")]
    ])
  ]
  checkOk "Emit.emit lakefile" (Emit.emit lakeVal) fun out => do
    check "emit has name" (out.contains "name = \"toml\"")
    check "emit has empty_arr inline" (out.contains "empty_arr = []")
    check "emit has [leanOptions]" (out.contains "[leanOptions]\nautoImplicit = false")
    check "emit has [empty_tbl]" (out.contains "[empty_tbl]")
    check "emit has [[lean_lib]]" (out.contains "[[lean_lib]]\nname = \"Toml\"")
    check "emit has two [[lean_exe]]" (out.contains "root = \"Main\"" && out.contains "root = \"Test\"")

  -- Reject non-table root, duplicate keys, and invalid calendar date
  checkErr "Emit rejects non-table root" (Emit.emit (.int 42)) (some .serialize)
  checkErr "Emit rejects duplicate table keys"
    (Emit.emitTable #[("k", .int 1), ("k", .int 2)]) (some .serialize)
  checkErr "Emit rejects invalid LocalDate"
    (Emit.emit (Value.mkTable [("d", .localDate { year := 2023, month := 2, day := 29 })]))
    (some .serialize)

  -- Special floats & temporals inline
  checkOk "Emit inline -0.0" (Emit.emitInlineValue (.float FloatFmt.negZero)) fun s =>
    checkEq "inline -0.0" s "-0.0"
  checkOk "Emit inline inf" (Emit.emitInlineValue (.float FloatFmt.posInf)) fun s =>
    checkEq "inline inf" s "inf"
  checkOk "Emit inline nan" (Emit.emitInlineValue (.float FloatFmt.nan)) fun s =>
    checkEq "inline nan" s "nan"

-- ---------------------------------------------------------------------------
-- 5. Toml.FrontMatter (`+++`) tests
-- ---------------------------------------------------------------------------
def testFrontMatter : TestM Unit := do
  -- Empty & plain markdown
  let spEmpty := FrontMatter.split ""
  checkEq "FM empty hasFrontMatter" spEmpty.hasFrontMatter false
  checkEq "FM empty bodyStartLine" spEmpty.bodyStartLine 1

  let spPlain := FrontMatter.split "# Hello\n\nBody.\n"
  checkEq "FM plain hasFrontMatter" spPlain.hasFrontMatter false
  checkEq "FM plain body preserved" spPlain.body "# Hello\n\nBody.\n"

  -- YAML --- ignored by TOML +++
  let spYaml := FrontMatter.split "---\ntitle: YAML\n---\nBody\n"
  checkEq "FM ignores YAML ---" spYaml.hasFrontMatter false

  -- Leading blank line or extra text on +++ is NOT front matter
  checkEq "FM leading newline not FM" (FrontMatter.split "\n+++\na = 1\n+++\nBody\n").hasFrontMatter false
  checkEq "FM +++extra not FM" (FrontMatter.split "+++extra\na = 1\n+++\nBody\n").hasFrontMatter false
  checkEq "FM unclosed +++ treated as markdown" (FrontMatter.split "+++\na = 1\nno close\n").hasFrontMatter false

  -- Valid +++ with UTF-8 BOM, trailing ws on delimiters, and +++ inside body
  let bomMd := "\uFEFF+++  \t\ntitle = \"BOM π\"\ndraft = false\n+++ \nIntro\n+++\nEnd\n"
  let spBom := FrontMatter.split bomMd
  checkEq "FM BOM detected" spBom.hadBom true
  checkEq "FM BOM hasFrontMatter" spBom.hasFrontMatter true
  checkEq "FM BOM rawToml" spBom.rawToml (some "title = \"BOM π\"\ndraft = false\n")
  checkEq "FM BOM body preserves inner +++" spBom.body "Intro\n+++\nEnd\n"
  checkEq "FM BOM bodyStartLine" spBom.bodyStartLine 5

  -- Verbatim CRLF preservation
  let crlfMd := "+++\r\ntitle = 'CRLF'\r\n+++\r\nLine 1\r\nLine 2\r\n"
  let spCrlf := FrontMatter.split crlfMd
  checkEq "FM CRLF hasFrontMatter" spCrlf.hasFrontMatter true
  checkEq "FM CRLF body verbatim" spCrlf.body "Line 1\r\nLine 2\r\n"
  checkEq "FM CRLF bodyStartLine" spCrlf.bodyStartLine 4

  -- Empty +++ block
  let spEmptyFm := FrontMatter.split "+++\n+++\n# Heading\n"
  checkEq "FM empty block hasFrontMatter" spEmptyFm.hasFrontMatter true
  checkEq "FM empty block rawToml" spEmptyFm.rawToml (some "")
  checkEq "FM empty block bodyStartLine" spEmptyFm.bodyStartLine 3

  -- +1 error line shifting via `parseWith`
  let failingParser : String → Except TomlError Value := fun _ =>
    .error (TomlError.mkSpan .syntax { start := { line := 2, col := 5 }, stop := { line := 2, col := 8 } } "bad syntax")
  match FrontMatter.parseWith failingParser "+++\na = 1\nbad = ???\n+++\nBody\n" with
  | .ok _ => check "parseWith error expected" false
  | .error e =>
    checkEq "FM error pos shifted +1 (line 2 -> 3)" e.pos.line 3
    checkEq "FM error span.start shifted +1" (e.span.map (·.start.line)) (some 3)

  -- Invalid UTF-8 rejected in FrontMatter.parseBytes
  checkErr "FM parseBytes rejects invalid UTF-8"
    (FrontMatter.parseBytes (ByteArray.mk #[0xFF, 0xFE])) (some .utf8)

-- ---------------------------------------------------------------------------
-- 6. Toml.CLI argument parsing & UTF-8 batch framing tests
-- ---------------------------------------------------------------------------
private def checkCliOk (name : String) (args : List String) (expected : CLI.Command) : TestM Unit :=
  match CLI.parseCliArgs args with
  | .ok actual => checkEq name actual expected
  | .error msg => check name false s!"unexpected CLI parse error: {msg}"

private def checkCliErr (name : String) (args : List String) : TestM Unit :=
  match CLI.parseCliArgs args with
  | .error _ => check name true
  | .ok actual => check name false s!"expected CLI parse error, got {reprStr actual}"

def testCli : TestM Unit := do
  checkCliOk "CLI decode stdin" ["decode"] (.decode none)
  checkCliOk "CLI --decode alias" ["--decode"] (.decode none)
  checkCliOk "CLI encode file" ["encode", "in.json"] (.encode (some "in.json"))
  checkCliOk "CLI frontmatter stdin dash" ["frontmatter", "-"] (.frontmatter none)
  checkCliOk "CLI parse" ["parse", "a.toml"] (.parse (some "a.toml"))
  checkCliOk "CLI json" ["json"] (.json none)
  checkCliOk "CLI emit" ["emit"] (.emit none)
  checkCliOk "CLI validate" ["validate"] (.validate none)
  checkCliOk "CLI batch-decode" ["batch-decode", "m.tsv"] (.batchDecode "m.tsv")
  checkCliOk "CLI batch-encode" ["batch-encode", "m.tsv"] (.batchEncode "m.tsv")
  checkCliOk "CLI batch-frontmatter" ["batch-frontmatter", "m.tsv"] (.batchFrontmatter "m.tsv")
  checkCliOk "CLI batch-validate" ["batch-validate", "m.tsv"] (.batchValidate "m.tsv")
  checkCliOk "CLI batch-roundtrip" ["batch-roundtrip", "m.tsv"] (.batchRoundtrip "m.tsv")
  checkCliErr "CLI unknown flag" ["decode", "--nope"]
  checkCliErr "CLI missing manifest" ["batch-decode"]

  checkEq "manifest normal" (CLI.parseManifestLine "c1\t/tmp/a b.toml") (some ("c1", "/tmp/a b.toml"))
  checkEq "manifest CRLF" (CLI.parseManifestLine "c2\t/tmp/x.toml\r") (some ("c2", "/tmp/x.toml"))
  checkEq "manifest blank" (CLI.parseManifestLine "  \r") none

  -- Multi-byte UTF-8 framing byte-length accuracy
  let uni := "{\"type\":\"string\",\"value\":\"λ日🚀\"}"
  let recBytes := CLI.formatBatchRecord "u1" true uni
  checkEq "batch record multi-byte UTF-8 length"
    (String.fromUTF8? recBytes)
    (some s!"===CASE u1 OK {uni.utf8ByteSize}\n{uni}\n")

  let emptyRec := CLI.formatBatchRecord "e1" true ""
  checkEq "batch record empty OK 0" (String.fromUTF8? emptyRec) (some "===CASE e1 OK 0\n\n")

  let errRec := CLI.formatBatchRecord "x1" false "bad λ"
  checkEq "batch record ERR UTF-8" (String.fromUTF8? errRec) (some "===CASE x1 ERR 6\nbad λ\n")

  -- FrontMatter JSON schema format check
  let fmDoc : FrontMatterDoc Value := {
    hasFrontMatter := true
    data := Value.mkTable [("title", .str "Hi")]
    body := "Body\n"
    bodyStartLine := 4
  }
  let fmJson := CLI.formatFrontMatterJson fmDoc
  check "FM JSON has camelCase keys"
    (fmJson.contains "\"hasFrontMatter\":true" &&
     fmJson.contains "\"bodyStartLine\":4" &&
     fmJson.contains "\"body\":\"Body\\n\"" &&
     fmJson.contains "\"type\":\"string\"")

-- ---------------------------------------------------------------------------
-- 7. Parser-integrated end-to-end tests (auto-enabled once Toml.Parser lands)
-- ---------------------------------------------------------------------------
def isParserStubbed : Bool :=
  match Toml.parse "a = 1" with
  | .error e => e.message == "TOML parser not yet implemented"
  | .ok _ => false

def testParserIntegrated : TestM Unit := do
  let pkg : LakePackageSpec := {
    name := "toml"
    version := "0.1.0"
    reservoir := true
    keywords := #["toml", "parser"]
    libs := #[{ name := "Toml" }]
    readmeFile? := some "README.md"
  }
  checkOk "emit -> parseAs LakePackageSpec" (Toml.emit (toToml pkg)) fun text =>
    checkOk "parseAs LakePackageSpec" (Toml.parseAs (α := LakePackageSpec) text) fun decoded =>
      checkEq "LakePackageSpec full roundtrip" decoded pkg

  let md := "+++\ntitle = \"Hello TOML\"\ndate = 2026-11-27\ntags = [\"lean4\", \"toml\"]\n+++\n# Body\n"
  checkOk "FrontMatter.parseAs HugoPostMeta" (Toml.parseFrontMatterAs (α := HugoPostMeta) md) fun doc => do
    checkEq "Hugo FM hasFrontMatter" doc.hasFrontMatter true
    checkEq "Hugo FM title" doc.data.title "Hello TOML"
    checkEq "Hugo FM body" doc.body "# Body\n"
    checkEq "Hugo FM bodyStartLine" doc.bodyStartLine 6

end TomlTest

def main : IO UInt32 := do
  let (_, st) ← (do
    TomlTest.testError
    TomlTest.testValueAndTaggedJson
    TomlTest.testToFromToml
    TomlTest.testEmit
    TomlTest.testFrontMatter
    TomlTest.testCli
    if TomlTest.isParserStubbed then
      IO.println "[INFO] Toml.Parser is Layer 0 stub; skipping parser-integrated roundtrip tests until parser merges."
    else
      TomlTest.testParserIntegrated
  ).run {}
  for msg in st.failures do
    IO.eprintln msg
  IO.println s!"tomlTest: {st.passed} passed, {st.failed} failed"
  if st.failed > 0 then
    pure 1
  else
    pure 0
