/-
Copyright (c) 2026 Alok Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Toml

namespace Toml.CLI

/-- Supported `toml-cli` subcommands. -/
inductive Command where
  | decode (file? : Option String)
  | encode (file? : Option String)
  | frontmatter (file? : Option String)
  | parse (file? : Option String)
  | json (file? : Option String)
  | emit (file? : Option String)
  | validate (file? : Option String)
  | batchDecode (manifest : String)
  | batchEncode (manifest : String)
  | batchFrontmatter (manifest : String)
  | batchValidate (manifest : String)
  | batchRoundtrip (manifest : String)
  | help
  | version
  deriving Repr, BEq, DecidableEq

/-- Usage help string for `toml-cli`. -/
def usage : String :=
  String.intercalate "\n" [
    "toml-cli — TOML 1.0.0 parser, serializer, +++ front matter & BurntSushi toml-test CLI",
    "",
    "Single-input commands (reads [file] or raw bytes from stdin):",
    "  toml-cli decode [file]             Parse TOML 1.0.0 -> BurntSushi tagged JSON",
    "  toml-cli encode [file]             Decode BurntSushi tagged JSON -> emit TOML 1.0.0",
    "  toml-cli frontmatter [file]        Extract +++ Markdown TOML front matter -> JSON",
    "  toml-cli parse [file]              Parse TOML 1.0.0 and print Value repr",
    "  toml-cli json [file]               Parse TOML 1.0.0 -> plain RFC 8259 JSON",
    "  toml-cli emit [file]               Parse TOML 1.0.0 and re-emit TOML 1.0.0",
    "  toml-cli validate [file]           Validate TOML 1.0.0 (exit 0/1)",
    "",
    "Fast batch commands (reads `<id>\\t<filepath>` TSV manifest; emits UTF-8 byte-length framed records):",
    "  toml-cli batch-decode <manifest.tsv>",
    "  toml-cli batch-encode <manifest.tsv>",
    "  toml-cli batch-frontmatter <manifest.tsv>",
    "  toml-cli batch-validate <manifest.tsv>",
    "  toml-cli batch-roundtrip <manifest.tsv>",
    "",
    "Other:",
    "  toml-cli --help | -h",
    "  toml-cli --version | -V"
  ]

private def parseSingleArg (sub : String) (rest : List String)
    (ctor : Option String → Command) : Except String Command :=
  match rest with
  | [] => .ok (ctor none)
  | ["-"] => .ok (ctor none)
  | ["--", f] => .ok (ctor (some f))
  | [f] =>
    if f.startsWith "-" then .error s!"unknown flag: `{f}`"
    else .ok (ctor (some f))
  | _ => .error s!"`{sub}` accepts at most one input file argument"

private def parseManifestArg (sub : String) (rest : List String)
    (ctor : String → Command) : Except String Command :=
  match rest with
  | ["--", m] => .ok (ctor m)
  | [m] =>
    if m.startsWith "-" then .error s!"unknown flag: `{m}`"
    else .ok (ctor m)
  | [] => .error s!"`{sub}` requires a `<manifest.tsv>` argument"
  | _ => .error s!"`{sub}` accepts exactly one `<manifest.tsv>` argument"

/-- Parse CLI arguments into a typed `Command`. -/
def parseCliArgs (args : List String) : Except String Command :=
  match args with
  | [] | ["--help"] | ["-h"] | ["help"] => .ok .help
  | ["--version"] | ["-V"] => .ok .version
  | sub :: rest =>
    if rest.contains "--help" || rest.contains "-h" then
      .ok .help
    else
      match sub with
      | "decode" | "--decode" => parseSingleArg sub rest .decode
      | "encode" | "--encode" => parseSingleArg sub rest .encode
      | "frontmatter" => parseSingleArg sub rest .frontmatter
      | "parse" => parseSingleArg sub rest .parse
      | "json" => parseSingleArg sub rest .json
      | "emit" => parseSingleArg sub rest .emit
      | "validate" => parseSingleArg sub rest .validate
      | "batch-decode" => parseManifestArg sub rest .batchDecode
      | "batch-encode" => parseManifestArg sub rest .batchEncode
      | "batch-frontmatter" => parseManifestArg sub rest .batchFrontmatter
      | "batch-validate" => parseManifestArg sub rest .batchValidate
      | "batch-roundtrip" => parseManifestArg sub rest .batchRoundtrip
      | _ => .error s!"unknown subcommand: `{sub}`"

/-- Parse a single TSV manifest line (`<id>\t<filepath>`), skipping blank lines and stripping CR. -/
def parseManifestLine (line : String) : Option (String × String) :=
  let clean := if line.endsWith "\r" then (line.dropEnd 1).copy else line
  if clean.trimAscii.isEmpty then none
  else
    match clean.splitOn "\t" with
    | [] | [_] => none
    | cid :: rest => some (cid, String.intercalate "\t" rest)

/-- Encode one framed batch output record matching `tools/oracle.py`'s `_parse_batch_framed_stdout`:
    `===CASE <id> OK|ERR <utf8_byte_len>\n<exact UTF-8 bytes>\n`. -/
def formatBatchRecord (caseId : String) (ok : Bool) (payload : String) : ByteArray :=
  let status := if ok then "OK" else "ERR"
  let bodyBytes := payload.toUTF8
  let header := s!"===CASE {caseId} {status} {bodyBytes.size}\n"
  header.toUTF8 ++ bodyBytes ++ "\n".toUTF8

/-- Format a `FrontMatterDoc Value` as the exact JSON schema expected by `tools/oracle.py`. -/
def formatFrontMatterJson (doc : FrontMatterDoc Value) : String :=
  let obj := Lean.Json.mkObj [
    ("hasFrontMatter", .bool doc.hasFrontMatter),
    ("data", doc.data.toTaggedJson),
    ("body", .str doc.body),
    ("bodyStartLine", .num (Lean.JsonNumber.fromInt doc.bodyStartLine))
  ]
  obj.compress ++ "\n"

/-- Read all raw bytes from a stream without UTF-8 transcoding. -/
def readAllBytes (stream : IO.FS.Stream) : IO ByteArray := do
  let mut acc := ByteArray.empty
  repeat do
    let chunk ← stream.read 65536
    if chunk.isEmpty then
      break
    acc := acc ++ chunk
  pure acc

private def readInputBytes (file? : Option String) : IO (Except String ByteArray) := do
  match file? with
  | none =>
    try
      let stdin ← IO.getStdin
      let bytes ← readAllBytes stdin
      pure (.ok bytes)
    catch e =>
      pure (.error s!"failed to read stdin: {e}")
  | some path =>
    try
      let bytes ← IO.FS.readBinFile path
      pure (.ok bytes)
    catch e =>
      pure (.error s!"failed to read `{path}`: {e}")

private def handleDecode (bytes : ByteArray) : Except String String :=
  match Toml.parseBytes bytes with
  | .ok v => .ok (v.toTaggedJsonString ++ "\n")
  | .error e => .error (toString e)

private def handleEncode (bytes : ByteArray) : Except String String :=
  match String.fromUTF8? bytes with
  | none => .error "error[utf8] at 1:1: invalid UTF-8 byte sequence in JSON input"
  | some text =>
    match Value.fromTaggedJsonString text with
    | .error e => .error (toString e)
    | .ok v =>
      match Emit.emit v with
      | .ok out => .ok out
      | .error e => .error (toString e)

private def handleFrontMatter (bytes : ByteArray) : Except String String :=
  match FrontMatter.parseBytes bytes with
  | .ok doc => .ok (formatFrontMatterJson doc)
  | .error e => .error (toString e)

private def handleParse (bytes : ByteArray) : Except String String :=
  match Toml.parseBytes bytes with
  | .ok v => .ok (reprStr v ++ "\n")
  | .error e => .error (toString e)

private def handleJson (bytes : ByteArray) : Except String String :=
  match Toml.parseBytes bytes with
  | .ok v => .ok (v.toJson.compress ++ "\n")
  | .error e => .error (toString e)

private def handleEmit (bytes : ByteArray) : Except String String :=
  match Toml.parseBytes bytes with
  | .error e => .error (toString e)
  | .ok v =>
    match Emit.emit v with
    | .ok out => .ok out
    | .error e => .error (toString e)

private def handleValidate (bytes : ByteArray) : Except String String :=
  match Toml.parseBytes bytes with
  | .ok _ => .ok ""
  | .error e => .error (toString e)

private def runSingle (file? : Option String) (handler : ByteArray → Except String String) :
    IO UInt32 := do
  let stdout ← IO.getStdout
  let stderr ← IO.getStderr
  match ← readInputBytes file? with
  | .error msg =>
    stderr.putStrLn msg
    pure 1
  | .ok bytes =>
    match handler bytes with
    | .error errMsg =>
      stderr.putStrLn errMsg
      pure 1
    | .ok out =>
      if !out.isEmpty then
        stdout.write out.toUTF8
      stdout.flush
      pure 0

private def runBatch (manifestPath : String) (handler : ByteArray → Except String String) :
    IO UInt32 := do
  let stdout ← IO.getStdout
  let stderr ← IO.getStderr
  let manifestText ←
    try
      IO.FS.readFile manifestPath
    catch e =>
      stderr.putStrLn s!"failed to read manifest `{manifestPath}`: {e}"
      return 1
  for line in manifestText.splitOn "\n" do
    match parseManifestLine line with
    | none => pure ()
    | some (caseId, filePath) =>
      let record ←
        try
          let bytes ← IO.FS.readBinFile filePath
          match handler bytes with
          | .ok payload => pure (formatBatchRecord caseId true payload)
          | .error errMsg => pure (formatBatchRecord caseId false errMsg)
        catch e =>
          pure (formatBatchRecord caseId false s!"failed to read `{filePath}`: {e}")
      stdout.write record
  stdout.flush
  pure 0

/-- Main CLI entry point invoked by `Main.lean`. -/
def main (args : List String) : IO UInt32 := do
  let stdout ← IO.getStdout
  let stderr ← IO.getStderr
  match parseCliArgs args with
  | .error msg =>
    stderr.putStrLn s!"error: {msg}"
    stderr.putStrLn usage
    pure 2
  | .ok cmd =>
    match cmd with
    | .help =>
      stdout.putStrLn usage
      pure 0
    | .version =>
      stdout.putStrLn "toml-cli 0.1.0"
      pure 0
    | .decode f? => runSingle f? handleDecode
    | .encode f? => runSingle f? handleEncode
    | .frontmatter f? => runSingle f? handleFrontMatter
    | .parse f? => runSingle f? handleParse
    | .json f? => runSingle f? handleJson
    | .emit f? => runSingle f? handleEmit
    | .validate f? => runSingle f? handleValidate
    | .batchDecode m => runBatch m handleDecode
    | .batchEncode m => runBatch m handleEncode
    | .batchFrontmatter m => runBatch m handleFrontMatter
    | .batchValidate m => runBatch m handleValidate
    | .batchRoundtrip m => runBatch m handleEmit

end Toml.CLI
