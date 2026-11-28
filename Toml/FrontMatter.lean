/-
Copyright (c) 2026 Alok Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Toml.Error
import Toml.Value
import Toml.Parser

namespace Toml

universe u

/-- Raw split of a Markdown document into optional `+++` TOML front matter + verbatim body. -/
structure FrontMatterSplit where
  hasFrontMatter : Bool
  rawToml : Option String
  body : String
  /-- 1-based line number in the original file where `body` starts (`1` if no front matter). -/
  bodyStartLine : Nat
  hadBom : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Parsed Markdown front matter document parameterized by decoded metadata type `α`. -/
structure FrontMatterDoc (α : Type u) where
  hasFrontMatter : Bool
  data : α
  body : String
  bodyStartLine : Nat
  rawToml : Option String := none
  deriving Repr, BEq, Inhabited

namespace FrontMatter

/-- Split `text` into lines preserving original `\r\n`, `\n`, and `\r` line endings verbatim. -/
private def splitLinesKeepEnds (text : String) : Array String :=
  let bytes := text.toUTF8
  let rec go (i lineStart : Nat) (acc : Array String) : Array String :=
    if h : i < bytes.size then
      let b := bytes[i]
      if b == 0x0A then
        let endIdx := i + 1
        let line := String.fromUTF8! (bytes.extract lineStart endIdx)
        go endIdx endIdx (acc.push line)
      else if b == 0x0D then
        if h2 : i + 1 < bytes.size then
          if bytes[i + 1] == 0x0A then
            let line := String.fromUTF8! (bytes.extract lineStart (i + 2))
            go (i + 2) (i + 2) (acc.push line)
          else
            let line := String.fromUTF8! (bytes.extract lineStart (i + 1))
            go (i + 1) (i + 1) (acc.push line)
        else
          let line := String.fromUTF8! (bytes.extract lineStart (i + 1))
          go (i + 1) (i + 1) (acc.push line)
      else
        go (i + 1) lineStart acc
    else
      if lineStart < bytes.size then
        acc.push (String.fromUTF8! (bytes.extract lineStart bytes.size))
      else
        acc
  termination_by bytes.size - i
  go 0 0 #[]

private def stripOneEol (line : String) : String :=
  if line.endsWith "\r\n" then
    (line.dropEnd 2).copy
  else if line.endsWith "\n" || line.endsWith "\r" then
    (line.dropEnd 1).copy
  else
    line

private def rstripSpacesTabs (s : String) : String :=
  let bytes := s.toUTF8
  let rec findEnd (i : Nat) : Nat :=
    match i with
    | 0 => 0
    | i' + 1 =>
      let b := bytes[i']!
      if b == 0x20 || b == 0x09 then findEnd i'
      else i
  let endIdx := findEnd bytes.size
  if endIdx == bytes.size then s
  else String.fromUTF8! (bytes.extract 0 endIdx)

private def isDelimiter (line : String) : Bool :=
  rstripSpacesTabs (stripOneEol line) == "+++"

private def concatSlice (lines : Array String) (start stop : Nat) : String :=
  let rec go (i : Nat) (acc : String) : String :=
    if i < stop then
      match lines[i]? with
      | some l => go (i + 1) (acc ++ l)
      | none => acc
    else acc
  termination_by stop - i
  go start ""

private def findClosingLine (lines : Array String) (i : Nat) : Option Nat :=
  if h : i < lines.size then
    if isDelimiter lines[i] then some i
    else findClosingLine lines (i + 1)
  else none
termination_by lines.size - i

/-- Pure, parser-independent Hugo/Zola `+++` Markdown TOML front matter splitter.
    Matches `tools/oracle.py`'s `extract_toml_frontmatter_reference` byte-for-byte. -/
def split (input : String) : FrontMatterSplit :=
  let (hadBom, textNoBom) :=
    if input.startsWith "\uFEFF" then
      (true, (input.drop 1).copy)
    else
      (false, input)
  let lines := splitLinesKeepEnds textNoBom
  if lines.isEmpty then
    { hasFrontMatter := false, rawToml := none, body := "", bodyStartLine := 1, hadBom }
  else if !isDelimiter lines[0]! then
    { hasFrontMatter := false, rawToml := none, body := textNoBom, bodyStartLine := 1, hadBom }
  else
    match findClosingLine lines 1 with
    | none =>
      -- Unclosed `+++` is treated as ordinary Markdown.
      { hasFrontMatter := false, rawToml := none, body := textNoBom, bodyStartLine := 1, hadBom }
    | some closeIdx =>
      let rawToml := concatSlice lines 1 closeIdx
      let body := concatSlice lines (closeIdx + 1) lines.size
      { hasFrontMatter := true
        rawToml := some rawToml
        body
        bodyStartLine := closeIdx + 2
        hadBom }

/-- Extract and parse `+++` front matter using a supplied TOML parser function, shifting any
    parse error line numbers by `+1` to match the original Markdown file. -/
def parseWith (parser : String → Except TomlError Value) (input : String) :
    Except TomlError (FrontMatterDoc Value) := do
  let sp := split input
  if !sp.hasFrontMatter then
    pure {
      hasFrontMatter := false
      data := Value.emptyTable
      body := sp.body
      bodyStartLine := sp.bodyStartLine
      rawToml := none
    }
  else
    let raw := sp.rawToml.getD ""
    match parser raw with
    | .ok v =>
      pure {
        hasFrontMatter := true
        data := v
        body := sp.body
        bodyStartLine := sp.bodyStartLine
        rawToml := sp.rawToml
      }
    | .error e =>
      .error (e.shiftLine 1)

/-- Extract and parse `+++` Markdown TOML front matter into `FrontMatterDoc Value`. -/
def parse (input : String) (opts : ParseOptions := {}) :
    Except TomlError (FrontMatterDoc Value) :=
  parseWith (fun s => Parser.parse s opts) input

/-- Strictly decode raw UTF-8 bytes and parse `+++` Markdown TOML front matter. -/
def parseBytes (bytes : ByteArray) (opts : ParseOptions := {}) :
    Except TomlError (FrontMatterDoc Value) := do
  if bytes.size > opts.limits.maxInputBytes then
    throw (TomlError.mkAt .limit {} s!"input size ({bytes.size} bytes) exceeds maxInputBytes ({opts.limits.maxInputBytes})")
  match String.fromUTF8? bytes with
  | none => throw (TomlError.mkAt .utf8 {} "invalid UTF-8 byte sequence")
  | some text => parse text opts

/-- Extract, parse, and decode `+++` front matter metadata into typed `α` via `FromToml`. -/
def parseAs {α : Type u} [FromToml α] (input : String) (opts : ParseOptions := {}) :
    Except TomlError (FrontMatterDoc α) :=
  match parse input opts with
  | .error e => .error e
  | .ok doc =>
    match fromToml doc.data with
    | .error e => .error e
    | .ok decoded =>
      .ok {
        hasFrontMatter := doc.hasFrontMatter
        data := decoded
        body := doc.body
        bodyStartLine := doc.bodyStartLine
        rawToml := doc.rawToml
      }

end FrontMatter
end Toml
