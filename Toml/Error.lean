/-
Copyright (c) 2026 Alok Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

namespace Toml

/-- 1-based line and column (Unicode scalar values), plus 0-based UTF-8 byte offset. -/
structure Pos where
  line : Nat := 1
  col : Nat := 1
  offset : Nat := 0
  deriving Repr, BEq, DecidableEq, Inhabited

instance : ToString Pos where
  toString p := s!"{p.line}:{p.col}"

/-- Half-open source span `[start, stop)`. -/
structure Span where
  start : Pos := {}
  stop : Pos := {}
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Classification of TOML processing diagnostics. -/
inductive ErrorKind where
  | utf8
  | syntax
  | redefinition
  | range
  | limit
  | decode
  | serialize
  deriving Repr, BEq, DecidableEq, Inhabited

namespace ErrorKind

def label : ErrorKind → String
  | .utf8 => "utf8"
  | .syntax => "syntax"
  | .redefinition => "redefinition"
  | .range => "range"
  | .limit => "limit"
  | .decode => "decode"
  | .serialize => "serialize"

end ErrorKind

/-- Rich structured diagnostic with optional source span, dotted key path, and error class. -/
structure TomlError where
  kind : ErrorKind := .syntax
  message : String
  pos : Pos := {}
  span : Option Span := none
  path : List String := []
  deriving Repr, BEq, Inhabited

/-- Resource and DoS protection limits enforced across decoding and parsing. -/
structure ParseLimits where
  maxInputBytes : Nat := 16 * 1024 * 1024
  maxDepth : Nat := 128
  maxNodes : Nat := 250_000
  maxStringBytes : Nat := 4 * 1024 * 1024
  maxKeyBytes : Nat := 4096
  deriving Repr, BEq, DecidableEq, Inhabited

namespace ParseLimits

def default : ParseLimits := {}

def strict : ParseLimits := {
  maxInputBytes := 1 * 1024 * 1024
  maxDepth := 32
  maxNodes := 10_000
  maxStringBytes := 256 * 1024
  maxKeyBytes := 1024
}

def permissive : ParseLimits := {
  maxInputBytes := 128 * 1024 * 1024
  maxDepth := 512
  maxNodes := 5_000_000
  maxStringBytes := 32 * 1024 * 1024
  maxKeyBytes := 65_536
}

end ParseLimits

/-- Options controlling TOML 1.0.0 parsing. -/
structure ParseOptions where
  /-- Enforce TOML 1.0.0 signed 64-bit integer range `[-2^63, 2^63 - 1]`. -/
  checkInt64Range : Bool := true
  /-- Allow a leading UTF-8 BOM (`EF BB BF`); strict TOML 1.0.0 rejects BOM by default. -/
  allowUtf8Bom : Bool := false
  /-- Resource and DoS limits. -/
  limits : ParseLimits := {}
  deriving Repr, BEq, DecidableEq, Inhabited

namespace TomlError

/-- Construct a `TomlError` anchored at a single source position. -/
def mkAt (kind : ErrorKind) (pos : Pos) (message : String) : TomlError :=
  { kind, message, pos, span := some { start := pos, stop := pos } }

/-- Construct a `TomlError` covering a half-open source span. -/
def mkSpan (kind : ErrorKind) (span : Span) (message : String) : TomlError :=
  { kind, message, pos := span.start, span := some span }

/-- Prepend a key or index path segment to a decoding error path. -/
def withPath (e : TomlError) (segment : String) : TomlError :=
  { e with path := segment :: e.path }

/-- Shift 1-based line numbers by `delta` (used by `FrontMatter` to align errors with `.md` files). -/
def shiftLine (e : TomlError) (delta : Nat) : TomlError :=
  let shiftPos (p : Pos) : Pos := { p with line := p.line + delta }
  let span' := e.span.map fun sp => { start := shiftPos sp.start, stop := shiftPos sp.stop }
  { e with pos := shiftPos e.pos, span := span' }

/-- Format a TOML path (e.g. `["package", "dependencies", "foo"]` → `"package.dependencies.foo"`). -/
def formatPath (segments : List String) : String :=
  String.intercalate "." segments

private def repeatChar (c : Char) (n : Nat) : String :=
  String.ofList (List.replicate n c)

private def getSourceLine? (source : String) (lineNum : Nat) : Option String :=
  if lineNum == 0 then
    none
  else
    let lines := source.splitOn "\n"
    match lines[lineNum - 1]? with
    | none => none
    | some line =>
      if line.endsWith "\r" then
        some (line.dropEnd 1).copy
      else
        some line

/-- Render a human-friendly diagnostic, optionally including a source snippet and caret marker. -/
def pretty (e : TomlError) (source : Option String := none)
    (fileName : Option String := none) : String :=
  let loc := match fileName with
    | some name => s!"{name}:{e.pos}"
    | none => s!"{e.pos}"
  let pathSuffix :=
    if e.path.isEmpty then "" else s!" (at `{formatPath e.path}`)"
  let header := s!"error[{e.kind.label}] at {loc}{pathSuffix}: {e.message}"
  match source with
  | none => header
  | some src =>
    match getSourceLine? src e.pos.line with
    | none => header
    | some lineText =>
      let lineStr := toString e.pos.line
      let pad := repeatChar ' ' lineStr.length
      let colIdx := if e.pos.col > 0 then e.pos.col - 1 else 0
      let caretWidth := match e.span with
        | some sp =>
          if sp.start.line == sp.stop.line && sp.stop.col > sp.start.col then
            sp.stop.col - sp.start.col
          else 1
        | none => 1
      let caretPad := repeatChar ' ' colIdx
      let carets := repeatChar '^' caretWidth
      s!"{header}\n{pad} |\n{lineStr} | {lineText}\n{pad} | {caretPad}{carets}"

end TomlError

instance : ToString TomlError where
  toString e :=
    let pathSuffix :=
      if e.path.isEmpty then "" else s!" (at `{TomlError.formatPath e.path}`)"
    s!"error[{e.kind.label}] at {e.pos}{pathSuffix}: {e.message}"

end Toml
