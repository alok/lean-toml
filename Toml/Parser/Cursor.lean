/-
Copyright (c) 2026 Alok Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Toml.Error

namespace Toml.Parser

/-- Zero-copy cursor over a validated, LF-normalized TOML 1.0.0 UTF-8 string. -/
structure Cursor where
  src : String
  pos : String.Pos.Raw := ⟨0⟩
  line : Nat := 1
  col : Nat := 1
  deriving Inhabited

@[inline] def isWsByte (b : UInt8) : Bool :=
  b == 0x20 || b == 0x09

@[inline] def isAsciiDigitByte (b : UInt8) : Bool :=
  0x30 ≤ b && b ≤ 0x39

@[inline] def isBareKeyByte (b : UInt8) : Bool :=
  (0x61 ≤ b && b ≤ 0x7A) || (0x41 ≤ b && b ≤ 0x5A) ||
    (0x30 ≤ b && b ≤ 0x39) || b == 0x5F || b == 0x2D

@[inline] def hexDigitValByte? (b : UInt8) : Option Nat :=
  if 0x30 ≤ b && b ≤ 0x39 then some (b.toNat - 0x30)
  else if 0x41 ≤ b && b ≤ 0x46 then some (b.toNat - 0x41 + 10)
  else if 0x61 ≤ b && b ≤ 0x66 then some (b.toNat - 0x61 + 10)
  else none

private def formatHex2 (n : Nat) : String :=
  String.ofList (Nat.toDigits 16 n)

private def startsWithBytes (bytes : ByteArray) (pat : List UInt8) : Bool :=
  let rec go (i : Nat) : List UInt8 → Bool
    | [] => true
    | b :: bs => i < bytes.size && bytes.get! i == b && go (i + 1) bs
  go 0 pat

/-- Compute 1-based `(line, col)` for a byte offset in raw (pre-CRLF-normalized) `s` (cold error path). -/
private def posAtOffset (s : String) (target : Nat) : Pos :=
  let rec go (i line col : Nat) : Pos :=
    if hi : i < s.utf8ByteSize then
      if i >= target then { line, col, offset := target }
      else
        let b := s.getUTF8Byte ⟨i⟩ (by simpa [String.Pos.Raw.lt_iff, String.rawEndPos] using hi)
        if b == 0x0A then go (i + 1) (line + 1) 1
        else if b == 0x0D then
          if h2 : i + 1 < s.utf8ByteSize then
            if s.getUTF8Byte ⟨i + 1⟩ (by simpa [String.Pos.Raw.lt_iff, String.rawEndPos] using h2) == 0x0A then
              go (i + 2) (line + 1) 1
            else
              go (i + 1) line (col + 1)
          else
            go (i + 1) line (col + 1)
        else
          let col' := if (b &&& 0xC0) != 0x80 then col + 1 else col
          go (i + 1) line col'
    else
      { line, col, offset := target }
  termination_by s.utf8ByteSize - i
  go 0 1 1

/-- Validate TOML 1.0.0 character constraints across the entire UTF-8 string in one fast byte pass:
    - Reject prohibited control characters (`0x00–0x08`, `0x0B`, `0x0C`, `0x0E–0x1F`, `0x7F`).
    - Reject bare CR (`0x0D` not immediately followed by `0x0A`).
    Returns `(hasCr)` so CRLF normalization can skip allocation when no `0x0D` exists! -/
def validateTomlChars (s : String) : Except TomlError Bool :=
  let rec go (i : Nat) (hasCr : Bool) : Except TomlError Bool :=
    if hi : i < s.utf8ByteSize then
      let b := s.getUTF8Byte ⟨i⟩ (by simpa [String.Pos.Raw.lt_iff, String.rawEndPos] using hi)
      if b == 0x0A || b == 0x09 || (0x20 ≤ b && b ≤ 0x7E) || b >= 0x80 then
        go (i + 1) hasCr
      else if b == 0x0D then
        if h2 : i + 1 < s.utf8ByteSize then
          if s.getUTF8Byte ⟨i + 1⟩ (by simpa [String.Pos.Raw.lt_iff, String.rawEndPos] using h2) == 0x0A then
            go (i + 2) true
          else
            let p := posAtOffset s i
            .error (TomlError.mkAt .syntax p "bare carriage return (\\r) is forbidden in TOML 1.0.0 (only \\r\\n or \\n allowed)")
        else
          let p := posAtOffset s i
          .error (TomlError.mkAt .syntax p "bare carriage return (\\r) at end of input is forbidden in TOML 1.0.0")
      else
        let p := posAtOffset s i
        .error (TomlError.mkAt .syntax p
          s!"prohibited control character 0x{formatHex2 b.toNat} in TOML 1.0.0 input")
    else
      .ok hasCr
  termination_by s.utf8ByteSize - i
  go 0 false

/-- Normalize validated `\r\n` sequences to `\n` (only called when `validateTomlChars` saw a `\r`). -/
private def stripCrBeforeLf (s : String) : String :=
  let bytes := s.toUTF8
  let rec go (i : Nat) (out : ByteArray) : ByteArray :=
    if i < bytes.size then
      let b := bytes.get! i
      if b == 0x0D then go (i + 1) out
      else go (i + 1) (out.push b)
    else
      out
  termination_by bytes.size - i
  let clean := go 0 (ByteArray.emptyWithCapacity bytes.size)
  match String.fromUTF8? clean with
  | some str => str
  | none => s

/-- Validate raw UTF-8 `String` input (size limit, BOM option, control chars, bare CR) and
    normalize CRLF → LF. -/
def prepareString (input : String) (opts : ParseOptions) : Except TomlError String := do
  if input.utf8ByteSize > opts.limits.maxInputBytes then
    throw (TomlError.mkAt .limit {}
      s!"input size {input.utf8ByteSize} bytes exceeds maxInputBytes ({opts.limits.maxInputBytes})")
  let body ←
    if !input.isEmpty && (⟨0⟩ : String.Pos.Raw).get input == '\ufeff' then
      if opts.allowUtf8Bom then
        pure (String.Pos.Raw.extract input ((⟨0⟩ : String.Pos.Raw).next input) input.rawEndPos)
      else
        throw (TomlError.mkAt .syntax {} "UTF-8 BOM is not permitted in strict TOML 1.0.0 (set allowUtf8Bom := true to allow)")
    else
      pure input
  let hasCr ← validateTomlChars body
  if hasCr then return stripCrBeforeLf body else return body

/-- Validate raw `ByteArray` input (size limit, reject UTF-16/UTF-32 BOMs, UTF-8 BOM option,
    strict UTF-8 decoding, control chars, bare CR) and normalize CRLF → LF. -/
def prepareBytes (bytes : ByteArray) (opts : ParseOptions) : Except TomlError String := do
  if bytes.size > opts.limits.maxInputBytes then
    throw (TomlError.mkAt .limit {}
      s!"input size {bytes.size} bytes exceeds maxInputBytes ({opts.limits.maxInputBytes})")
  if startsWithBytes bytes [0x00, 0x00, 0xFE, 0xFF] ||
     startsWithBytes bytes [0xFF, 0xFE, 0x00, 0x00] ||
     startsWithBytes bytes [0xFE, 0xFF] ||
     startsWithBytes bytes [0xFF, 0xFE] then
    throw (TomlError.mkAt .utf8 {} "UTF-16/UTF-32 BOM detected; TOML 1.0.0 requires UTF-8 encoding")
  let slice ←
    if startsWithBytes bytes [0xEF, 0xBB, 0xBF] then
      if opts.allowUtf8Bom then
        pure (bytes.extract 3 bytes.size)
      else
        throw (TomlError.mkAt .syntax {} "UTF-8 BOM is not permitted in strict TOML 1.0.0 (set allowUtf8Bom := true to allow)")
    else
      pure bytes
  match String.fromUTF8? slice with
  | none => throw (TomlError.mkAt .utf8 {} "invalid UTF-8 byte sequence")
  | some s =>
    let hasCr ← validateTomlChars s
    if hasCr then return stripCrBeforeLf s else return s

namespace Cursor

@[inline] def mkAtStart (s : String) : Cursor :=
  { src := s, pos := ⟨0⟩, line := 1, col := 1 }

@[inline] def atEnd (c : Cursor) : Bool :=
  c.pos.byteIdx >= c.src.utf8ByteSize

@[inline] def remainingBytes (c : Cursor) : Nat :=
  c.src.utf8ByteSize - c.pos.byteIdx

@[inline] def toPos (c : Cursor) : Pos :=
  { line := c.line, col := c.col, offset := c.pos.byteIdx }

@[inline] def peekByte? (c : Cursor) : Option UInt8 :=
  if h : c.pos.byteIdx < c.src.utf8ByteSize then
    some (c.src.getUTF8Byte c.pos (by simpa [String.Pos.Raw.lt_iff, String.rawEndPos] using h))
  else
    none

@[inline] def peekByteAt? (c : Cursor) (delta : Nat) : Option UInt8 :=
  let idx := c.pos.byteIdx + delta
  if h : idx < c.src.utf8ByteSize then
    some (c.src.getUTF8Byte ⟨idx⟩ (by simpa [String.Pos.Raw.lt_iff, String.rawEndPos] using h))
  else
    none

@[inline] def startsWith (c : Cursor) (lit : String) : Bool :=
  let len := lit.utf8ByteSize
  c.pos.byteIdx + len ≤ c.src.utf8ByteSize &&
    String.Pos.Raw.substrEq c.src c.pos lit ⟨0⟩ len

@[inline] def advanceAscii (c : Cursor) (n : Nat) : Cursor :=
  { c with pos := ⟨c.pos.byteIdx + n⟩, col := c.col + n }

@[inline] def advanceNewline (c : Cursor) : Cursor :=
  { c with pos := ⟨c.pos.byteIdx + 1⟩, line := c.line + 1, col := 1 }

/-- Skip `[ \t]*` inline whitespace with zero allocations. -/
def skipWs (c : Cursor) : Cursor :=
  let startIdx := c.pos.byteIdx
  let rec go (i col : Nat) : Cursor :=
    if hi : i < c.src.utf8ByteSize then
      let b := c.src.getUTF8Byte ⟨i⟩ (by simpa [String.Pos.Raw.lt_iff, String.rawEndPos] using hi)
      if isWsByte b then go (i + 1) (col + 1)
      else if i == startIdx then c
      else { src := c.src, pos := ⟨i⟩, line := c.line, col }
    else if i == startIdx then c
    else { src := c.src, pos := ⟨i⟩, line := c.line, col }
  termination_by c.src.utf8ByteSize - i
  go startIdx c.col

/-- Skip `# comment` up to (but not consuming) `\n` or EOF. -/
def skipCommentIfPresent (c : Cursor) : Cursor :=
  match c.peekByte? with
  | some 0x23 => -- '#'
    let rec go (i col : Nat) : Cursor :=
      if hi : i < c.src.utf8ByteSize then
        let b := c.src.getUTF8Byte ⟨i⟩ (by simpa [String.Pos.Raw.lt_iff, String.rawEndPos] using hi)
        if b == 0x0A then { src := c.src, pos := ⟨i⟩, line := c.line, col }
        else
          let col' := if (b &&& 0xC0) != 0x80 then col + 1 else col
          go (i + 1) col'
      else
        { src := c.src, pos := ⟨i⟩, line := c.line, col }
    termination_by c.src.utf8ByteSize - i
    go (c.pos.byteIdx + 1) (c.col + 1)
  | _ => c

/-- Skip `(ws | newline | comment)*` (used between top-level expressions and inside arrays). -/
def skipWsNewlinesComments (c : Cursor) : Cursor :=
  let rec go (i line col : Nat) (inComment : Bool) : Cursor :=
    if hi : i < c.src.utf8ByteSize then
      let b := c.src.getUTF8Byte ⟨i⟩ (by simpa [String.Pos.Raw.lt_iff, String.rawEndPos] using hi)
      if inComment then
        if b == 0x0A then go (i + 1) (line + 1) 1 false
        else
          let col' := if (b &&& 0xC0) != 0x80 then col + 1 else col
          go (i + 1) line col' true
      else if b == 0x20 || b == 0x09 then
        go (i + 1) line (col + 1) false
      else if b == 0x0A then
        go (i + 1) (line + 1) 1 false
      else if b == 0x23 then
        go (i + 1) line (col + 1) true
      else
        { src := c.src, pos := ⟨i⟩, line, col }
    else
      { src := c.src, pos := ⟨i⟩, line, col }
  termination_by c.src.utf8ByteSize - i
  go c.pos.byteIdx c.line c.col false

/-- After a top-level key-value or header, skip `ws* ('#' ...)?` and require `\n` or EOF. -/
def expectLineEnd (c : Cursor) : Except TomlError Cursor :=
  let c1 := c.skipWs.skipCommentIfPresent
  match c1.peekByte? with
  | none => .ok c1
  | some 0x0A => .ok c1.advanceNewline
  | some _ =>
    .error (TomlError.mkAt .syntax c1.toPos "expected newline or end of document after expression")

/-- Read an exact `count`-digit Unicode hex escape (`\uXXXX` or `\UXXXXXXXX`), rejecting surrogates
    and out-of-range scalar values. -/
private def readUnicodeEscape (c : Cursor) (escPos : Pos) (count : Nat) :
    Except TomlError (Char × Cursor) := do
  let rec go (cur : Cursor) (rem acc : Nat) : Except TomlError (Nat × Cursor) :=
    match rem with
    | 0 => .ok (acc, cur)
    | rem' + 1 =>
      match cur.peekByte? with
      | some b =>
        match hexDigitValByte? b with
        | some d => go (cur.advanceAscii 1) rem' (acc * 16 + d)
        | none => .error (TomlError.mkAt .syntax cur.toPos "invalid hexadecimal digit in Unicode escape")
      | none => .error (TomlError.mkAt .syntax escPos "truncated Unicode escape sequence")
  let (cp, cEnd) ← go c count 0
  if (0xD800 ≤ cp && cp ≤ 0xDFFF) || cp > 0x10FFFF then
    throw (TomlError.mkAt .syntax escPos
      s!"invalid Unicode scalar value U+{formatHex2 cp} in escape sequence")
  return (Char.ofNat cp, cEnd)

/-- Scan a single-line basic string `"..."` right AFTER the opening `"`. -/
def readBasicStringAfterOpen (c : Cursor) (openPos : Pos) (maxBytes : Nat) :
    Except TomlError (String × Cursor) := do
  let rec scanClean (cur : Cursor) (remCap : Nat) : Except TomlError (String × Cursor) :=
    let startIdx := cur.pos.byteIdx
    let rec go (i col : Nat) : Except TomlError (Nat × Nat) :=
      if hi : i < cur.src.utf8ByteSize then
        let b := cur.src.getUTF8Byte ⟨i⟩ (by simpa [String.Pos.Raw.lt_iff, String.rawEndPos] using hi)
        if b == 0x22 || b == 0x5C || b == 0x0A then -- '"' or '\' or '\n'
          .ok (i, col)
        else
          let i' := i + 1
          if i' - startIdx > remCap then
            .error (TomlError.mkAt .limit openPos s!"string length exceeds limit ({maxBytes} bytes)")
          else
            let col' := if (b &&& 0xC0) != 0x80 then col + 1 else col
            go i' col'
      else
        .ok (i, col)
    termination_by cur.src.utf8ByteSize - i
    match go startIdx cur.col with
    | .error e => .error e
    | .ok (endIdx, endCol) =>
      .ok (String.Pos.Raw.extract cur.src ⟨startIdx⟩ ⟨endIdx⟩,
           { src := cur.src, pos := ⟨endIdx⟩, line := cur.line, col := endCol })

  let rec loop (cur : Cursor) (out : String) (fuel : Nat) : Except TomlError (String × Cursor) :=
    match fuel with
    | 0 => .error (TomlError.mkAt .syntax openPos "unterminated basic string")
    | fuel' + 1 =>
      match cur.peekByte? with
      | none => .error (TomlError.mkAt .syntax openPos "unterminated basic string")
      | some 0x22 => .ok (out, cur.advanceAscii 1) -- '"'
      | some 0x0A => .error (TomlError.mkAt .syntax cur.toPos "newline is not allowed inside single-line basic string")
      | some 0x5C => -- '\'
        let escPos := cur.toPos
        let c1 := cur.advanceAscii 1
        match c1.peekByte? with
        | none => .error (TomlError.mkAt .syntax escPos "unterminated escape sequence in basic string")
        | some eb =>
          let handleChar (ch : Char) (cNext : Cursor) : Except TomlError (String × Cursor) :=
            let out' := out.push ch
            if out'.utf8ByteSize > maxBytes then
              .error (TomlError.mkAt .limit openPos s!"string length exceeds limit ({maxBytes} bytes)")
            else
              loop cNext out' fuel'
          match eb with
          | 0x62 => handleChar (Char.ofNat 0x08) (c1.advanceAscii 1) -- \b
          | 0x74 => handleChar '\t' (c1.advanceAscii 1)              -- \t
          | 0x6E => handleChar '\n' (c1.advanceAscii 1)              -- \n
          | 0x66 => handleChar (Char.ofNat 0x0C) (c1.advanceAscii 1) -- \f
          | 0x72 => handleChar '\r' (c1.advanceAscii 1)              -- \r
          | 0x22 => handleChar '"' (c1.advanceAscii 1)               -- \"
          | 0x5C => handleChar '\\' (c1.advanceAscii 1)              -- \\
          | 0x75 => -- \uXXXX
            match readUnicodeEscape (c1.advanceAscii 1) escPos 4 with
            | .error e => .error e
            | .ok (ch, cAfter) => handleChar ch cAfter
          | 0x55 => -- \UXXXXXXXX
            match readUnicodeEscape (c1.advanceAscii 1) escPos 8 with
            | .error e => .error e
            | .ok (ch, cAfter) => handleChar ch cAfter
          | _ =>
            .error (TomlError.mkAt .syntax escPos
              s!"invalid escape sequence '\\{Char.ofNat eb.toNat}' in TOML 1.0.0 basic string")
      | some _ =>
        let remCap := maxBytes - out.utf8ByteSize
        match scanClean cur remCap with
        | .error e => .error e
        | .ok (slice, cAfter) =>
          if out.isEmpty && cAfter.peekByte? == some 0x22 then
            .ok (slice, cAfter.advanceAscii 1)
          else
            let out' := if out.isEmpty then slice else out ++ slice
            loop cAfter out' fuel'
  loop c "" (c.remainingBytes + 1)

/-- Scan a multiline basic string `"""..."""` right AFTER the opening `"""`. -/
def readMultilineBasicStringAfterOpen (c : Cursor) (openPos : Pos) (maxBytes : Nat) :
    Except TomlError (String × Cursor) := do
  -- Trim one immediate newline right after opening `"""`
  let c0 := if c.peekByte? == some 0x0A then c.advanceNewline else c
  let rec scanClean (cur : Cursor) (remCap : Nat) : Except TomlError (String × Cursor) :=
    let startIdx := cur.pos.byteIdx
    let rec go (i line col : Nat) : Except TomlError (Nat × Nat × Nat) :=
      if hi : i < cur.src.utf8ByteSize then
        let b := cur.src.getUTF8Byte ⟨i⟩ (by simpa [String.Pos.Raw.lt_iff, String.rawEndPos] using hi)
        if b == 0x22 || b == 0x5C then -- '"' or '\'
          .ok (i, line, col)
        else
          let i' := i + 1
          if i' - startIdx > remCap then
            .error (TomlError.mkAt .limit openPos s!"string length exceeds limit ({maxBytes} bytes)")
          else if b == 0x0A then
            go i' (line + 1) 1
          else
            let col' := if (b &&& 0xC0) != 0x80 then col + 1 else col
            go i' line col'
      else
        .ok (i, line, col)
    termination_by cur.src.utf8ByteSize - i
    match go startIdx cur.line cur.col with
    | .error e => .error e
    | .ok (endIdx, endLine, endCol) =>
      .ok (String.Pos.Raw.extract cur.src ⟨startIdx⟩ ⟨endIdx⟩,
           { src := cur.src, pos := ⟨endIdx⟩, line := endLine, col := endCol })

  let rec countQuotes (cur : Cursor) (acc : Nat) : Nat × Cursor :=
    if h : cur.pos.byteIdx < cur.src.utf8ByteSize then
      if cur.src.getUTF8Byte cur.pos (by simpa [String.Pos.Raw.lt_iff, String.rawEndPos] using h) == 0x22 then
        countQuotes (cur.advanceAscii 1) (acc + 1)
      else (acc, cur)
    else (acc, cur)
  termination_by cur.src.utf8ByteSize - cur.pos.byteIdx
  decreasing_by simp [advanceAscii]; omega

  let rec skipLineEndingTrim (cur : Cursor) : Cursor :=
    if h : cur.pos.byteIdx < cur.src.utf8ByteSize then
      let b := cur.src.getUTF8Byte cur.pos (by simpa [String.Pos.Raw.lt_iff, String.rawEndPos] using h)
      if b == 0x20 || b == 0x09 then skipLineEndingTrim (cur.advanceAscii 1)
      else if b == 0x0A then skipLineEndingTrim cur.advanceNewline
      else cur
    else cur
  termination_by cur.src.utf8ByteSize - cur.pos.byteIdx
  decreasing_by all_goals simp [advanceAscii, advanceNewline]; omega

  let rec loop (cur : Cursor) (out : String) (fuel : Nat) : Except TomlError (String × Cursor) :=
    match fuel with
    | 0 => .error (TomlError.mkAt .syntax openPos "unterminated multiline basic string")
    | fuel' + 1 =>
      match cur.peekByte? with
      | none => .error (TomlError.mkAt .syntax openPos "unterminated multiline basic string")
      | some 0x22 => -- '"'
        let (qCount, cAfterQ) := countQuotes cur 0
        if qCount == 1 then
          let out' := out.push '"'
          if out'.utf8ByteSize > maxBytes then
            .error (TomlError.mkAt .limit openPos s!"string length exceeds limit ({maxBytes} bytes)")
          else loop cAfterQ out' fuel'
        else if qCount == 2 then
          let out' := out ++ "\"\""
          if out'.utf8ByteSize > maxBytes then
            .error (TomlError.mkAt .limit openPos s!"string length exceeds limit ({maxBytes} bytes)")
          else loop cAfterQ out' fuel'
        else if qCount == 3 then
          .ok (out, cAfterQ)
        else if qCount == 4 then
          let out' := out.push '"'
          if out'.utf8ByteSize > maxBytes then
            .error (TomlError.mkAt .limit openPos s!"string length exceeds limit ({maxBytes} bytes)")
          else .ok (out', cAfterQ)
        else if qCount == 5 then
          let out' := out ++ "\"\""
          if out'.utf8ByteSize > maxBytes then
            .error (TomlError.mkAt .limit openPos s!"string length exceeds limit ({maxBytes} bytes)")
          else .ok (out', cAfterQ)
        else
          .error (TomlError.mkAt .syntax cur.toPos "too many consecutive '\"' characters in multiline basic string")
      | some 0x5C => -- '\'
        let escPos := cur.toPos
        let c1 := cur.advanceAscii 1
        match c1.peekByte? with
        | none => .error (TomlError.mkAt .syntax escPos "unterminated escape sequence in multiline basic string")
        | some eb =>
          if eb == 0x0A || eb == 0x20 || eb == 0x09 then
            -- Line-ending backslash: `\` ws* newline (ws | newline)*
            let cWs := c1.skipWs
            if cWs.peekByte? == some 0x0A then
              let cTrimmed := skipLineEndingTrim cWs.advanceNewline
              loop cTrimmed out fuel'
            else
              .error (TomlError.mkAt .syntax escPos
                "line-ending backslash in multiline basic string must be followed only by whitespace and newline")
          else
            let handleChar (ch : Char) (cNext : Cursor) : Except TomlError (String × Cursor) :=
              let out' := out.push ch
              if out'.utf8ByteSize > maxBytes then
                .error (TomlError.mkAt .limit openPos s!"string length exceeds limit ({maxBytes} bytes)")
              else
                loop cNext out' fuel'
            match eb with
            | 0x62 => handleChar (Char.ofNat 0x08) (c1.advanceAscii 1)
            | 0x74 => handleChar '\t' (c1.advanceAscii 1)
            | 0x6E => handleChar '\n' (c1.advanceAscii 1)
            | 0x66 => handleChar (Char.ofNat 0x0C) (c1.advanceAscii 1)
            | 0x72 => handleChar '\r' (c1.advanceAscii 1)
            | 0x22 => handleChar '"' (c1.advanceAscii 1)
            | 0x5C => handleChar '\\' (c1.advanceAscii 1)
            | 0x75 =>
              match readUnicodeEscape (c1.advanceAscii 1) escPos 4 with
              | .error e => .error e
              | .ok (ch, cAfter) => handleChar ch cAfter
            | 0x55 =>
              match readUnicodeEscape (c1.advanceAscii 1) escPos 8 with
              | .error e => .error e
              | .ok (ch, cAfter) => handleChar ch cAfter
            | _ =>
              .error (TomlError.mkAt .syntax escPos
                s!"invalid escape sequence '\\{Char.ofNat eb.toNat}' in TOML 1.0.0 multiline basic string")
      | some _ =>
        let remCap := maxBytes - out.utf8ByteSize
        match scanClean cur remCap with
        | .error e => .error e
        | .ok (slice, cAfter) =>
          let out' := if out.isEmpty then slice else out ++ slice
          loop cAfter out' fuel'
  loop c0 "" (c0.remainingBytes + 1)

/-- Scan a single-line literal string `'...'` right AFTER the opening `'`. -/
def readLiteralStringAfterOpen (c : Cursor) (openPos : Pos) (maxBytes : Nat) :
    Except TomlError (String × Cursor) := do
  let startIdx := c.pos.byteIdx
  let rec go (i col : Nat) : Except TomlError (Nat × Nat) :=
    if hi : i < c.src.utf8ByteSize then
      let b := c.src.getUTF8Byte ⟨i⟩ (by simpa [String.Pos.Raw.lt_iff, String.rawEndPos] using hi)
      if b == 0x27 then .ok (i, col) -- '\''
      else if b == 0x0A then
        .error (TomlError.mkAt .syntax { line := c.line, col, offset := i }
          "newline is not allowed inside single-line literal string")
      else
        let i' := i + 1
        if i' - startIdx > maxBytes then
          .error (TomlError.mkAt .limit openPos s!"string length exceeds limit ({maxBytes} bytes)")
        else
          let col' := if (b &&& 0xC0) != 0x80 then col + 1 else col
          go i' col'
    else
      .error (TomlError.mkAt .syntax openPos "unterminated literal string")
  termination_by c.src.utf8ByteSize - i
  let (endIdx, endCol) ← go startIdx c.col
  let val := String.Pos.Raw.extract c.src ⟨startIdx⟩ ⟨endIdx⟩
  return (val, { src := c.src, pos := ⟨endIdx + 1⟩, line := c.line, col := endCol + 1 })

/-- Scan a multiline literal string `'''...'''` right AFTER the opening `'''`. -/
def readMultilineLiteralStringAfterOpen (c : Cursor) (openPos : Pos) (maxBytes : Nat) :
    Except TomlError (String × Cursor) := do
  let c0 := if c.peekByte? == some 0x0A then c.advanceNewline else c
  let rec scanClean (cur : Cursor) (remCap : Nat) : Except TomlError (String × Cursor) :=
    let startIdx := cur.pos.byteIdx
    let rec go (i line col : Nat) : Except TomlError (Nat × Nat × Nat) :=
      if hi : i < cur.src.utf8ByteSize then
        let b := cur.src.getUTF8Byte ⟨i⟩ (by simpa [String.Pos.Raw.lt_iff, String.rawEndPos] using hi)
        if b == 0x27 then .ok (i, line, col)
        else
          let i' := i + 1
          if i' - startIdx > remCap then
            .error (TomlError.mkAt .limit openPos s!"string length exceeds limit ({maxBytes} bytes)")
          else if b == 0x0A then
            go i' (line + 1) 1
          else
            let col' := if (b &&& 0xC0) != 0x80 then col + 1 else col
            go i' line col'
      else
        .ok (i, line, col)
    termination_by cur.src.utf8ByteSize - i
    match go startIdx cur.line cur.col with
    | .error e => .error e
    | .ok (endIdx, endLine, endCol) =>
      .ok (String.Pos.Raw.extract cur.src ⟨startIdx⟩ ⟨endIdx⟩,
           { src := cur.src, pos := ⟨endIdx⟩, line := endLine, col := endCol })

  let rec countTicks (cur : Cursor) (acc : Nat) : Nat × Cursor :=
    if h : cur.pos.byteIdx < cur.src.utf8ByteSize then
      if cur.src.getUTF8Byte cur.pos (by simpa [String.Pos.Raw.lt_iff, String.rawEndPos] using h) == 0x27 then
        countTicks (cur.advanceAscii 1) (acc + 1)
      else (acc, cur)
    else (acc, cur)
  termination_by cur.src.utf8ByteSize - cur.pos.byteIdx
  decreasing_by simp [advanceAscii]; omega

  let rec loop (cur : Cursor) (out : String) (fuel : Nat) : Except TomlError (String × Cursor) :=
    match fuel with
    | 0 => .error (TomlError.mkAt .syntax openPos "unterminated multiline literal string")
    | fuel' + 1 =>
      match cur.peekByte? with
      | none => .error (TomlError.mkAt .syntax openPos "unterminated multiline literal string")
      | some 0x27 =>
        let (qCount, cAfterQ) := countTicks cur 0
        if qCount == 1 then
          let out' := out.push '\''
          if out'.utf8ByteSize > maxBytes then
            .error (TomlError.mkAt .limit openPos s!"string length exceeds limit ({maxBytes} bytes)")
          else loop cAfterQ out' fuel'
        else if qCount == 2 then
          let out' := out ++ "''"
          if out'.utf8ByteSize > maxBytes then
            .error (TomlError.mkAt .limit openPos s!"string length exceeds limit ({maxBytes} bytes)")
          else loop cAfterQ out' fuel'
        else if qCount == 3 then
          .ok (out, cAfterQ)
        else if qCount == 4 then
          let out' := out.push '\''
          if out'.utf8ByteSize > maxBytes then
            .error (TomlError.mkAt .limit openPos s!"string length exceeds limit ({maxBytes} bytes)")
          else .ok (out', cAfterQ)
        else if qCount == 5 then
          let out' := out ++ "''"
          if out'.utf8ByteSize > maxBytes then
            .error (TomlError.mkAt .limit openPos s!"string length exceeds limit ({maxBytes} bytes)")
          else .ok (out', cAfterQ)
        else
          .error (TomlError.mkAt .syntax cur.toPos "too many consecutive '\'' characters in multiline literal string")
      | some _ =>
        let remCap := maxBytes - out.utf8ByteSize
        match scanClean cur remCap with
        | .error e => .error e
        | .ok (slice, cAfter) =>
          let out' := if out.isEmpty then slice else out ++ slice
          loop cAfter out' fuel'
  loop c0 "" (c0.remainingBytes + 1)

/-- Read a single TOML 1.0.0 key segment (bare `[A-Za-z0-9_-]+`, single-line `"..."`, or
    single-line `'...'`). Rejects multiline strings as keys and enforces `maxKeyBytes`. -/
def readKeySegment (c : Cursor) (maxKeyBytes : Nat) : Except TomlError (String × Cursor) := do
  let startPos := c.toPos
  match c.peekByte? with
  | none => throw (TomlError.mkAt .syntax startPos "expected TOML key, reached end of input")
  | some 0x22 => -- '"'
    if c.startsWith "\"\"\"" then
      throw (TomlError.mkAt .syntax startPos "multiline basic string is not allowed as a TOML key")
    readBasicStringAfterOpen (c.advanceAscii 1) startPos maxKeyBytes
  | some 0x27 => -- '\''
    if c.startsWith "'''" then
      throw (TomlError.mkAt .syntax startPos "multiline literal string is not allowed as a TOML key")
    readLiteralStringAfterOpen (c.advanceAscii 1) startPos maxKeyBytes
  | some b =>
    if !isBareKeyByte b then
      throw (TomlError.mkAt .syntax startPos s!"invalid start character for TOML key")
    let startIdx := c.pos.byteIdx
    let rec go (i col : Nat) : Except TomlError (Nat × Nat) :=
      if hi : i < c.src.utf8ByteSize then
        let kb := c.src.getUTF8Byte ⟨i⟩ (by simpa [String.Pos.Raw.lt_iff, String.rawEndPos] using hi)
        if isBareKeyByte kb then
          let i' := i + 1
          if i' - startIdx > maxKeyBytes then
            .error (TomlError.mkAt .limit startPos s!"key length exceeds maxKeyBytes ({maxKeyBytes})")
          else
            go i' (col + 1)
        else
          .ok (i, col)
      else
        .ok (i, col)
    termination_by c.src.utf8ByteSize - i
    let (endIdx, endCol) ← go (startIdx + 1) (c.col + 1)
    if endIdx - startIdx > maxKeyBytes then
      throw (TomlError.mkAt .limit startPos s!"key length exceeds maxKeyBytes ({maxKeyBytes})")
    return (String.Pos.Raw.extract c.src ⟨startIdx⟩ ⟨endIdx⟩,
            { src := c.src, pos := ⟨endIdx⟩, line := c.line, col := endCol })

/-- Read a dotted TOML key path `key (ws* '.' ws* key)*`, enforcing `maxDepth` on key segments. -/
def readKeyPath (c : Cursor) (limits : ParseLimits) : Except TomlError (List String × Cursor) := do
  let (first, c1) ← c.readKeySegment limits.maxKeyBytes
  let rec go (cur : Cursor) (revAcc : List String) (segCount : Nat) (fuel : Nat) :
      Except TomlError (List String × Cursor) :=
    match fuel with
    | 0 => .error (TomlError.mkAt .syntax cur.toPos "unterminated dotted key")
    | fuel' + 1 =>
      let curWs := cur.skipWs
      if curWs.peekByte? == some 0x2E then -- '.'
        if segCount >= limits.maxDepth then
          .error (TomlError.mkAt .limit curWs.toPos
            s!"dotted key depth exceeds maxDepth ({limits.maxDepth})")
        else
          let curNext := (curWs.advanceAscii 1).skipWs
          match curNext.readKeySegment limits.maxKeyBytes with
          | .error e => .error e
          | .ok (seg, curAfter) =>
            go curAfter (seg :: revAcc) (segCount + 1) fuel'
      else
        .ok (revAcc.reverse, cur)
  go c1 [first] 1 (c1.remainingBytes + 1)

end Cursor
end Toml.Parser
