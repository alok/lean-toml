/-
Copyright (c) 2026 Alok Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Toml.Error
import Toml.Value
import Toml.Parser.Cursor

namespace Toml.Parser

private def int64Min : Int := -9223372036854775808
private def int64Max : Int :=  9223372036854775807

@[inline] private def isScalarDelimByte (b : UInt8) : Bool :=
  b == 0x20 || b == 0x09 || b == 0x0A || b == 0x23 ||
    b == 0x2C || b == 0x5D || b == 0x7D -- ' ', '\t', '\n', '#', ',', ']', '}'

/-- Check whether byte slice `s[start..start+10)` has shape `dddd-dd-dd`. -/
private def isDatePrefix10 (s : String) (start : Nat) : Bool :=
  if start + 10 > s.utf8ByteSize then false
  else
    let b (off : Nat) : UInt8 :=
      if h : start + off < s.utf8ByteSize then
        s.getUTF8Byte ⟨start + off⟩ (by simpa [String.Pos.Raw.lt_iff, String.rawEndPos] using h)
      else 0
    isAsciiDigitByte (b 0) && isAsciiDigitByte (b 1) &&
      isAsciiDigitByte (b 2) && isAsciiDigitByte (b 3) &&
      b 4 == 0x2D &&
      isAsciiDigitByte (b 5) && isAsciiDigitByte (b 6) &&
      b 7 == 0x2D &&
      isAsciiDigitByte (b 8) && isAsciiDigitByte (b 9)

/-- Scan an unquoted scalar token, allowing the single RFC 3339 space `0x20` separator
    between `YYYY-MM-DD` and a following digit `HH:...` for space-separated datetimes. -/
private def scanScalarToken (c : Cursor) (maxBytes : Nat) : Except TomlError (String × Cursor) := do
  let startIdx := c.pos.byteIdx
  let startPos := c.toPos
  let rec scanToDelim (i col : Nat) : Except TomlError (Nat × Nat) :=
    if hi : i < c.src.utf8ByteSize then
      let b := c.src.getUTF8Byte ⟨i⟩ (by simpa [String.Pos.Raw.lt_iff, String.rawEndPos] using hi)
      if isScalarDelimByte b then
        .ok (i, col)
      else
        let i' := i + 1
        if i' - startIdx > maxBytes then
          .error (TomlError.mkAt .limit startPos s!"scalar token exceeds maxStringBytes ({maxBytes})")
        else
          let col' := if (b &&& 0xC0) != 0x80 then col + 1 else col
          scanToDelim i' col'
    else
      .ok (i, col)
  termination_by c.src.utf8ByteSize - i
  let (end1, col1) ← scanToDelim startIdx c.col
  -- Check for RFC 3339 / TOML 1.0.0 space-separated datetime: `YYYY-MM-DD HH:...`
  if end1 - startIdx == 10 && isDatePrefix10 c.src startIdx then
    if hSp : end1 + 1 < c.src.utf8ByteSize then
      let bSp := c.src.getUTF8Byte ⟨end1⟩ (by
        have : end1 < c.src.utf8ByteSize := by omega
        simpa [String.Pos.Raw.lt_iff, String.rawEndPos] using this)
      let bNext := c.src.getUTF8Byte ⟨end1 + 1⟩ (by simpa [String.Pos.Raw.lt_iff, String.rawEndPos] using hSp)
      if bSp == 0x20 && isAsciiDigitByte bNext then
        let (end2, col2) ← scanToDelim (end1 + 1) (col1 + 1)
        return (String.Pos.Raw.extract c.src ⟨startIdx⟩ ⟨end2⟩,
                { src := c.src, pos := ⟨end2⟩, line := c.line, col := col2 })
      else
        return (String.Pos.Raw.extract c.src ⟨startIdx⟩ ⟨end1⟩,
                { src := c.src, pos := ⟨end1⟩, line := c.line, col := col1 })
    else
      return (String.Pos.Raw.extract c.src ⟨startIdx⟩ ⟨end1⟩,
              { src := c.src, pos := ⟨end1⟩, line := c.line, col := col1 })
  else
    return (String.Pos.Raw.extract c.src ⟨startIdx⟩ ⟨end1⟩,
            { src := c.src, pos := ⟨end1⟩, line := c.line, col := col1 })

private def int64MaxNat : Nat := 9223372036854775807

/-- Parse a prefixed unsigned integer (`0x`, `0o`, `0b`) enforcing TOML 1.0.0 underscore rules
    (every `_` must sit between two valid digits in the given base). Short-circuits BigNat
    accumulation on Int64 overflow (while still validating remaining syntax) to prevent O(N²) DoS. -/
private def parseRadixInt (digits : String) (base : Nat) (pos : Pos) (opts : ParseOptions) :
    Except TomlError Value := do
  let n := digits.utf8ByteSize
  if n == 0 then
    throw (TomlError.mkAt .syntax pos "missing digits after radix prefix")
  let digitVal? (b : UInt8) : Option Nat :=
    match hexDigitValByte? b with
    | some d => if d < base then some d else none
    | none => none
  let rec go (i : Nat) (acc : Nat) (overflowed prevUnderscore started : Bool) :
      Except TomlError (Nat × Bool) :=
    if hi : i < digits.utf8ByteSize then
      let b := digits.getUTF8Byte ⟨i⟩ (by simpa [String.Pos.Raw.lt_iff, String.rawEndPos] using hi)
      if b == 0x5F then -- '_'
        if !started || prevUnderscore then
          .error (TomlError.mkAt .syntax pos "invalid '_' placement in integer literal")
        else
          go (i + 1) acc overflowed true started
      else
        match digitVal? b with
        | some d =>
          if opts.checkInt64Range && overflowed then
            go (i + 1) acc true false true
          else
            let acc' := acc * base + d
            let ov' := opts.checkInt64Range && acc' > int64MaxNat
            go (i + 1) acc' ov' false true
        | none => .error (TomlError.mkAt .syntax pos s!"invalid digit in base-{base} integer literal")
    else
      if !started || prevUnderscore then
        .error (TomlError.mkAt .syntax pos "trailing '_' or missing digits in integer literal")
      else
        .ok (acc, overflowed)
  termination_by digits.utf8ByteSize - i
  let (val, overflowed) ← go 0 0 false false false
  if opts.checkInt64Range && overflowed then
    throw (TomlError.mkAt .range pos s!"integer literal exceeds signed 64-bit range")
  return .int (Int.ofNat val)

/-- Validate a decimal digit sequence with TOML 1.0.0 underscore rules, returning the
    underscore-stripped digit string. If `forbidLeadingZero = true`, rejects `00`, `01`, `0_0`, etc. -/
private def validateDecDigits (s : String) (start stop : Nat) (forbidLeadingZero : Bool) (pos : Pos) :
    Except TomlError String := do
  if start >= stop then
    throw (TomlError.mkAt .syntax pos "missing digits in numeric literal")
  let bAt (i : Nat) : UInt8 :=
    if h : i < s.utf8ByteSize then
      s.getUTF8Byte ⟨i⟩ (by simpa [String.Pos.Raw.lt_iff, String.rawEndPos] using h)
    else 0
  let first := bAt start
  if !isAsciiDigitByte first then
    throw (TomlError.mkAt .syntax pos "numeric literal segment must begin with an ASCII digit")
  if forbidLeadingZero && first == 0x30 && stop - start > 1 then
    throw (TomlError.mkAt .syntax pos "leading zeros are forbidden in TOML 1.0.0 decimal numbers")
  let rec go (i : Nat) (prevUnder : Bool) (out : ByteArray) : Except TomlError ByteArray :=
    if i < stop then
      let b := bAt i
      if b == 0x5F then
        if prevUnder then
          .error (TomlError.mkAt .syntax pos "consecutive underscores '__' are forbidden in numbers")
        else
          go (i + 1) true out
      else if isAsciiDigitByte b then
        go (i + 1) false (out.push b)
      else
        .error (TomlError.mkAt .syntax pos "invalid character in numeric literal")
    else
      if prevUnder then
        .error (TomlError.mkAt .syntax pos "trailing underscore '_' is forbidden in numbers")
      else
        .ok out
  termination_by stop - i
  let clean ← go start false (ByteArray.emptyWithCapacity (stop - start))
  match String.fromUTF8? clean with
  | some str => return str
  | none => throw (TomlError.mkAt .syntax pos "internal error decoding numeric digits")

/-- Parse decimal integer or float literal (already excluded booleans, `inf`/`nan`, radices, and
    temporals). Enforces exact TOML 1.0.0 leading-zero, underscore, dot, exponent, Int64, and
    DoS-safe float exponent rules. -/
private def parseDecIntOrFloat (tok : String) (pos : Pos) (opts : ParseOptions) :
    Except TomlError Value := do
  let n := tok.utf8ByteSize
  if n == 0 then
    throw (TomlError.mkAt .syntax pos "empty scalar token")
  let bAt (i : Nat) : UInt8 :=
    if h : i < tok.utf8ByteSize then
      tok.getUTF8Byte ⟨i⟩ (by simpa [String.Pos.Raw.lt_iff, String.rawEndPos] using h)
    else 0
  let (isNeg, bodyStart) :=
    match bAt 0 with
    | 0x2D => (true, 1)  -- '-'
    | 0x2B => (false, 1) -- '+'
    | _    => (false, 0)
  if bodyStart >= n then
    throw (TomlError.mkAt .syntax pos s!"invalid numeric literal '{tok}'")

  -- Find optional '.' and optional 'e'/'E'
  let rec findParts (i : Nat) (dot? exp? : Option Nat) : Except TomlError (Option Nat × Option Nat) :=
    if i < n then
      let b := bAt i
      if b == 0x2E then -- '.'
        match dot?, exp? with
        | none, none => findParts (i + 1) (some i) exp?
        | _, _ => .error (TomlError.mkAt .syntax pos s!"invalid '.' in numeric literal '{tok}'")
      else if b == 0x65 || b == 0x45 then -- 'e' or 'E'
        match exp? with
        | none => findParts (i + 1) dot? (some i)
        | some _ => .error (TomlError.mkAt .syntax pos s!"duplicate exponent in float literal '{tok}'")
      else
        findParts (i + 1) dot? exp?
    else
      .ok (dot?, exp?)
  termination_by n - i

  let (dot?, exp?) ← findParts bodyStart none none
  match dot?, exp? with
  | none, none =>
    -- Decimal integer (short-circuit >19 digits under Int64 range to prevent O(N²) BigNat DoS)
    let cleanDigits ← validateDecDigits tok bodyStart n true pos
    if opts.checkInt64Range && cleanDigits.length > 19 then
      throw (TomlError.mkAt .range pos s!"integer literal exceeds signed 64-bit range")
    let mag := cleanDigits.foldl (init := (0 : Nat)) fun acc c => acc * 10 + (c.val.toNat - 0x30)
    let val : Int := if isNeg then -(Int.ofNat mag) else Int.ofNat mag
    if opts.checkInt64Range && (val < int64Min || val > int64Max) then
      throw (TomlError.mkAt .range pos s!"integer literal '{tok}' exceeds signed 64-bit range")
    return .int val
  | _, _ =>
    -- Float literal
    let intStop := match dot?, exp? with
      | some d, _ => d
      | none, some e => e
      | none, none => n
    let intDigits ← validateDecDigits tok bodyStart intStop true pos
    let fracDigits? ← match dot? with
      | none => pure none
      | some d =>
        let fracStop := exp?.getD n
        let fd ← validateDecDigits tok (d + 1) fracStop false pos
        pure (some fd)
    let expParts? ← match exp? with
      | none => pure none
      | some e =>
        let eStart0 := e + 1
        if eStart0 >= n then
          throw (TomlError.mkAt .syntax pos s!"missing exponent digits in float literal '{tok}'")
        let (expNeg, eStart) :=
          match bAt eStart0 with
          | 0x2D => (true, eStart0 + 1)
          | 0x2B => (false, eStart0 + 1)
          | _    => (false, eStart0)
        let ed ← validateDecDigits tok eStart n false pos
        pure (some (expNeg, ed))

    -- Check if mantissa is all zeros (for `-0.0` sign bit preservation and `0e99999999 = 0.0`)
    let mantAllZero :=
      intDigits.all (· == '0') && (fracDigits?.map (·.all (· == '0')) |>.getD true)
    if mantAllZero then
      return .float (if isNeg then FloatFmt.negZero else 0.0)

    -- Compute exact base-10 scientific exponent `effExp` and clamp overflows/underflows in O(N)
    let mantSciOffset : Int :=
      if intDigits.all (· == '0') then
        match fracDigits? with
        | some fd =>
          let leadingZeros := (fd.takeWhile (· == '0')).copy.length
          Int.negOfNat (leadingZeros + 1)
        | none => 0
      else
        Int.ofNat (intDigits.length - 1)

    let signedExp : Int ←
      match expParts? with
      | some (expNeg, ed) =>
        let edTrim := (ed.dropWhile (· == '0')).copy
        if edTrim.length > 8 then
          if expNeg then
            return .float (if isNeg then FloatFmt.negZero else 0.0)
          else
            return .float (if isNeg then FloatFmt.negInf else FloatFmt.posInf)
        else
          let expMag := edTrim.foldl (init := 0) fun acc c => acc * 10 + (c.val.toNat - 0x30)
          pure (if expNeg then Int.negOfNat expMag else Int.ofNat expMag)
      | none => pure 0

    let effExp := mantSciOffset + signedExp
    if effExp > 400 then
      return .float (if isNeg then FloatFmt.negInf else FloatFmt.posInf)
    else if effExp < -400 then
      return .float (if isNeg then FloatFmt.negZero else 0.0)

    -- Cap significant digits at 800 + sticky digit (every exact IEEE 754 binary64 midpoint has
    -- ≤ 768 significant decimal digits, so this is bit-for-bit exact AND prevents O(N²) BigNat DoS)
    let allDigits := match fracDigits? with
      | some fd => intDigits ++ fd
      | none => intDigits
    let sigDigits := (allDigits.dropWhile (· == '0')).copy
    let boundedSig :=
      if sigDigits.length ≤ 800 then
        sigDigits
      else
        let head := (sigDigits.take 800).copy
        let tail := (sigDigits.drop 800).copy
        if tail.any (· != '0') then head ++ "1" else head
    let signStr := if isNeg then "-" else ""
    let leadDigit := (boundedSig.take 1).copy
    let restDigits := (boundedSig.drop 1).copy
    let mantStr := if restDigits.isEmpty then leadDigit else leadDigit ++ "." ++ restDigits
    let cleanFloat := signStr ++ mantStr ++ "e" ++ toString effExp
    match FloatFmt.parseFloat? cleanFloat with
    | some f =>
      if isNeg && f == 0.0 then return .float FloatFmt.negZero
      else return .float f
    | none =>
      throw (TomlError.mkAt .syntax pos s!"invalid float literal '{tok}'")

/-- Parse an unquoted TOML 1.0.0 scalar value (bool, int, float, or temporal). -/
def parseUnquotedScalar (c : Cursor) (opts : ParseOptions) : Except TomlError (Value × Cursor) := do
  let pos := c.toPos
  let (tok, cAfter) ← scanScalarToken c opts.limits.maxStringBytes
  if tok.isEmpty then
    throw (TomlError.mkAt .syntax pos "expected TOML value")

  -- 1. Booleans (lowercase only)
  if tok == "true" then return (.bool true, cAfter)
  if tok == "false" then return (.bool false, cAfter)

  -- 2. Special floats (lowercase only)
  if tok == "inf" || tok == "+inf" then return (.float FloatFmt.posInf, cAfter)
  if tok == "-inf" then return (.float FloatFmt.negInf, cAfter)
  if tok == "nan" || tok == "+nan" || tok == "-nan" then return (.float FloatFmt.nan, cAfter)

  -- 3. Prefixed integers (lowercase 0x / 0o / 0b ONLY, no sign prefix!)
  if tok.startsWith "0x" then
    let v ← parseRadixInt (tok.drop 2).copy 16 pos opts
    return (v, cAfter)
  if tok.startsWith "0o" then
    let v ← parseRadixInt (tok.drop 2).copy 8 pos opts
    return (v, cAfter)
  if tok.startsWith "0b" then
    let v ← parseRadixInt (tok.drop 2).copy 2 pos opts
    return (v, cAfter)

  -- 4. Temporal values (OffsetDateTime / LocalDateTime / LocalDate / LocalTime)
  let looksTemporal := tok.contains ':' || isDatePrefix10 tok 0
  if looksTemporal then
    if let some odt := OffsetDateTime.parse? tok then
      return (.offsetDateTime odt, cAfter)
    if let some ldt := LocalDateTime.parse? tok then
      return (.localDateTime ldt, cAfter)
    if let some ld := LocalDate.parse? tok then
      return (.localDate ld, cAfter)
    if let some lt := LocalTime.parse? tok then
      return (.localTime lt, cAfter)
    throw (TomlError.mkAt .syntax pos s!"invalid date/time literal '{tok}'")

  -- 5. Decimal integer or float
  let v ← parseDecIntOrFloat tok pos opts
  return (v, cAfter)

end Toml.Parser
