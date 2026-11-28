/-
Copyright (c) 2026 Alok Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean.Data.Json
import Toml.Error

namespace Toml

universe u

/-! ### Exact IEEE 754 binary64 shortest-decimal formatting (Burger & Dybvig Dragon4) -/

namespace FloatFmt

def posInf : Float := Float.ofBits 0x7FF0000000000000
def negInf : Float := Float.ofBits 0xFFF0000000000000
def nan : Float := Float.ofBits 0x7FF8000000000000
def negZero : Float := Float.ofBits 0x8000000000000000

@[inline] def isNegZero (f : Float) : Bool :=
  f.toBits == 0x8000000000000000

private def bitLengthAux (n : Nat) (acc : Nat) : Nat :=
  if h : n = 0 then acc
  else bitLengthAux (n / 2) (acc + 1)
termination_by n

private def bitLength (n : Nat) : Nat :=
  bitLengthAux n 0

private def scaleUp (r s mPlus mMinus : Nat) (k : Int) (acceptBounds : Bool) (fuel : Nat) :
    Nat × Nat × Nat × Nat × Int :=
  match fuel with
  | 0 => (r, s, mPlus, mMinus, k)
  | fuel' + 1 =>
    let cond := if acceptBounds then r + mPlus > s else r + mPlus >= s
    if cond then
      scaleUp r (s * 10) mPlus mMinus (k + 1) acceptBounds fuel'
    else
      (r, s, mPlus, mMinus, k)

private def scaleDown (r s mPlus mMinus : Nat) (k : Int) (acceptBounds : Bool) (fuel : Nat) :
    Nat × Nat × Nat × Nat × Int :=
  match fuel with
  | 0 => (r, s, mPlus, mMinus, k)
  | fuel' + 1 =>
    let lhs := (r + mPlus) * 10
    let cond := if acceptBounds then lhs <= s else lhs < s
    if cond then
      scaleDown (r * 10) s (mPlus * 10) (mMinus * 10) (k - 1) acceptBounds fuel'
    else
      (r, s, mPlus, mMinus, k)

private def extractDigits (r s mPlus mMinus acc : Nat) (k : Int) (acceptBounds : Bool)
    (fuel : Nat) : Nat × Int :=
  match fuel with
  | 0 => (acc, k)
  | fuel' + 1 =>
    let r10 := r * 10
    let mPlus10 := mPlus * 10
    let mMinus10 := mMinus * 10
    let q := r10 / s
    let rem := r10 % s
    let k' := k - 1
    let low := if acceptBounds then rem <= mMinus10 else rem < mMinus10
    let high := if acceptBounds then rem + mPlus10 >= s else rem + mPlus10 > s
    if !low && !high then
      extractDigits rem s mPlus10 mMinus10 (acc * 10 + q) k' acceptBounds fuel'
    else if low && !high then
      (acc * 10 + q, k')
    else if !low && high then
      (acc * 10 + q + 1, k')
    else
      let rem2 := rem * 2
      let d :=
        if rem2 < s then q
        else if rem2 > s then q + 1
        else if q % 2 == 0 then q else q + 1
      (acc * 10 + d, k')

private def stripTrailingZeros (n : Nat) (exp : Int) (fuel : Nat) : Nat × Int :=
  match fuel with
  | 0 => (n, exp)
  | fuel' + 1 =>
    if n > 0 && n % 10 == 0 then
      stripTrailingZeros (n / 10) (exp + 1) fuel'
    else
      (n, exp)

/-- Compute exact shortest decimal `(neg, digits, exp10)` for any finite IEEE 754 `Float`,
    representing `(-1)^neg * digits * 10^exp10` such that IEEE round-to-nearest-even
    recovers the exact original `Float` bits. -/
def toDecimalParts (f : Float) : Bool × Nat × Int :=
  let bits := f.toBits
  let neg := (bits >>> 63) != 0
  let rawExp := ((bits >>> 52) &&& 0x7FF).toNat
  let rawFrac := (bits &&& 0xFFFFFFFFFFFFF).toNat
  if rawExp == 0 && rawFrac == 0 then
    (neg, 0, 0)
  else
    let (mant, e2, unequal) :=
      if rawExp == 0 then
        (rawFrac, (-1074 : Int), false)
      else
        ((1 <<< 52) + rawFrac, (rawExp : Int) - 1075, rawFrac == 0 && rawExp > 1)
    let acceptBounds := mant % 2 == 0
    let (r0, s0, mp0, mm0) :=
      if e2 >= 0 then
        let shift := e2.toNat
        if unequal then
          (mant * (1 <<< (shift + 2)), 4, 1 <<< (shift + 1), 1 <<< shift)
        else
          (mant * (1 <<< (shift + 1)), 2, 1 <<< shift, 1 <<< shift)
      else
        let negShift := (-e2).toNat
        if unequal then
          (mant * 4, 1 <<< (negShift + 2), 2, 1)
        else
          (mant * 2, 1 <<< (negShift + 1), 1, 1)
    let log2Est : Int := e2 + (bitLength mant : Int) - 1
    let k0 : Int := (log2Est * 30103) / 100000
    let (r1, s1, mp1, mm1) :=
      if k0 >= 0 then
        (r0, s0 * (10 ^ k0.toNat), mp0, mm0)
      else
        let p := 10 ^ (-k0).toNat
        (r0 * p, s0, mp0 * p, mm0 * p)
    let (r2, s2, mp2, mm2, k2) := scaleUp r1 s1 mp1 mm1 k0 acceptBounds 16
    let (r3, s3, mp3, mm3, k3) := scaleDown r2 s2 mp2 mm2 k2 acceptBounds 16
    let (digits, exp) := extractDigits r3 s3 mp3 mm3 0 k3 acceptBounds 40
    let (digitsClean, expClean) := stripTrailingZeros digits exp 40
    (neg, digitsClean, expClean)

private def repeatZero (n : Nat) : String :=
  String.ofList (List.replicate n '0')

/-- Format a finite `Float` in clean shortest decimal or scientific notation
    (always preserving `-0.0` and containing `.` or `e` so TOML parses it back as `.float`). -/
def formatFinite (f : Float) : String :=
  let (neg, digits, exp10) := toDecimalParts f
  let signStr := if neg then "-" else ""
  if digits == 0 then
    signStr ++ "0.0"
  else
    let dStr := toString digits
    let len := dStr.length
    let sciExp : Int := exp10 + (len : Int) - 1
    if sciExp >= -4 && sciExp < 16 then
      let pointPos : Int := (len : Int) + exp10
      if pointPos <= 0 then
        signStr ++ "0." ++ repeatZero (-pointPos).toNat ++ dStr
      else if pointPos >= (len : Int) then
        signStr ++ dStr ++ repeatZero (pointPos - (len : Int)).toNat ++ ".0"
      else
        let p := pointPos.toNat
        let intPart := (dStr.take p).copy
        let fracPart := (dStr.drop p).copy
        signStr ++ intPart ++ "." ++ fracPart
    else
      let mantStr :=
        if len == 1 then dStr
        else (dStr.take 1).copy ++ "." ++ (dStr.drop 1).copy
      let (eSign, eMag) :=
        if sciExp < 0 then ("-", (-sciExp).toNat)
        else ("+", sciExp.toNat)
      let eMagStr := if eMag < 10 then "0" ++ toString eMag else toString eMag
      signStr ++ mantStr ++ "e" ++ eSign ++ eMagStr

/-- Format a `Float` for TOML 1.0.0 and BurntSushi `toml-test` tagged JSON (`inf`, `-inf`, `nan`,
    or exact shortest decimal). -/
def formatForToml (f : Float) : String :=
  if f.isNaN then "nan"
  else if f.isInf then if f > 0.0 then "inf" else "-inf"
  else formatFinite f

/-- Convert a finite `Float` to an exact `Lean.JsonNumber`. -/
def toJsonNumber (f : Float) : Lean.JsonNumber :=
  let (neg, digits, exp10) := toDecimalParts f
  if digits == 0 then
    Lean.JsonNumber.fromInt 0
  else
    let signedDigits : Int := if neg then -(digits : Int) else (digits : Int)
    if exp10 >= 0 then
      Lean.JsonNumber.mk (signedDigits * ((10 ^ exp10.toNat : Nat) : Int)) 0
    else
      Lean.JsonNumber.mk signedDigits (-exp10).toNat

/-- Parse a float string (supporting `inf`, `+inf`, `-inf`, `nan`, `+nan`, `-nan`, `-0.0`,
    and decimal/scientific numbers). -/
def parseFloat? (raw : String) : Option Float :=
  let s := raw.trimAscii.copy
  if s.isEmpty then none
  else
    match s.toLower with
    | "inf" | "+inf" => some posInf
    | "-inf" => some negInf
    | "nan" | "+nan" | "-nan" => some nan
    | _ =>
      let isNeg := s.startsWith "-"
      let jsonStr := if s.startsWith "+" then (s.drop 1).copy else s
      match Lean.Json.parse jsonStr with
      | .ok (.num jn) =>
        if jn.mantissa == 0 && isNeg then
          some negZero
        else
          some jn.toFloat
      | _ => none

end FloatFmt

/-! ### TOML 1.0.0 / RFC 3339 Temporal Data Model -/

/-- Gregorian leap-year predicate (proleptic Gregorian calendar per RFC 3339). -/
def isLeapYear (year : Nat) : Bool :=
  (year % 4 == 0 && year % 100 != 0) || year % 400 == 0

/-- Number of calendar days in `(year, month)` (`0` if `month` is outside `1..12`). -/
def daysInMonth (year month : Nat) : Nat :=
  match month with
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | 4 | 6 | 9 | 11 => 30
  | 2 => if isLeapYear year then 29 else 28
  | _ => 0

private def padNat (width : Nat) (n : Nat) : String :=
  let s := toString n
  if s.length >= width then s
  else String.ofList (List.replicate (width - s.length) '0') ++ s

private def stripTrailingZeroChars (s : String) : String :=
  let rec go : List Char → List Char
    | [] => []
    | '0' :: rest => go rest
    | cs => cs
  String.ofList (go s.toList.reverse).reverse

private def formatNanos (ns : Nat) : String :=
  if ns == 0 then ""
  else "." ++ stripTrailingZeroChars (padNat 9 ns)

private def isAsciiDigit (c : Char) : Bool :=
  c ≥ '0' && c ≤ '9'

private def parseFixedDigits? (s : String) (expectedLen : Nat) : Option Nat :=
  let cs := s.toList
  if cs.length != expectedLen || !cs.all isAsciiDigit then
    none
  else
    some (cs.foldl (init := 0) fun acc c => acc * 10 + (c.toNat - '0'.toNat))

private def parseFractionalNanos? (frac : String) : Option Nat :=
  let cs := frac.toList
  if cs.isEmpty || !cs.all isAsciiDigit then
    none
  else
    -- TOML 1.0.0: additional precision beyond nanosecond (9 digits) is truncated, not rounded.
    let first9 := cs.take 9
    let padded := first9 ++ List.replicate (9 - first9.length) '0'
    some (padded.foldl (init := 0) fun acc c => acc * 10 + (c.toNat - '0'.toNat))

/-- RFC 3339 timezone offset (`Z`, `±HH:MM`, or `-00:00` unknown local offset). -/
inductive TzOffset where
  | utc
  | offset (minutes : Int)
  | negZero
  deriving Repr, BEq, DecidableEq, Inhabited

namespace TzOffset

def isValid : TzOffset → Bool
  | .utc => true
  | .negZero => true
  | .offset m => -1439 ≤ m && m ≤ 1439

def toIsoString : TzOffset → String
  | .utc => "Z"
  | .negZero => "-00:00"
  | .offset m =>
    let sign := if m < 0 then "-" else "+"
    let absM := m.natAbs
    let hh := absM / 60
    let mm := absM % 60
    s!"{sign}{padNat 2 hh}:{padNat 2 mm}"

def parse? (s : String) : Option TzOffset :=
  if s == "Z" || s == "z" then
    some .utc
  else if s.length == 6 then
    let cs := s.toList
    match cs with
    | sign :: h1 :: h2 :: ':' :: m1 :: m2 :: [] =>
      if (sign == '+' || sign == '-') &&
          isAsciiDigit h1 && isAsciiDigit h2 && isAsciiDigit m1 && isAsciiDigit m2 then
        let hh := (h1.toNat - '0'.toNat) * 10 + (h2.toNat - '0'.toNat)
        let mm := (m1.toNat - '0'.toNat) * 10 + (m2.toNat - '0'.toNat)
        if hh ≤ 23 && mm ≤ 59 then
          let total := hh * 60 + mm
          if sign == '-' && total == 0 then some .negZero
          else if sign == '-' then some (.offset (-(Int.ofNat total)))
          else some (.offset (Int.ofNat total))
        else none
      else none
    | _ => none
  else none

end TzOffset

instance : ToString TzOffset := ⟨TzOffset.toIsoString⟩

/-- TOML 1.0.0 Local Date (`YYYY-MM-DD`). -/
structure LocalDate where
  year : Nat
  month : Nat
  day : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

namespace LocalDate

def isValid (d : LocalDate) : Bool :=
  d.year ≤ 9999 &&
    1 ≤ d.month && d.month ≤ 12 &&
    1 ≤ d.day && d.day ≤ daysInMonth d.year d.month

def toIsoString (d : LocalDate) : String :=
  s!"{padNat 4 d.year}-{padNat 2 d.month}-{padNat 2 d.day}"

def parse? (s : String) : Option LocalDate :=
  if s.length != 10 then none
  else
    match s.splitOn "-" with
    | [ys, ms, ds] => do
      let year ← parseFixedDigits? ys 4
      let month ← parseFixedDigits? ms 2
      let day ← parseFixedDigits? ds 2
      let d : LocalDate := { year, month, day }
      if d.isValid then some d else none
    | _ => none

end LocalDate

instance : ToString LocalDate := ⟨LocalDate.toIsoString⟩

/-- TOML 1.0.0 Local Time (`HH:MM:SS[.frac]`, with nanosecond precision `0..999_999_999`). -/
structure LocalTime where
  hour : Nat
  minute : Nat
  second : Nat
  nanosecond : Nat := 0
  deriving Repr, BEq, DecidableEq, Inhabited

namespace LocalTime

def isValid (t : LocalTime) : Bool :=
  t.hour ≤ 23 && t.minute ≤ 59 && t.second ≤ 59 && t.nanosecond < 1_000_000_000

def toIsoString (t : LocalTime) : String :=
  s!"{padNat 2 t.hour}:{padNat 2 t.minute}:{padNat 2 t.second}{formatNanos t.nanosecond}"

def parse? (s : String) : Option LocalTime :=
  let (hms, frac?) :=
    match s.splitOn "." with
    | [base] => (base, none)
    | [base, frac] => (base, some frac)
    | _ => ("", none)
  if hms.length != 8 then none
  else
    match hms.splitOn ":" with
    | [hs, ms, ss] => do
      let hour ← parseFixedDigits? hs 2
      let minute ← parseFixedDigits? ms 2
      let second ← parseFixedDigits? ss 2
      let nanosecond ←
        match frac? with
        | none => some 0
        | some f => parseFractionalNanos? f
      let t : LocalTime := { hour, minute, second, nanosecond }
      if t.isValid then some t else none
    | _ => none

end LocalTime

instance : ToString LocalTime := ⟨LocalTime.toIsoString⟩

/-- TOML 1.0.0 Local Date-Time (`YYYY-MM-DDTHH:MM:SS[.frac]`). -/
structure LocalDateTime where
  date : LocalDate
  time : LocalTime
  deriving Repr, BEq, DecidableEq, Inhabited

namespace LocalDateTime

def isValid (dt : LocalDateTime) : Bool :=
  dt.date.isValid && dt.time.isValid

def toIsoString (dt : LocalDateTime) : String :=
  s!"{dt.date.toIsoString}T{dt.time.toIsoString}"

def parse? (s : String) : Option LocalDateTime :=
  if s.length < 19 then none
  else
    let dateStr := (s.take 10).copy
    let sepStr := ((s.drop 10).take 1).copy
    let timeStr := (s.drop 11).copy
    if sepStr != "T" && sepStr != "t" && sepStr != " " then none
    else do
      let date ← LocalDate.parse? dateStr
      let time ← LocalTime.parse? timeStr
      some { date, time }

end LocalDateTime

instance : ToString LocalDateTime := ⟨LocalDateTime.toIsoString⟩

/-- TOML 1.0.0 Offset Date-Time (`YYYY-MM-DDTHH:MM:SS[.frac](Z|±HH:MM)`). -/
structure OffsetDateTime where
  date : LocalDate
  time : LocalTime
  offset : TzOffset
  deriving Repr, BEq, DecidableEq, Inhabited

namespace OffsetDateTime

def isValid (dt : OffsetDateTime) : Bool :=
  dt.date.isValid && dt.time.isValid && dt.offset.isValid

def toIsoString (dt : OffsetDateTime) : String :=
  s!"{dt.date.toIsoString}T{dt.time.toIsoString}{dt.offset.toIsoString}"

def parse? (s : String) : Option OffsetDateTime :=
  if s.length < 20 then none
  else
    let dateStr := (s.take 10).copy
    let sepStr := ((s.drop 10).take 1).copy
    let rest := (s.drop 11).copy
    if sepStr != "T" && sepStr != "t" && sepStr != " " then none
    else do
      let date ← LocalDate.parse? dateStr
      let (timeStr, tzStr) ←
        if rest.endsWith "Z" || rest.endsWith "z" then
          some ((rest.dropEnd 1).copy, (rest.takeEnd 1).copy)
        else if rest.length >= 14 then
          some ((rest.dropEnd 6).copy, (rest.takeEnd 6).copy)
        else
          none
      let time ← LocalTime.parse? timeStr
      let offset ← TzOffset.parse? tzStr
      some { date, time, offset }

end OffsetDateTime

instance : ToString OffsetDateTime := ⟨OffsetDateTime.toIsoString⟩

/-! ### TOML 1.0.0 Value Model -/

/-- A TOML 1.0.0 value. Tables store ordered `(key, value)` pairs preserving insertion order. -/
inductive Value where
  | str (s : String)
  | int (n : Int)
  | float (f : Float)
  | bool (b : Bool)
  | offsetDateTime (dt : OffsetDateTime)
  | localDateTime (dt : LocalDateTime)
  | localDate (d : LocalDate)
  | localTime (t : LocalTime)
  | array (items : Array Value)
  | table (entries : Array (String × Value))
  deriving Repr, Inhabited

/-- A TOML table (ordered array of unique key-value entries). -/
abbrev Table := Array (String × Value)

private def lookupEntryList (key : String) : List (String × Value) → Option Value
  | [] => none
  | (k, v) :: rest => if k == key then some v else lookupEntryList key rest

mutual
  /-- Total structural equality on `Value` with `NaN == NaN` and order-independent
      table comparison. -/
  def Value.beq : Value → Value → Bool
    | .str a, .str b => a == b
    | .int a, .int b => a == b
    | .float a, .float b => (a.isNaN && b.isNaN) || a == b
    | .bool a, .bool b => a == b
    | .offsetDateTime a, .offsetDateTime b => a == b
    | .localDateTime a, .localDateTime b => a == b
    | .localDate a, .localDate b => a == b
    | .localTime a, .localTime b => a == b
    | .array a, .array b => Value.beqList a.toList b.toList
    | .table a, .table b =>
      a.size == b.size && Value.beqTableEntries a.toList b.toList
    | _, _ => false

  def Value.beqList : List Value → List Value → Bool
    | [], [] => true
    | x :: xs, y :: ys => Value.beq x y && Value.beqList xs ys
    | _, _ => false

  def Value.beqTableEntries : List (String × Value) → List (String × Value) → Bool
    | [], _ => true
    | (k, v) :: rest, rhs =>
      match lookupEntryList k rhs with
      | none => false
      | some v2 => Value.beq v v2 && Value.beqTableEntries rest rhs
end

instance : BEq Value := ⟨Value.beq⟩

namespace Table

def empty : Table := #[]

def get? (t : Table) (key : String) : Option Value :=
  (t.find? (fun (k, _) => k == key)).map (·.2)

def contains (t : Table) (key : String) : Bool :=
  t.any (fun (k, _) => k == key)

def keys (t : Table) : Array String :=
  t.map (·.1)

/-- Insert or replace `(key, val)` preserving existing slot order on replacement. -/
def set (t : Table) (key : String) (val : Value) : Table :=
  match t.findIdx? (fun (k, _) => k == key) with
  | some idx => t.set! idx (key, val)
  | none => t.push (key, val)

end Table

namespace Value

def emptyTable : Value := .table #[]

def mkTable (entries : List (String × Value)) : Value :=
  .table (entries.foldl (init := #[]) fun acc (k, v) => Table.set acc k v)

def typeName : Value → String
  | .str _ => "string"
  | .int _ => "integer"
  | .float _ => "float"
  | .bool _ => "bool"
  | .offsetDateTime _ => "datetime"
  | .localDateTime _ => "datetime-local"
  | .localDate _ => "date-local"
  | .localTime _ => "time-local"
  | .array _ => "array"
  | .table _ => "table"

def isTable : Value → Bool | .table _ => true | _ => false
def isArray : Value → Bool | .array _ => true | _ => false

def asStr? : Value → Option String | .str s => some s | _ => none
def asInt? : Value → Option Int | .int n => some n | _ => none
def asFloat? : Value → Option Float | .float f => some f | _ => none
def asBool? : Value → Option Bool | .bool b => some b | _ => none
def asOffsetDateTime? : Value → Option OffsetDateTime | .offsetDateTime dt => some dt | _ => none
def asLocalDateTime? : Value → Option LocalDateTime | .localDateTime dt => some dt | _ => none
def asLocalDate? : Value → Option LocalDate | .localDate d => some d | _ => none
def asLocalTime? : Value → Option LocalTime | .localTime t => some t | _ => none
def asArray? : Value → Option (Array Value) | .array xs => some xs | _ => none
def asTable? : Value → Option Table | .table es => some es | _ => none

/-- Look up a key in a `.table` value. -/
def get? (v : Value) (key : String) : Option Value :=
  match v with
  | .table es => Table.get? es key
  | _ => none

/-- Traverse a dotted sequence of nested table keys. -/
def getPath? (v : Value) : List String → Option Value
  | [] => some v
  | k :: rest =>
    match v.get? k with
    | some next => next.getPath? rest
    | none => none

/-- Look up an element by index in an `.array` value. -/
def getIdx? (v : Value) (idx : Nat) : Option Value :=
  match v with
  | .array xs => xs[idx]?
  | _ => none

/-! ### `Lean.Json` Plain Projection & BurntSushi `toml-test` Tagged JSON -/

mutual
  /-- Plain JSON projection (RFC 8259): tables → objects, arrays → arrays, datetimes → ISO-8601
      strings, non-finite floats (`inf`/`-inf`/`nan`) → strings. -/
  def toJson : Value → Lean.Json
    | .str s => .str s
    | .int n => .num (Lean.JsonNumber.fromInt n)
    | .float f =>
      if f.isNaN || f.isInf then .str (FloatFmt.formatForToml f)
      else .num (FloatFmt.toJsonNumber f)
    | .bool b => .bool b
    | .offsetDateTime dt => .str dt.toIsoString
    | .localDateTime dt => .str dt.toIsoString
    | .localDate d => .str d.toIsoString
    | .localTime t => .str t.toIsoString
    | .array xs => .arr (toJsonArray xs.toList).toArray
    | .table es => Lean.Json.mkObj (toJsonEntries es.toList)

  private def toJsonArray : List Value → List Lean.Json
    | [] => []
    | x :: xs => toJson x :: toJsonArray xs

  private def toJsonEntries : List (String × Value) → List (String × Lean.Json)
    | [] => []
    | (k, v) :: rest => (k, toJson v) :: toJsonEntries rest
end

mutual
  /-- Exact BurntSushi `toml-test` tagged JSON encoder:
      tables → JSON objects, arrays → JSON arrays, scalars → `{"type": "<tag>", "value": "<str>"}`. -/
  def toTaggedJson : Value → Lean.Json
    | .str s => Lean.Json.mkObj [("type", .str "string"), ("value", .str s)]
    | .int n => Lean.Json.mkObj [("type", .str "integer"), ("value", .str (toString n))]
    | .float f => Lean.Json.mkObj [("type", .str "float"), ("value", .str (FloatFmt.formatForToml f))]
    | .bool b => Lean.Json.mkObj [("type", .str "bool"), ("value", .str (if b then "true" else "false"))]
    | .offsetDateTime dt => Lean.Json.mkObj [("type", .str "datetime"), ("value", .str dt.toIsoString)]
    | .localDateTime dt => Lean.Json.mkObj [("type", .str "datetime-local"), ("value", .str dt.toIsoString)]
    | .localDate d => Lean.Json.mkObj [("type", .str "date-local"), ("value", .str d.toIsoString)]
    | .localTime t => Lean.Json.mkObj [("type", .str "time-local"), ("value", .str t.toIsoString)]
    | .array xs => .arr (toTaggedJsonArray xs.toList).toArray
    | .table es => Lean.Json.mkObj (toTaggedJsonEntries es.toList)

  private def toTaggedJsonArray : List Value → List Lean.Json
    | [] => []
    | x :: xs => toTaggedJson x :: toTaggedJsonArray xs

  private def toTaggedJsonEntries : List (String × Value) → List (String × Lean.Json)
    | [] => []
    | (k, v) :: rest => (k, toTaggedJson v) :: toTaggedJsonEntries rest
end

/-- Render a `Value` as compact BurntSushi `toml-test` tagged JSON. -/
def toTaggedJsonString (v : Value) : String :=
  v.toTaggedJson.compress

private def decodeTaggedScalar (tag valStr : String) : Except TomlError Value :=
  match tag with
  | "string" => .ok (.str valStr)
  | "integer" =>
    match valStr.toInt? with
    | some n => .ok (.int n)
    | none => .error (TomlError.mkAt .decode {} s!"invalid tagged integer `{valStr}`")
  | "float" =>
    match FloatFmt.parseFloat? valStr with
    | some f => .ok (.float f)
    | none => .error (TomlError.mkAt .decode {} s!"invalid tagged float `{valStr}`")
  | "bool" =>
    match valStr with
    | "true" => .ok (.bool true)
    | "false" => .ok (.bool false)
    | _ => .error (TomlError.mkAt .decode {} s!"invalid tagged bool `{valStr}`")
  | "datetime" =>
    match OffsetDateTime.parse? valStr with
    | some dt => .ok (.offsetDateTime dt)
    | none => .error (TomlError.mkAt .decode {} s!"invalid tagged offset datetime `{valStr}`")
  | "datetime-local" =>
    match LocalDateTime.parse? valStr with
    | some dt => .ok (.localDateTime dt)
    | none => .error (TomlError.mkAt .decode {} s!"invalid tagged local datetime `{valStr}`")
  | "date-local" =>
    match LocalDate.parse? valStr with
    | some d => .ok (.localDate d)
    | none => .error (TomlError.mkAt .decode {} s!"invalid tagged local date `{valStr}`")
  | "time-local" =>
    match LocalTime.parse? valStr with
    | some t => .ok (.localTime t)
    | none => .error (TomlError.mkAt .decode {} s!"invalid tagged local time `{valStr}`")
  | other =>
    .error (TomlError.mkAt .decode {} s!"unknown BurntSushi tagged JSON type `{other}`")

private def asTaggedScalarPair? (entries : List (String × Lean.Json)) :
    Option (String × String) :=
  match entries with
  | [("type", .str t), ("value", .str v)] => some (t, v)
  | [("value", .str v), ("type", .str t)] => some (t, v)
  | _ => none

mutual
  /-- Exact BurntSushi `toml-test` tagged JSON decoder (inverse of `toTaggedJson`). -/
  def fromTaggedJson : Lean.Json → Except TomlError Value
    | .arr xs => do
      let vals ← fromTaggedJsonList xs.toList 0
      pure (.array vals.toArray)
    | .obj map@⟨⟨tree⟩⟩ =>
      match asTaggedScalarPair? map.toList with
      | some (t, v) => decodeTaggedScalar t v
      | none => do
        let decoded ← fromTaggedJsonTree tree #[]
        pure (.table decoded)
    | .null => .error (TomlError.mkAt .decode {} "unexpected untagged JSON null in toml-test input")
    | .bool _ => .error (TomlError.mkAt .decode {} "unexpected untagged JSON bool in toml-test input")
    | .num _ => .error (TomlError.mkAt .decode {} "unexpected untagged JSON number in toml-test input")
    | .str _ => .error (TomlError.mkAt .decode {} "unexpected untagged JSON string in toml-test input")

  private def fromTaggedJsonList : List Lean.Json → Nat → Except TomlError (List Value)
    | [], _ => .ok []
    | x :: xs, idx => do
      let v ← match fromTaggedJson x with
        | .ok v => .ok v
        | .error e => .error (e.withPath s!"[{idx}]")
      let rest ← fromTaggedJsonList xs (idx + 1)
      pure (v :: rest)

  private def fromTaggedJsonTree :
      Std.DTreeMap.Internal.Impl String (fun _ => Lean.Json) → Table → Except TomlError Table
    | .leaf, acc => .ok acc
    | .inner _ k jv l r, acc => do
      let acc ← fromTaggedJsonTree l acc
      let v ← match fromTaggedJson jv with
        | .ok v => .ok v
        | .error e => .error (e.withPath k)
      fromTaggedJsonTree r (acc.push (k, v))
end

/-- Parse a BurntSushi `toml-test` tagged JSON string into a `Toml.Value`. -/
def fromTaggedJsonString (input : String) : Except TomlError Value := do
  match Lean.Json.parse input with
  | .error msg => .error (TomlError.mkAt .decode {} s!"invalid JSON: {msg}")
  | .ok j => fromTaggedJson j

mutual
  /-- Convert a plain `Lean.Json` value into a `Toml.Value` (rejects JSON `null`). -/
  def fromJson : Lean.Json → Except TomlError Value
    | .null => .error (TomlError.mkAt .decode {} "TOML 1.0.0 does not support JSON null values")
    | .bool b => .ok (.bool b)
    | .str s => .ok (.str s)
    | .num n =>
      if n.exponent == 0 then
        .ok (.int n.mantissa)
      else
        .ok (.float n.toFloat)
    | .arr xs => do
      let vals ← fromJsonList xs.toList 0
      pure (.array vals.toArray)
    | .obj ⟨⟨tree⟩⟩ => do
      let entries ← fromJsonTree tree #[]
      pure (.table entries)

  private def fromJsonList : List Lean.Json → Nat → Except TomlError (List Value)
    | [], _ => .ok []
    | x :: xs, idx => do
      let v ← match fromJson x with
        | .ok v => .ok v
        | .error e => .error (e.withPath s!"[{idx}]")
      let rest ← fromJsonList xs (idx + 1)
      pure (v :: rest)

  private def fromJsonTree :
      Std.DTreeMap.Internal.Impl String (fun _ => Lean.Json) → Table → Except TomlError Table
    | .leaf, acc => .ok acc
    | .inner _ k jv l r, acc => do
      let acc ← fromJsonTree l acc
      let v ← match fromJson jv with
        | .ok v => .ok v
        | .error e => .error (e.withPath k)
      fromJsonTree r (acc.push (k, v))
end

end Value

/-! ### `ToToml` / `FromToml` Typeclasses & Path-Aware Decoding Helpers -/

/-- Serialize a Lean value into a `Toml.Value`. -/
class ToToml (α : Type u) where
  toToml : α → Value

/-- Decode a Lean value from a `Toml.Value` with path-aware `TomlError` diagnostics. -/
class FromToml (α : Type u) where
  fromToml : Value → Except TomlError α

def toToml {α : Type u} [ToToml α] (x : α) : Value := ToToml.toToml x

def fromToml {α : Type u} [FromToml α] (v : Value) : Except TomlError α := FromToml.fromToml v

/-- Prepend a path segment to any error returned by `r`. -/
def withDecodePath {α : Type u} (segment : String) (r : Except TomlError α) :
    Except TomlError α :=
  match r with
  | .ok v => .ok v
  | .error e => .error (e.withPath segment)

/-- Require a table key and decode it using `FromToml`, recording `key` in `TomlError.path`. -/
def reqField {α : Type u} [FromToml α] (v : Value) (key : String) : Except TomlError α :=
  match v with
  | .table es =>
    match Table.get? es key with
    | some fv => withDecodePath key (fromToml fv)
    | none => .error ((TomlError.mkAt .decode {} s!"missing required key `{key}`").withPath key)
  | other =>
    .error (TomlError.mkAt .decode {} s!"expected table to look up key `{key}`, got {other.typeName}")

/-- Decode an optional table key (`none` if absent; propagates type errors if present with wrong type). -/
def optField {α : Type u} [FromToml α] (v : Value) (key : String) :
    Except TomlError (Option α) :=
  match v with
  | .table es =>
    match Table.get? es key with
    | none => .ok none
    | some fv => (withDecodePath key (fromToml fv)).map some
  | other =>
    .error (TomlError.mkAt .decode {} s!"expected table to look up key `{key}`, got {other.typeName}")

/-- Decode an optional table key with a default fallback when absent. -/
def optFieldD {α : Type u} [FromToml α] (v : Value) (key : String) (default : α) :
    Except TomlError α := do
  match ← optField v key with
  | some x => pure x
  | none => pure default

instance : ToToml Value where
  toToml := id

instance : FromToml Value where
  fromToml v := .ok v

instance : ToToml String where
  toToml := .str

instance : FromToml String where
  fromToml
    | .str s => .ok s
    | other => .error (TomlError.mkAt .decode {} s!"expected string, got {other.typeName}")

instance : ToToml Int where
  toToml := .int

instance : FromToml Int where
  fromToml
    | .int n => .ok n
    | other => .error (TomlError.mkAt .decode {} s!"expected integer, got {other.typeName}")

instance : ToToml Nat where
  toToml n := .int (Int.ofNat n)

instance : FromToml Nat where
  fromToml
    | .int n =>
      if n ≥ 0 then .ok n.toNat
      else .error (TomlError.mkAt .decode {} s!"expected non-negative integer for Nat, got {n}")
    | other => .error (TomlError.mkAt .decode {} s!"expected integer, got {other.typeName}")

instance : ToToml Int64 where
  toToml n := .int n.toInt

instance : FromToml Int64 where
  fromToml
    | .int n =>
      let minI64 : Int := -(Int.ofNat (1 <<< 63))
      let maxI64 : Int := Int.ofNat ((1 <<< 63) - 1)
      if minI64 ≤ n && n ≤ maxI64 then .ok (Int64.ofInt n)
      else .error (TomlError.mkAt .range {} s!"integer {n} out of signed 64-bit range")
    | other => .error (TomlError.mkAt .decode {} s!"expected integer, got {other.typeName}")

instance : ToToml Bool where
  toToml := .bool

instance : FromToml Bool where
  fromToml
    | .bool b => .ok b
    | other => .error (TomlError.mkAt .decode {} s!"expected bool, got {other.typeName}")

instance : ToToml Float where
  toToml := .float

instance : FromToml Float where
  fromToml
    | .float f => .ok f
    | .int n => .ok (Float.ofInt n)
    | other => .error (TomlError.mkAt .decode {} s!"expected float, got {other.typeName}")

instance : ToToml OffsetDateTime where
  toToml := .offsetDateTime

instance : FromToml OffsetDateTime where
  fromToml
    | .offsetDateTime dt => .ok dt
    | other => .error (TomlError.mkAt .decode {} s!"expected offset datetime, got {other.typeName}")

instance : ToToml LocalDateTime where
  toToml := .localDateTime

instance : FromToml LocalDateTime where
  fromToml
    | .localDateTime dt => .ok dt
    | other => .error (TomlError.mkAt .decode {} s!"expected local datetime, got {other.typeName}")

instance : ToToml LocalDate where
  toToml := .localDate

instance : FromToml LocalDate where
  fromToml
    | .localDate d => .ok d
    | other => .error (TomlError.mkAt .decode {} s!"expected local date, got {other.typeName}")

instance : ToToml LocalTime where
  toToml := .localTime

instance : FromToml LocalTime where
  fromToml
    | .localTime t => .ok t
    | other => .error (TomlError.mkAt .decode {} s!"expected local time, got {other.typeName}")

instance {α : Type u} [ToToml α] : ToToml (Array α) where
  toToml xs := .array (xs.map toToml)

instance {α : Type u} [FromToml α] : FromToml (Array α) where
  fromToml
    | .array xs => do
      let mut out := Array.mkEmpty xs.size
      for i in [:xs.size] do
        let v ← withDecodePath s!"[{i}]" (fromToml xs[i]!)
        out := out.push v
      pure out
    | other => .error (TomlError.mkAt .decode {} s!"expected array, got {other.typeName}")

instance {α : Type u} [ToToml α] : ToToml (List α) where
  toToml xs := .array (xs.toArray.map toToml)

instance {α : Type u} [FromToml α] : FromToml (List α) where
  fromToml v := (fromToml (α := Array α) v).map Array.toList

end Toml
