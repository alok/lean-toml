/-
Copyright (c) 2026 Alok Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Toml.Error
import Toml.Value

namespace Toml

/-- Serialization options for TOML 1.0.0 output. -/
structure EmitOptions where
  indent : Nat := 0
  sortKeys : Bool := false
  inlineSimpleTables : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

namespace Emit

private def isBareKeyChar (c : Char) : Bool :=
  let n := c.toNat
  (0x41 ≤ n && n ≤ 0x5A) || -- A-Z
  (0x61 ≤ n && n ≤ 0x7A) || -- a-z
  (0x30 ≤ n && n ≤ 0x39) || -- 0-9
  c == '_' || c == '-'

private def isBareKey (s : String) : Bool :=
  !s.isEmpty && s.toList.all isBareKeyChar

private def hexDigitUpper (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n)
  else Char.ofNat ('A'.toNat + (n - 10))

private def escapeControlU4 (n : Nat) : String :=
  let d3 := hexDigitUpper ((n >>> 12) &&& 0xF)
  let d2 := hexDigitUpper ((n >>> 8) &&& 0xF)
  let d1 := hexDigitUpper ((n >>> 4) &&& 0xF)
  let d0 := hexDigitUpper (n &&& 0xF)
  String.ofList ['\\', 'u', d3, d2, d1, d0]

/-- Escape and quote a TOML 1.0.0 basic string (`"..."`). -/
def formatString (s : String) : String :=
  let body := s.foldl (init := "") fun acc c =>
    let n := c.toNat
    if c == '"' then acc ++ "\\\""
    else if c == '\\' then acc ++ "\\\\"
    else if n == 0x08 then acc ++ "\\b"
    else if n == 0x09 then acc ++ "\\t"
    else if n == 0x0A then acc ++ "\\n"
    else if n == 0x0C then acc ++ "\\f"
    else if n == 0x0D then acc ++ "\\r"
    else if n < 0x20 || n == 0x7F then acc ++ escapeControlU4 n
    else acc.push c
  "\"" ++ body ++ "\""

/-- Format a single TOML key segment (bare if `[A-Za-z0-9_-]+`, otherwise basic quoted string). -/
def formatKey (k : String) : String :=
  if isBareKey k then k else formatString k

/-- Format a dotted TOML key path (`a.b."c d"`). -/
def formatKeyPath (path : List String) : String :=
  String.intercalate "." (path.map formatKey)

private def serializeErr (msg : String) : TomlError :=
  TomlError.mkAt .serialize {} msg

private def checkDuplicateKeys (entries : Array (String × Value)) : Except TomlError Unit := do
  let mut seen : Array String := #[]
  for (k, _) in entries do
    if seen.contains k then
      throw (serializeErr s!"duplicate key `{k}` in TOML table")
    seen := seen.push k

private def sortByKey {α : Type _} (pairs : Array (String × α)) (sortKeys : Bool) :
    Array (String × α) :=
  if sortKeys then
    pairs.qsort fun a b => compare a.1 b.1 == .lt
  else
    pairs

private def isArrayOfTables (items : Array Value) : Bool :=
  !items.isEmpty && items.all fun
    | .table _ => true
    | _ => false

private def isSimpleFlatTable (entries : Array (String × Value)) : Bool :=
  entries.size ≤ 4 && entries.all fun (_, v) =>
    match v with
    | .table _ => false
    | .array xs => !isArrayOfTables xs && xs.size ≤ 4
    | _ => true

mutual
  private def emitInlineValueAux (opts : EmitOptions) : Value → Except TomlError String
    | .str s => .ok (formatString s)
    | .int n => .ok (toString n)
    | .float f => .ok (FloatFmt.formatForToml f)
    | .bool b => .ok (if b then "true" else "false")
    | .offsetDateTime dt =>
      if dt.isValid then .ok dt.toIsoString
      else .error (serializeErr s!"invalid offset datetime: {dt.toIsoString}")
    | .localDateTime dt =>
      if dt.isValid then .ok dt.toIsoString
      else .error (serializeErr s!"invalid local datetime: {dt.toIsoString}")
    | .localDate d =>
      if d.isValid then .ok d.toIsoString
      else .error (serializeErr s!"invalid local date: {d.toIsoString}")
    | .localTime t =>
      if t.isValid then .ok t.toIsoString
      else .error (serializeErr s!"invalid local time: {t.toIsoString}")
    | .array items => do
      let parts ← emitInlineList opts items.toList
      pure ("[" ++ String.intercalate ", " parts ++ "]")
    | .table entries => do
      checkDuplicateKeys entries
      if entries.isEmpty then
        pure "{}"
      else
        let pairs ← emitInlineTableList opts entries.toList
        let ordered := sortByKey pairs.toArray opts.sortKeys
        let rendered := ordered.toList.map fun (k, sv) => formatKey k ++ " = " ++ sv
        pure ("{ " ++ String.intercalate ", " rendered ++ " }")

  private def emitInlineList (opts : EmitOptions) : List Value → Except TomlError (List String)
    | [] => .ok []
    | x :: xs => do
      let s ← emitInlineValueAux opts x
      let rest ← emitInlineList opts xs
      pure (s :: rest)

  private def emitInlineTableList (opts : EmitOptions) :
      List (String × Value) → Except TomlError (List (String × String))
    | [] => .ok []
    | (k, v) :: rest => do
      let sv ← emitInlineValueAux opts v
      let tail ← emitInlineTableList opts rest
      pure ((k, sv) :: tail)
end

/-- Emit a single inline TOML 1.0.0 value (scalar, inline array, or single-line inline table). -/
def emitInlineValue (v : Value) (opts : EmitOptions := {}) : Except TomlError String :=
  emitInlineValueAux opts v

/-- Alias for `emitInlineValue`. -/
def emitValue (v : Value) (opts : EmitOptions := {}) : Except TomlError String :=
  emitInlineValueAux opts v

private def padIndent (indent : Nat) (depth : Nat) : String :=
  String.ofList (List.replicate (indent * depth) ' ')

private def hasDirectLeafEntries (entries : Array (String × Value)) (opts : EmitOptions) : Bool :=
  entries.any fun (_, v) =>
    match v with
    | .table sub => opts.inlineSimpleTables && isSimpleFlatTable sub
    | .array xs => !isArrayOfTables xs
    | _ => true

private def joinBlocks (blocks : Array (Array String)) : Array String :=
  blocks.foldl (init := #[]) fun acc blk =>
    if blk.isEmpty then acc
    else if acc.isEmpty then blk
    else acc.push "" ++ blk

mutual
  private def emitTableValue (opts : EmitOptions) (path : List String)
      (isAotElement : Bool) : Value → Except TomlError (Array String)
    | .table entries => do
      checkDuplicateKeys entries
      let depth := path.length
      let pfx := padIndent opts.indent depth
      let mut lines : Array String := #[]

      let directExist := hasDirectLeafEntries entries opts
      if !path.isEmpty && !isAotElement && (entries.isEmpty || directExist) then
        let hdrPfx := padIndent opts.indent (depth - 1)
        lines := lines.push (hdrPfx ++ "[" ++ formatKeyPath path ++ "]")

      let (directs, subs, aots) ← emitEntryBuckets opts path pfx entries.toList #[] #[] #[]

      let orderedDirects := sortByKey directs opts.sortKeys
      for (_, line) in orderedDirects do
        lines := lines.push line

      let orderedSubs := sortByKey subs opts.sortKeys
      let subLines := joinBlocks (orderedSubs.map (·.2))
      if !subLines.isEmpty then
        if !lines.isEmpty then lines := lines.push ""
        lines := lines ++ subLines

      let orderedAots := sortByKey aots opts.sortKeys
      let aotLines := joinBlocks (orderedAots.map (·.2))
      if !aotLines.isEmpty then
        if !lines.isEmpty then lines := lines.push ""
        lines := lines ++ aotLines

      pure lines
    | other =>
      .error (serializeErr s!"TOML document/table section must be a table, got {other.typeName}")

  private def emitEntryBuckets (opts : EmitOptions) (path : List String) (pfx : String) :
      List (String × Value) →
      Array (String × String) →
      Array (String × Array String) →
      Array (String × Array String) →
      Except TomlError (Array (String × String) × Array (String × Array String) × Array (String × Array String))
    | [], directs, subs, aots => .ok (directs, subs, aots)
    | (k, v) :: rest, directs, subs, aots =>
      match v with
      | .table sub =>
        if opts.inlineSimpleTables && isSimpleFlatTable sub then do
          let rhs ← emitInlineValueAux opts (.table sub)
          emitEntryBuckets opts path pfx rest
            (directs.push (k, pfx ++ formatKey k ++ " = " ++ rhs)) subs aots
        else do
          let subLines ← emitTableValue opts (path ++ [k]) false (.table sub)
          emitEntryBuckets opts path pfx rest directs (subs.push (k, subLines)) aots
      | .array xs =>
        if isArrayOfTables xs then do
          let aotLines ← emitAotElements opts (path ++ [k]) xs.toList #[]
          emitEntryBuckets opts path pfx rest directs subs (aots.push (k, aotLines))
        else do
          let rhs ← emitInlineValueAux opts (.array xs)
          emitEntryBuckets opts path pfx rest
            (directs.push (k, pfx ++ formatKey k ++ " = " ++ rhs)) subs aots
      | other => do
        let rhs ← emitInlineValueAux opts other
        emitEntryBuckets opts path pfx rest
          (directs.push (k, pfx ++ formatKey k ++ " = " ++ rhs)) subs aots

  private def emitAotElements (opts : EmitOptions) (aotPath : List String) :
      List Value → Array String → Except TomlError (Array String)
    | [], acc => .ok acc
    | v :: rest, acc => do
      let hdrPfx := padIndent opts.indent (aotPath.length - 1)
      let hdr := hdrPfx ++ "[[" ++ formatKeyPath aotPath ++ "]]"
      let bodyLines ← emitTableValue opts aotPath true v
      let block := #[hdr] ++ bodyLines
      let acc := if !acc.isEmpty then acc.push "" ++ block else block
      emitAotElements opts aotPath rest acc
end

/-- Emit a root `Table` as strictly valid, round-tripping TOML 1.0.0. -/
def emitTable (t : Table) (opts : EmitOptions := {}) : Except TomlError String := do
  let lines ← emitTableValue opts [] false (.table t)
  if lines.isEmpty then
    pure ""
  else
    pure (String.intercalate "\n" lines.toList ++ "\n")

/-- Emit a `Value` as a complete TOML 1.0.0 document (root must be `.table`). -/
def emit (v : Value) (opts : EmitOptions := {}) : Except TomlError String :=
  match v with
  | .table es => emitTable es opts
  | other => .error (serializeErr s!"TOML document root must be a table, got {other.typeName}")

/-- Alias for `emit`. -/
def emitDocument (v : Value) (opts : EmitOptions := {}) : Except TomlError String :=
  emit v opts

end Emit
end Toml
