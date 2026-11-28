/-
Copyright (c) 2026 Alok Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Std.Data.HashMap
import Toml.Error
import Toml.Value

namespace Toml.Parser

/-- Provenance of a TOML 1.0.0 table node, enforcing exact §Table / §Array-of-Tables /
    §Inline-Table redefinition and extension rules. -/
inductive TableKind where
  | root
  | superTable
  | dotted (scopeId : Nat)
  | explicitHeader
  | aotElement
  | inlineTable
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Internal mutable-friendly (Perceus RC-1) TOML AST used while building a document.
    Uses `Std.HashMap String Nat` for O(1) duplicate/lookup checks on wide tables and
    `.dummy` slot swapping to guarantee O(1) in-place updates along nested paths. -/
inductive NodeVal where
  | scalar (v : Value)
  | staticArray (items : Array NodeVal)
  | aot (tables : Array NodeVal)
  | table (kind : TableKind) (entries : Array (String × NodeVal)) (index : Std.HashMap String Nat)
  | dummy
  deriving Inhabited

namespace NodeVal

@[inline] def emptyTable (kind : TableKind) : NodeVal :=
  .table kind #[] {}

/-- Seal a freshly built inline table as completely immutable once `}` is reached. -/
@[inline] def sealInlineTable : NodeVal → NodeVal
  | .table _ entries index => .table .inlineTable entries index
  | other => other

/-- Check and increment `nodeCount` against `maxNodes`. -/
@[inline] private def bumpNodes (nodeCount maxNodes : Nat) (pos : Pos) : Except TomlError Nat :=
  let next := nodeCount + 1
  if next > maxNodes then
    .error (TomlError.mkAt .limit pos s!"AST node count exceeds maxNodes ({maxNodes})")
  else
    .ok next

/-- Convert a provenance-tracked `NodeVal` into the public frozen `Toml.Value` using total
    fuel-bounded recursion and zero intermediate `List` allocation. -/
def toValue (node : NodeVal) (fuel : Nat) : Value :=
  match fuel with
  | 0 => .table #[]
  | fuel' + 1 =>
    match node with
    | .scalar v => v
    | .staticArray items =>
      .array (items.map (fun item => toValue item fuel'))
    | .aot tables =>
      .array (tables.map (fun tbl => toValue tbl fuel'))
    | .table _ entries _ =>
      .table (entries.map (fun (k, v) => (k, toValue v fuel')))
    | .dummy => .table #[]

/-- Insert `keyPath = val` inside a single table `tbl` using TOML 1.0.0 dotted-key provenance rules:
    - Absent intermediate key → create `.table (.dotted scopeId)`.
    - Existing `.superTable` → upgrade to `.dotted scopeId` (TOML 1.0.0 allows adding dotted
      keys to a super-table from its parent table, and forbids defining `[super]` afterwards).
    - Existing `.dotted sid` → allowed iff `sid == scopeId` (same table/inline-table scope).
    - Existing `.explicitHeader`, `.aotElement`, `.inlineTable`, `.aot`, `.staticArray`, `.scalar`
      → `.redefinition` error!
    - Final key segment → must not already exist in target table. -/
def insertDotted (tbl : NodeVal) (keyPath : List String) (val : NodeVal)
    (scopeId : Nat) (pos : Pos) (nodeCount maxNodes : Nat) :
    Except TomlError (NodeVal × Nat) :=
  match tbl, keyPath with
  | .table kind entries index, [k] =>
    if index.contains k then
      .error ((TomlError.mkAt .redefinition pos s!"duplicate key `{k}`").withPath k)
    else
      let idx := entries.size
      let entries' := entries.push (k, val)
      let index' := index.insert k idx
      .ok (.table kind entries' index', nodeCount)
  | .table kind entries index, k :: rest =>
    match index.get? k with
    | none =>
      match bumpNodes nodeCount maxNodes pos with
      | .error e => .error e
      | .ok count1 =>
        let child0 := emptyTable (.dotted scopeId)
        match insertDotted child0 rest val scopeId pos count1 maxNodes with
        | .error e => .error (e.withPath k)
        | .ok (child', count2) =>
          let idx := entries.size
          let entries' := entries.push (k, child')
          let index' := index.insert k idx
          .ok (.table kind entries' index', count2)
    | some idx =>
      if h : idx < entries.size then
        let (_, child) := entries[idx]
        -- Drop slot reference before recursing so `child` stays at refcount 1 (Perceus in-place)
        let entriesCleared := entries.set idx (k, .dummy)
        match child with
        | .table childKind cEntries cIndex =>
          match childKind with
          | .superTable =>
            -- Upgrade super-table to `.dotted scopeId`
            let upgraded := .table (.dotted scopeId) cEntries cIndex
            match insertDotted upgraded rest val scopeId pos nodeCount maxNodes with
            | .error e => .error (e.withPath k)
            | .ok (child', count') =>
              let entries' := entriesCleared.set! idx (k, child')
              .ok (.table kind entries' index, count')
          | .dotted sid =>
            if sid == scopeId then
              let same := .table (.dotted sid) cEntries cIndex
              match insertDotted same rest val scopeId pos nodeCount maxNodes with
              | .error e => .error (e.withPath k)
              | .ok (child', count') =>
                let entries' := entriesCleared.set! idx (k, child')
                .ok (.table kind entries' index, count')
            else
              .error ((TomlError.mkAt .redefinition pos
                s!"cannot extend dotted table `{k}` from a different table scope").withPath k)
          | .inlineTable =>
            .error ((TomlError.mkAt .redefinition pos
              s!"cannot extend immutable inline table `{k}` via dotted key").withPath k)
          | .explicitHeader | .aotElement | .root =>
            .error ((TomlError.mkAt .redefinition pos
              s!"cannot extend explicitly defined table `{k}` via dotted key").withPath k)
        | .aot _ =>
          .error ((TomlError.mkAt .redefinition pos
            s!"cannot extend array of tables `{k}` via dotted key").withPath k)
        | .staticArray _ =>
          .error ((TomlError.mkAt .redefinition pos
            s!"cannot index into static array `{k}` via dotted key").withPath k)
        | .scalar _ =>
          .error ((TomlError.mkAt .redefinition pos
            s!"cannot redefine scalar key `{k}` as a table").withPath k)
        | .dummy =>
          .error (TomlError.mkAt .syntax pos "internal error: dummy node encountered")
      else
        .error (TomlError.mkAt .syntax pos "internal error: table index out of bounds")
  | _, [] =>
    .error (TomlError.mkAt .syntax pos "empty key path")
  | _, k :: _ =>
    .error ((TomlError.mkAt .redefinition pos s!"key `{k}` target is not a table").withPath k)

/-- Descend along the active `[header]` / `[[header]]` `tablePath` (descending into the last
    element of any `.aot` encountered along the path) and insert `keyPath = val` into the
    active table. -/
def insertAtTablePath (node : NodeVal) (tablePath : List String) (keyPath : List String)
    (val : NodeVal) (scopeId : Nat) (pos : Pos) (nodeCount maxNodes : Nat) :
    Except TomlError (NodeVal × Nat) :=
  match tablePath with
  | [] =>
    match node with
    | .aot tables =>
      if h : tables.size > 0 then
        let lastIdx := tables.size - 1
        let lastTbl := tables[lastIdx]
        let tablesCleared := tables.set lastIdx .dummy
        match insertDotted lastTbl keyPath val scopeId pos nodeCount maxNodes with
        | .error e => .error e
        | .ok (lastTbl', count') =>
          .ok (.aot (tablesCleared.set! lastIdx lastTbl'), count')
      else
        .error (TomlError.mkAt .syntax pos "internal error: empty array of tables")
    | tbl => insertDotted tbl keyPath val scopeId pos nodeCount maxNodes
  | seg :: rest =>
    match node with
    | .aot tables =>
      if h : tables.size > 0 then
        let lastIdx := tables.size - 1
        let lastTbl := tables[lastIdx]
        let tablesCleared := tables.set lastIdx .dummy
        match insertAtTablePath lastTbl (seg :: rest) keyPath val scopeId pos nodeCount maxNodes with
        | .error e => .error e
        | .ok (lastTbl', count') =>
          .ok (.aot (tablesCleared.set! lastIdx lastTbl'), count')
      else
        .error (TomlError.mkAt .syntax pos "internal error: empty array of tables")
    | .table kind entries index =>
      match index.get? seg with
      | some idx =>
        if h : idx < entries.size then
          let (_, child) := entries[idx]
          let entriesCleared := entries.set idx (seg, .dummy)
          match insertAtTablePath child rest keyPath val scopeId pos nodeCount maxNodes with
          | .error e => .error (e.withPath seg)
          | .ok (child', count') =>
            let entries' := entriesCleared.set! idx (seg, child')
            .ok (.table kind entries' index, count')
        else
          .error (TomlError.mkAt .syntax pos "internal error: active table path index out of bounds")
      | none =>
        .error (TomlError.mkAt .syntax pos s!"internal error: missing active table segment `{seg}`")
    | _ =>
      .error (TomlError.mkAt .syntax pos "internal error: active table path reached non-table")

/-- Open a `[header]` (`isAot = false`) or `[[header]]` (`isAot = true`) along `headerPath`:
    - Prefix segments:
      - absent → create `.table .superTable`
      - `.table (.superTable | .dotted _ | .explicitHeader | .aotElement | .root)` → descend
      - `.aot` → descend into the **last** element of the AoT
      - `.table .inlineTable`, `.staticArray`, `.scalar` → `.redefinition` error!
    - Final segment when `isAot = false` (`[...]`):
      - absent → create `.table .explicitHeader`
      - `.table .superTable` → upgrade to `.table .explicitHeader`
      - anything else (`.explicitHeader`, `.aotElement`, `.dotted _`, `.inlineTable`, `.aot`,
        `.staticArray`, `.scalar`) → `.redefinition` error!
    - Final segment when `isAot = true` (`[[...]]`):
      - absent → create `.aot #[.table .aotElement]`
      - `.aot` → append new `.table .aotElement`
      - anything else → `.redefinition` error! -/
def openTableHeader (node : NodeVal) (headerPath : List String) (isAot : Bool)
    (pos : Pos) (nodeCount maxNodes : Nat) : Except TomlError (NodeVal × Nat) :=
  match headerPath with
  | [] => .error (TomlError.mkAt .syntax pos "empty table header path")
  | [k] =>
    match node with
    | .aot tables =>
      if h : tables.size > 0 then
        let lastIdx := tables.size - 1
        let lastTbl := tables[lastIdx]
        let tablesCleared := tables.set lastIdx .dummy
        match openTableHeader lastTbl [k] isAot pos nodeCount maxNodes with
        | .error e => .error e
        | .ok (lastTbl', count') =>
          .ok (.aot (tablesCleared.set! lastIdx lastTbl'), count')
      else
        .error (TomlError.mkAt .syntax pos "internal error: empty array of tables")
    | .table kind entries index =>
      match index.get? k with
      | none =>
        if isAot then
          match bumpNodes nodeCount maxNodes pos with
          | .error e => .error e
          | .ok count1 =>
            match bumpNodes count1 maxNodes pos with
            | .error e => .error e
            | .ok count2 =>
              let aotNode := NodeVal.aot #[emptyTable .aotElement]
              let idx := entries.size
              let entries' := entries.push (k, aotNode)
              let index' := index.insert k idx
              .ok (.table kind entries' index', count2)
        else
          match bumpNodes nodeCount maxNodes pos with
          | .error e => .error e
          | .ok count1 =>
            let tblNode := emptyTable .explicitHeader
            let idx := entries.size
            let entries' := entries.push (k, tblNode)
            let index' := index.insert k idx
            .ok (.table kind entries' index', count1)
      | some idx =>
        if h : idx < entries.size then
          let (_, child) := entries[idx]
          let entriesCleared := entries.set idx (k, .dummy)
          if isAot then
            match child with
            | .aot tables =>
              match bumpNodes nodeCount maxNodes pos with
              | .error e => .error e
              | .ok count1 =>
                let tables' := tables.push (emptyTable .aotElement)
                let entries' := entriesCleared.set! idx (k, .aot tables')
                .ok (.table kind entries' index, count1)
            | _ =>
              .error ((TomlError.mkAt .redefinition pos
                s!"cannot redefine `{k}` as an array of tables").withPath k)
          else
            match child with
            | .table .superTable cEntries cIndex =>
              let upgraded := NodeVal.table .explicitHeader cEntries cIndex
              let entries' := entriesCleared.set! idx (k, upgraded)
              .ok (.table kind entries' index, nodeCount)
            | _ =>
              .error ((TomlError.mkAt .redefinition pos
                s!"table `{k}` cannot be redefined").withPath k)
        else
          .error (TomlError.mkAt .syntax pos "internal error: table index out of bounds")
    | _ =>
      .error ((TomlError.mkAt .redefinition pos s!"cannot define table `{k}` on non-table parent").withPath k)
  | seg :: rest =>
    match node with
    | .aot tables =>
      if h : tables.size > 0 then
        let lastIdx := tables.size - 1
        let lastTbl := tables[lastIdx]
        let tablesCleared := tables.set lastIdx .dummy
        match openTableHeader lastTbl (seg :: rest) isAot pos nodeCount maxNodes with
        | .error e => .error e
        | .ok (lastTbl', count') =>
          .ok (.aot (tablesCleared.set! lastIdx lastTbl'), count')
      else
        .error (TomlError.mkAt .syntax pos "internal error: empty array of tables")
    | .table kind entries index =>
      match index.get? seg with
      | none =>
        match bumpNodes nodeCount maxNodes pos with
        | .error e => .error e
        | .ok count1 =>
          let super0 := emptyTable .superTable
          match openTableHeader super0 rest isAot pos count1 maxNodes with
          | .error e => .error (e.withPath seg)
          | .ok (super', count2) =>
            let idx := entries.size
            let entries' := entries.push (seg, super')
            let index' := index.insert seg idx
            .ok (.table kind entries' index', count2)
      | some idx =>
        if h : idx < entries.size then
          let (_, child) := entries[idx]
          let entriesCleared := entries.set idx (seg, .dummy)
          match child with
          | .table .inlineTable _ _ =>
            .error ((TomlError.mkAt .redefinition pos
              s!"cannot extend immutable inline table `{seg}` with a subtable header").withPath seg)
          | .table _ _ _ =>
            match openTableHeader child rest isAot pos nodeCount maxNodes with
            | .error e => .error (e.withPath seg)
            | .ok (child', count') =>
              let entries' := entriesCleared.set! idx (seg, child')
              .ok (.table kind entries' index, count')
          | .aot tables =>
            if ht : tables.size > 0 then
              let lastIdx := tables.size - 1
              let lastTbl := tables[lastIdx]
              let tablesCleared := tables.set lastIdx .dummy
              match openTableHeader lastTbl rest isAot pos nodeCount maxNodes with
              | .error e => .error (e.withPath seg)
              | .ok (lastTbl', count') =>
                let aot' := NodeVal.aot (tablesCleared.set! lastIdx lastTbl')
                let entries' := entriesCleared.set! idx (seg, aot')
                .ok (.table kind entries' index, count')
            else
              .error (TomlError.mkAt .syntax pos "internal error: empty array of tables")
          | .staticArray _ =>
            .error ((TomlError.mkAt .redefinition pos
              s!"cannot define subtable under static array `{seg}`").withPath seg)
          | .scalar _ =>
            .error ((TomlError.mkAt .redefinition pos
              s!"cannot define subtable under scalar key `{seg}`").withPath seg)
          | .dummy =>
            .error (TomlError.mkAt .syntax pos "internal error: dummy node encountered")
        else
          .error (TomlError.mkAt .syntax pos "internal error: table index out of bounds")
    | _ =>
      .error ((TomlError.mkAt .redefinition pos s!"cannot traverse non-table `{seg}`").withPath seg)

end NodeVal
end Toml.Parser
