/-
Copyright (c) 2026 Alok Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Toml.Error
import Toml.Value
import Toml.Parser.Cursor
import Toml.Parser.Scalar
import Toml.Parser.Tree

namespace Toml.Parser

private abbrev ValRes := Except TomlError (NodeVal × Cursor × Nat × Nat)

mutual
  /-- Parse any TOML 1.0.0 value (string, array, inline table, bool, int, float, or temporal).
      Total by lexicographic termination on `(depthFuel, 0)`. -/
  private def parseValue (depthFuel : Nat) (c : Cursor) (opts : ParseOptions)
      (nodeCount nextScopeId : Nat) : ValRes :=
    let valPos := c.toPos
    let nodeCount1 := nodeCount + 1
    if nodeCount1 > opts.limits.maxNodes then
      .error (TomlError.mkAt .limit valPos
        s!"AST node count exceeds maxNodes ({opts.limits.maxNodes})")
    else
      match c.peekByte? with
      | none =>
        .error (TomlError.mkAt .syntax valPos "expected TOML value, reached end of input")
      | some 0x22 => -- '"'
        if c.startsWith "\"\"\"" then
          match (c.advanceAscii 3).readMultilineBasicStringAfterOpen valPos opts.limits.maxStringBytes with
          | .error e => .error e
          | .ok (s, cAfter) => .ok (.scalar (.str s), cAfter, nodeCount1, nextScopeId)
        else
          match (c.advanceAscii 1).readBasicStringAfterOpen valPos opts.limits.maxStringBytes with
          | .error e => .error e
          | .ok (s, cAfter) => .ok (.scalar (.str s), cAfter, nodeCount1, nextScopeId)
      | some 0x27 => -- '\''
        if c.startsWith "'''" then
          match (c.advanceAscii 3).readMultilineLiteralStringAfterOpen valPos opts.limits.maxStringBytes with
          | .error e => .error e
          | .ok (s, cAfter) => .ok (.scalar (.str s), cAfter, nodeCount1, nextScopeId)
        else
          match (c.advanceAscii 1).readLiteralStringAfterOpen valPos opts.limits.maxStringBytes with
          | .error e => .error e
          | .ok (s, cAfter) => .ok (.scalar (.str s), cAfter, nodeCount1, nextScopeId)
      | some 0x5B => -- '['
        match depthFuel with
        | 0 =>
          .error (TomlError.mkAt .limit valPos
            s!"nesting depth exceeds maxDepth ({opts.limits.maxDepth})")
        | depthFuel' + 1 =>
          let cOpen := c.advanceAscii 1
          parseArrayItems depthFuel' (cOpen.remainingBytes + 1) cOpen valPos #[]
            opts nodeCount1 nextScopeId
      | some 0x7B => -- '{'
        match depthFuel with
        | 0 =>
          .error (TomlError.mkAt .limit valPos
            s!"nesting depth exceeds maxDepth ({opts.limits.maxDepth})")
        | depthFuel' + 1 =>
          let c0 := (c.advanceAscii 1).skipWs
          if c0.peekByte? == some 0x7D then -- '{}'
            .ok (NodeVal.emptyTable .inlineTable, c0.advanceAscii 1, nodeCount1, nextScopeId)
          else
            let inlineScope := nextScopeId
            let nextScopeId1 := nextScopeId + 1
            let initTbl := NodeVal.emptyTable (.dotted inlineScope)
            parseInlineEntries depthFuel' (c0.remainingBytes + 1) c0 valPos initTbl
              inlineScope opts nodeCount1 nextScopeId1
      | some _ =>
        match parseUnquotedScalar c opts with
        | .error e => .error e
        | .ok (v, cAfter) => .ok (.scalar v, cAfter, nodeCount1, nextScopeId)
  termination_by (depthFuel, 0)

  /-- Parse TOML 1.0.0 array elements after `[` (allows newlines, comments, and a single
      optional trailing comma). -/
  private def parseArrayItems (depthFuel elemFuel : Nat) (cur : Cursor) (openPos : Pos)
      (items : Array NodeVal) (opts : ParseOptions) (nodeCount nextScopeId : Nat) : ValRes :=
    match elemFuel with
    | 0 => .error (TomlError.mkAt .syntax openPos "unterminated array")
    | elemFuel' + 1 =>
      let c1 := cur.skipWsNewlinesComments
      match c1.peekByte? with
      | none => .error (TomlError.mkAt .syntax openPos "unterminated array")
      | some 0x5D => -- ']'
        .ok (.staticArray items, c1.advanceAscii 1, nodeCount, nextScopeId)
      | some _ =>
        match parseValue depthFuel c1 opts nodeCount nextScopeId with
        | .error e => .error e
        | .ok (elem, cAfterElem, nodeCount1, nextScopeId1) =>
          let items' := items.push elem
          let cSep := cAfterElem.skipWsNewlinesComments
          match cSep.peekByte? with
          | some 0x5D => -- ']'
            .ok (.staticArray items', cSep.advanceAscii 1, nodeCount1, nextScopeId1)
          | some 0x2C => -- ','
            parseArrayItems depthFuel elemFuel' (cSep.advanceAscii 1) openPos items'
              opts nodeCount1 nextScopeId1
          | none =>
            .error (TomlError.mkAt .syntax openPos "unterminated array")
          | some _ =>
            .error (TomlError.mkAt .syntax cSep.toPos "expected ',' or ']' in array")
  termination_by (depthFuel, elemFuel + 1)

  /-- Parse non-empty TOML 1.0.0 inline table key-value entries after `{`.
      Enforces strict TOML 1.0.0 rules: NO newlines, NO comments, NO trailing comma,
      fresh scope for internal dotted keys, and seals as immutable `.inlineTable` on `}`. -/
  private def parseInlineEntries (depthFuel entryFuel : Nat) (cur : Cursor) (openPos : Pos)
      (tbl : NodeVal) (inlineScope : Nat) (opts : ParseOptions)
      (nodeCount nextScopeId : Nat) : ValRes :=
    match entryFuel with
    | 0 => .error (TomlError.mkAt .syntax openPos "unterminated inline table")
    | entryFuel' + 1 =>
      let cKey := cur.skipWs
      match cKey.peekByte? with
      | none =>
        .error (TomlError.mkAt .syntax openPos "unterminated inline table")
      | some 0x7D => -- '}' right after ','
        .error (TomlError.mkAt .syntax cKey.toPos
          "trailing comma is not allowed in TOML 1.0.0 inline table")
      | some 0x0A =>
        .error (TomlError.mkAt .syntax cKey.toPos
          "newlines are not allowed inside TOML 1.0.0 inline table")
      | some 0x23 =>
        .error (TomlError.mkAt .syntax cKey.toPos
          "comments are not allowed inside TOML 1.0.0 inline table")
      | some _ =>
        let keyPos := cKey.toPos
        match cKey.readKeyPath opts.limits with
        | .error e => .error e
        | .ok (keyPath, cAfterKey) =>
          if keyPath.length - 1 > depthFuel then
            .error (TomlError.mkAt .limit keyPos
              s!"nesting depth exceeds maxDepth ({opts.limits.maxDepth})")
          else
            let cEq := cAfterKey.skipWs
            if cEq.peekByte? != some 0x3D then -- '='
              .error (TomlError.mkAt .syntax cEq.toPos "expected '=' after key in inline table")
            else
              let cVal := (cEq.advanceAscii 1).skipWs
              let valRes :=
                if keyPath.length ≤ 1 then
                  parseValue depthFuel cVal opts nodeCount nextScopeId
                else
                  parseValue (depthFuel - (keyPath.length - 1)) cVal opts nodeCount nextScopeId
              match valRes with
              | .error e => .error e
              | .ok (val, cAfterVal, nodeCount1, nextScopeId1) =>
                match NodeVal.insertDotted tbl keyPath val inlineScope keyPos nodeCount1 opts.limits.maxNodes with
                | .error e => .error e
                | .ok (tbl', nodeCount2) =>
                  let cSep := cAfterVal.skipWs
                  match cSep.peekByte? with
                  | some 0x7D => -- '}'
                    .ok (NodeVal.sealInlineTable tbl', cSep.advanceAscii 1, nodeCount2, nextScopeId1)
                  | some 0x2C => -- ','
                    parseInlineEntries depthFuel entryFuel' (cSep.advanceAscii 1) openPos tbl'
                      inlineScope opts nodeCount2 nextScopeId1
                  | some 0x0A =>
                    .error (TomlError.mkAt .syntax cSep.toPos
                      "newlines are not allowed inside TOML 1.0.0 inline table")
                  | some 0x23 =>
                    .error (TomlError.mkAt .syntax cSep.toPos
                      "comments are not allowed inside TOML 1.0.0 inline table")
                  | none =>
                    .error (TomlError.mkAt .syntax openPos "unterminated inline table")
                  | some _ =>
                    .error (TomlError.mkAt .syntax cSep.toPos "expected ',' or '}' in inline table")
  termination_by (depthFuel, entryFuel + 1)
end

/-- Parse a validated, CRLF-normalized TOML 1.0.0 document string into a root `Value.table`. -/
private def parsePrepared (src : String) (opts : ParseOptions) : Except TomlError Value := do
  let c0 := Cursor.mkAtStart src
  let rec loop (cur : Cursor) (root : NodeVal) (activePath : List String)
      (scopeId nextScopeId nodeCount fuel : Nat) : Except TomlError (NodeVal × Nat) :=
    match fuel with
    | 0 => .error (TomlError.mkAt .syntax cur.toPos "internal error: parser fuel exhausted")
    | fuel' + 1 =>
      let c1 := cur.skipWsNewlinesComments
      match c1.peekByte? with
      | none => .ok (root, nodeCount)
      | some 0x5B => -- '[' table header or '[[' array of tables header
        let headerPos := c1.toPos
        let isAot := c1.peekByteAt? 1 == some 0x5B
        let cAfterOpen := if isAot then c1.advanceAscii 2 else c1.advanceAscii 1
        let cKey := cAfterOpen.skipWs
        match cKey.readKeyPath opts.limits with
        | .error e => .error e
        | .ok (headerPath, cAfterKey) =>
          let cClose := cAfterKey.skipWs
          let closeRes : Except TomlError Cursor :=
            if isAot then
              if cClose.peekByte? == some 0x5D && cClose.peekByteAt? 1 == some 0x5D then
                .ok (cClose.advanceAscii 2)
              else
                .error (TomlError.mkAt .syntax cClose.toPos
                  "expected ']]' to close array-of-tables header")
            else
              if cClose.peekByte? == some 0x5D then
                .ok (cClose.advanceAscii 1)
              else
                .error (TomlError.mkAt .syntax cClose.toPos "expected ']' to close table header")
          match closeRes with
          | .error e => .error e
          | .ok cAfterClose =>
            match cAfterClose.expectLineEnd with
            | .error e => .error e
            | .ok cNext =>
              match NodeVal.openTableHeader root headerPath isAot headerPos nodeCount opts.limits.maxNodes with
              | .error e => .error e
              | .ok (root', nodeCount') =>
                loop cNext root' headerPath nextScopeId (nextScopeId + 1) nodeCount' fuel'
      | some _ => -- Key-value expression
        let keyPos := c1.toPos
        match c1.readKeyPath opts.limits with
        | .error e => .error e
        | .ok (keyPath, cAfterKey) =>
          if activePath.length + keyPath.length > opts.limits.maxDepth then
            .error (TomlError.mkAt .limit keyPos
              s!"table/key nesting depth exceeds maxDepth ({opts.limits.maxDepth})")
          else
            let cEq := cAfterKey.skipWs
            if cEq.peekByte? != some 0x3D then -- '='
              .error (TomlError.mkAt .syntax cEq.toPos "expected '=' after key")
            else
              let cVal := (cEq.advanceAscii 1).skipWs
              match parseValue opts.limits.maxDepth cVal opts nodeCount nextScopeId with
              | .error e => .error e
              | .ok (val, cAfterVal, nodeCount1, nextScopeId1) =>
                match cAfterVal.expectLineEnd with
                | .error e => .error e
                | .ok cNext =>
                  match NodeVal.insertAtTablePath root activePath keyPath val scopeId keyPos
                      nodeCount1 opts.limits.maxNodes with
                  | .error e => .error e
                  | .ok (root', nodeCount2) =>
                    loop cNext root' activePath scopeId nextScopeId1 nodeCount2 fuel'
  let (root, finalNodeCount) ← loop c0 (NodeVal.emptyTable .root) [] 0 1 1 (c0.remainingBytes + 1)
  -- Guaranteed sufficient tree-depth fuel: depth of any tree with `finalNodeCount` nodes ≤ `finalNodeCount`
  return root.toValue (finalNodeCount + 16)

/-- Parse a UTF-8 TOML 1.0.0 string into a root `Value.table`. -/
def parse (input : String) (opts : ParseOptions := {}) : Except TomlError Value := do
  let prepared ← prepareString input opts
  parsePrepared prepared opts

/-- Parse a UTF-8 TOML 1.0.0 string into a root `Table`. -/
def parseTable (input : String) (opts : ParseOptions := {}) : Except TomlError Table := do
  match ← parse input opts with
  | .table es => pure es
  | other => .error (TomlError.mkAt .syntax {} s!"expected root table, got {other.typeName}")

/-- Decode strict UTF-8 bytes and parse TOML 1.0.0 into a root `Value.table`. -/
def parseBytes (bytes : ByteArray) (opts : ParseOptions := {}) : Except TomlError Value := do
  let prepared ← prepareBytes bytes opts
  parsePrepared prepared opts

/-- Decode strict UTF-8 bytes and parse TOML 1.0.0 into a root `Table`. -/
def parseTableBytes (bytes : ByteArray) (opts : ParseOptions := {}) : Except TomlError Table := do
  match ← parseBytes bytes opts with
  | .table es => pure es
  | other => .error (TomlError.mkAt .syntax {} s!"expected root table, got {other.typeName}")

end Toml.Parser
