/-
Copyright (c) 2026 Alok Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Toml.Error
import Toml.Value

namespace Toml.Parser

-- Layer 0 frozen-signature stub: owned exclusively by the `toml-parser` worker.

/-- Parse a UTF-8 TOML 1.0.0 string into a root `Value.table`. -/
def parse (_input : String) (_opts : ParseOptions := {}) : Except TomlError Value :=
  .error (TomlError.mkAt .syntax {} "TOML parser not yet implemented")

/-- Parse a UTF-8 TOML 1.0.0 string into a root `Table`. -/
def parseTable (input : String) (opts : ParseOptions := {}) : Except TomlError Table := do
  match ← parse input opts with
  | .table es => pure es
  | other => .error (TomlError.mkAt .syntax {} s!"expected root table, got {other.typeName}")

/-- Decode strict UTF-8 bytes and parse TOML 1.0.0 into a root `Value.table`. -/
def parseBytes (_bytes : ByteArray) (_opts : ParseOptions := {}) : Except TomlError Value :=
  .error (TomlError.mkAt .syntax {} "TOML parser not yet implemented")

/-- Decode strict UTF-8 bytes and parse TOML 1.0.0 into a root `Table`. -/
def parseTableBytes (bytes : ByteArray) (opts : ParseOptions := {}) : Except TomlError Table := do
  match ← parseBytes bytes opts with
  | .table es => pure es
  | other => .error (TomlError.mkAt .syntax {} s!"expected root table, got {other.typeName}")

end Toml.Parser
