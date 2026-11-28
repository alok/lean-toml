/-
Copyright (c) 2026 Alok Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Toml.Error
import Toml.Value
import Toml.Parser
import Toml.Emit
import Toml.FrontMatter

namespace Toml

/-- Parse a UTF-8 TOML 1.0.0 string into a root `Value.table`. -/
def parse (input : String) (opts : ParseOptions := {}) : Except TomlError Value :=
  Parser.parse input opts

/-- Parse a UTF-8 TOML 1.0.0 string into a root `Table`. -/
def parseTable (input : String) (opts : ParseOptions := {}) : Except TomlError Table :=
  Parser.parseTable input opts

/-- Strictly decode UTF-8 bytes and parse TOML 1.0.0 into a root `Value.table`. -/
def parseBytes (bytes : ByteArray) (opts : ParseOptions := {}) : Except TomlError Value :=
  Parser.parseBytes bytes opts

/-- Strictly decode UTF-8 bytes and parse TOML 1.0.0 into a root `Table`. -/
def parseTableBytes (bytes : ByteArray) (opts : ParseOptions := {}) : Except TomlError Table :=
  Parser.parseTableBytes bytes opts

/-- Parse a TOML 1.0.0 string and decode its root table into typed `α` via `FromToml`. -/
def parseAs {α : Type _} [FromToml α] (input : String) (opts : ParseOptions := {}) :
    Except TomlError α := do
  let v ← Parser.parse input opts
  fromToml v

/-- Serialize a `Value.table` as strictly valid TOML 1.0.0. -/
def emit (v : Value) (opts : EmitOptions := {}) : Except TomlError String :=
  Emit.emit v opts

/-- Serialize a `Table` as strictly valid TOML 1.0.0. -/
def emitTable (t : Table) (opts : EmitOptions := {}) : Except TomlError String :=
  Emit.emitTable t opts

/-- Extract and parse `+++` Markdown TOML front matter. -/
def parseFrontMatter (input : String) (opts : ParseOptions := {}) :
    Except TomlError (FrontMatterDoc Value) :=
  FrontMatter.parse input opts

/-- Extract, parse, and decode `+++` Markdown TOML front matter into typed `α`. -/
def parseFrontMatterAs {α : Type _} [FromToml α] (input : String) (opts : ParseOptions := {}) :
    Except TomlError (FrontMatterDoc α) :=
  FrontMatter.parseAs input opts

end Toml
