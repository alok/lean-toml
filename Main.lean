/-
Copyright (c) 2026 Alok Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Toml.CLI

def main (args : List String) : IO UInt32 :=
  Toml.CLI.main args
