/-
Step I15 (doc/TASK-I15.md N2): what an `.olean` file holds, one line for each part, so that two of them can be
compared. Run by scripts/module_experiment.py; by hand: `lean --run scripts/public-file.lean FILE.olean`.

A line is `<part> <name> <hash>`: the part is the constant's kind as this file shows it (a definition whose body is
hidden shows as `axiom`), or `extension` with the hash of its entries' number (the entries have no common type).
-/
import Lean
open Lean

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

def main (args : List String) : IO UInt32 := do
  let [file] := args | IO.eprintln "usage: public-file.lean FILE.olean"; return 2
  let (data, _) ← readModuleData file
  for c in data.constants do
    IO.println s!"{kindOf c} {c.name} {mixHash (hash c.type) (hash (c.value? (allowOpaque := true)))}"
  for (n, es) in data.entries do
    if es.size > 0 then IO.println s!"extension {n} {es.size}"
  return 0
