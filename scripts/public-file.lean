/-
Step I15 (doc/TASK-I15.md N2): what an `.olean` file holds, one line for each part, so that two of them can be
compared. Run by scripts/module_experiment.py; by hand: `lean --run scripts/public-file.lean FILE.olean`.
With `--leaks FILE.olean...` it lists the equation lemmas that give away a hidden body (exit code 1 if there is one).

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

/-- The definition whose body the theorem `n` states, if `n` is named as an equation lemma: `f.eq_1`, `f.eq_def`,
`f.eq_unfold`, or a splitter's or a matcher's lemma of `f`. -/
def statesBodyOf? (n : Name) : Option Name :=
  match n with
  | .str f s => if s == "eq_def" || s == "eq_unfold" || (s.startsWith "eq_" && (s.drop 3).isNat) then some f else none
  | _ => none

/-- The hidden definitions whose bodies the file states all the same (step I15.3): an equation lemma of a constant
that the file shows as an axiom, or doesn't show, as it doesn't a private one. -/
def leaks (data : ModuleData) : Array Name :=
  let shown : NameSet := data.constants.foldl (init := {}) fun s c => if c matches .axiomInfo _ then s else s.insert c.name
  data.constants.filterMap fun c => do
    let f ← statesBodyOf? c.name
    guard (!shown.contains f && !shown.contains (privateToUserName f))
    return c.name

def main (args : List String) : IO UInt32 := do
  if let "--leaks" :: files := args then
    let mut found := false
    for file in files do
      let (data, _) ← readModuleData file
      unless data.isModule do IO.eprintln s!"{file}: not compiled from a file with a `module` header"; return 2
      for n in leaks data do
        found := true
        IO.println s!"{file}: {n}"
    return if found then 1 else 0
  let [file] := args | IO.eprintln "usage: public-file.lean [--leaks] FILE.olean"; return 2
  let (data, _) ← readModuleData file
  for c in data.constants do
    IO.println s!"{kindOf c} {c.name} {mixHash (hash c.type) (hash (c.value? (allowOpaque := true)))}"
  for (n, es) in data.entries do
    if es.size > 0 then IO.println s!"extension {n} {es.size}"
  return 0
