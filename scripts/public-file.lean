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

/-- The constants that a file shows with their bodies, or that have none by their kind. -/
def shownIn (data : ModuleData) : Array Name :=
  data.constants.filterMap fun c => if c matches .axiomInfo _ then none else some c.name

/-- The equation lemmas of `data` that give away a hidden body (step I15.3): of a constant that is not in `shown`.
`shown` is what all the files read show, and what Lean's own `Init` does: a client may state the body of another
module's **exposed** definition, by the same kind of lemma (step I18). -/
def leaks (shown : Name → Bool) (data : ModuleData) : Array Name :=
  data.constants.filterMap fun c => do
    let f ← statesBodyOf? c.name
    guard (!shown f && !shown (privateToUserName f))
    return c.name

def main (args : List String) : IO UInt32 := do
  if let "--leaks" :: files := args then
    initSearchPath (← findSysroot)
    let core ← importModules #[{ module := `Init }] {} (loadExts := false)
    let mut read : Array (String × ModuleData) := #[]
    for file in files do
      let (data, _) ← readModuleData file
      unless data.isModule do IO.eprintln s!"{file}: not compiled from a file with a `module` header"; return 2
      read := read.push (file, data)
    let ours : NameSet := read.foldl (fun s (_, data) => (shownIn data).foldl (·.insert ·) s) {}
    let mut found := false
    for (file, data) in read do
      for n in leaks (fun f => ours.contains f || core.contains f) data do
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
