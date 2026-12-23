import Lean

/-!
Constants that several modules hold under one name with different bodies or proofs (step I17B, part 3): Lean makes
an equation lemma in each module that asks for it, and an environment keeps the first. So the scope, like the
audits, sees one copy, and the others have to be judged by themselves.

`lake env lean --run Copies.lean DIRECTORY OUT`, in a built tree. `OUT` gets, for each copy that differs from the first
one in the order of `DIRECTORY/modules.txt`, its name and its module. A copy with another statement is an error.
-/

open Lean

/-- Whether two constants of one name are the same declaration. -/
def same (a b : ConstantInfo) : Bool :=
  let body (c : ConstantInfo) : Option Expr := match c with
    | .thmInfo t => some t.value
    | _ => c.value? (allowOpaque := true)
  body a == body b

unsafe def main (args : List String) : IO UInt32 := do
  let [dir, out] := args | IO.eprintln "usage: Copies.lean DIRECTORY OUT"; return 2
  initSearchPath (← findSysroot)
  let mut first : Std.HashMap Name ConstantInfo := {}
  let mut copies := 0
  let mut rows := #[]
  for m in ← IO.FS.lines (System.FilePath.mk dir / "modules.txt") do
    let (data, _) ← readModuleData (← findOLean m.toName)
    for ci in data.constants do
      match first[ci.name]? with
      | none => first := first.insert ci.name ci
      | some other =>
        copies := copies + 1
        if other.type != ci.type || other.levelParams != ci.levelParams then
          IO.eprintln s!"{ci.name}: another statement in {m}"
          return 1
        unless same other ci do rows := rows.push s!"{ci.name}\t{m}\n"
  IO.FS.writeFile out (String.join rows.toList)
  IO.println s!"{copies} further copies, {rows.size} of them with another body or proof"
  return 0
