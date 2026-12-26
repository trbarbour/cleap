import Cleap.Meta.Body

/-! Step M48: every rule table that a module of this tree generates, with its enabled roots, one a line. `run.sh` compares the lists of the tree and of its changed copies.
The tables are read as they are written, so a value of another form is reported and never guessed. -/

open Lean

/-- The constructors in a list that is written out. -/
partial def names : Expr → Option (List String)
  | e =>
    if e.isAppOfArity ``List.nil 1 then some [] else
    if e.isAppOfArity ``List.cons 3 then do
      let .const (.str _ s) _ := e.appFn!.appArg!.appArg! | none
      return s :: (← names e.appArg!)
    else none

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Cleap.Bridge.AuditAllImports }, { module := `CleapTests }] {}
  let mut out := #[]
  for (n, c) in env.constants.map₁.toList do
    let .str _ s := n | continue
    if s != "negTable" then continue
    let some v := Cleap.Meta.valueOrProof? c | out := out.push s!"{n}\tno value"
    match names (v.getAppArgs[1]?.getD v) with
    | some rs => out := out.push s!"{n}\t{", ".intercalate rs}"
    | none => out := out.push s!"{n}\tnot read"
  IO.println ("\n".intercalate (out.qsort (· < ·)).toList)
