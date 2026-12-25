/-! Step I32: what a script leaves in the environment. `drivers.py` puts this text at the end of a copy of the script. -/

open Lean in
run_cmd do
  let env ← getEnv
  let fresh := env.constants.foldStage2 (fun acc n _ => acc.insert n) ({} : NameSet)
  let sparse (n : Name) : Bool := match n with | .str _ s => s.startsWith "_sparseCasesOn" | _ => false
  -- For each constant of this file: does it rest on a sparse case split of this file, and on which axioms?
  let mut told : Array String := #[]
  for n in fresh do
    if n.isInternalDetail then continue
    let mut seen : NameSet := {}
    let mut todo := #[n]
    let mut found := false
    while h : todo.size ≠ 0 do
      let c := todo.back (by omega)
      todo := todo.pop
      if seen.contains c || !fresh.contains c then continue
      seen := seen.insert c
      if sparse c then found := true
      if let some info := env.find? c then todo := todo ++ info.getUsedConstantsAsSet.toArray
    let axioms ← Elab.Command.liftCoreM (collectAxioms n)
    told := told.push s!"FRESH\t{privateToUserName n}\t{if found then "sparse" else "full"}\t{(axioms.qsort Name.lt).toList}"
  for n in fresh do if sparse n then told := told.push s!"SPARSE\t{privateToUserName n}"
  for t in told.qsort (· < ·) do IO.println t
