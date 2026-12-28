import Cleap.Tests.REP143Six

/-!
# The kernel checks the settled environments with six runs (step REP143)

Not a part of the build. From the root of the repository:

```text
python3 scripts/rep143/runs.py --certificates /tmp/weights.txt
lake build Cleap.Tests.REP143Six
REP143_WEIGHTS=/tmp/weights.txt REP143_PART=0/4 lake env lean scripts/rep143/Kernel.lean
```

and the parts `1/4` to `3/4`. Each line of the file has the number of a form, the six numbers of further choices, and
then one of three things: nothing, if no weights are needed; three numbers for step REP122's condition; or pairs of
weights for step REP132's. The file isn't trusted: for each line the kernel checks a proof of `Most`, that nine tests
are enough in this environment. A line that it refuses is an error.
-/

open Lean Elab Command Term Meta
open Cleap.Tests.REP143Six
open Cleap.Trace.Obs.FieldsEnv.Nine (Kinds Full₂ Weighed₂ Settles₂ Most)

/-- A proof of the decidable proposition `p`, which the kernel evaluates. -/
def kernelProof (p : Expr) : MetaM Expr := do
  let yes := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  return mkApp3 (mkConst ``of_decide_eq_true) p (← synthInstance (mkApp (mkConst ``Decidable) p)) yes

/-- The proof of `Most` for the environment `d` from the numbers that follow it in a line. -/
def proofOf (d : Expr) (numbers : List Nat) : MetaM Expr := do
  let rec pairs : List Nat → MetaM (List (Nat × Nat))
    | [] => return []
    | x :: y :: l => return (x, y) :: (← pairs l)
    | _ => throwError "no pairs"
  match numbers with
  | [] => return mkApp2 (mkConst ``certificate_free) d (← kernelProof (mkOr (mkApp (mkConst ``Kinds) d)
      (mkApp (mkConst ``Full₂) d)))
  | [x, y, i] =>
    let n := [x, y, i].toArray.map toExpr
    return mkApp (mkAppN (mkConst ``certificate_older) (#[d] ++ n))
      (← kernelProof (mkAppN (mkConst ``Weighed₂) (#[d] ++ n)))
  | _ =>
    let l := toExpr (← pairs numbers)
    return mkApp3 (mkConst ``certificate_most) d l (← kernelProof (mkApp2 (mkConst ``Settles₂) d l))

/-- Adds the theorem for one line. The kernel checks it, or this throws. The result is the theorem's axioms. -/
def checkLine (index : Nat) (line : String) : CommandElabM (Array Name) := do
  let some (form :: rest) := (line.splitOn " ").mapM String.toNat? | throwError "no numbers"
  unless 6 ≤ rest.length do throwError "no six runs"
  let name := .mkSimple s!"line{index}"
  let d := mkApp2 (mkConst ``of) (toExpr form) (toExpr (rest.take 6))
  let value ← liftTermElabM <| proofOf d (rest.drop 6)
  liftCoreM <| addDecl <| .thmDecl { name, levelParams := [], type := mkApp (mkConst ``Most) d, value }
  liftCoreM <| collectAxioms name

-- `addDecl` has to wait for the kernel.
set_option Elab.async false

run_cmd do
  let some file ← IO.getEnv "REP143_WEIGHTS" | throwError "REP143_WEIGHTS names no file"
  let some [part, parts] := (((← IO.getEnv "REP143_PART").getD "0/1").splitOn "/").mapM String.toNat?
    | throwError "REP143_PART isn't like 0/4"
  let lines := (← IO.FS.lines file).toList.zipIdx.filter fun a => a.2 % parts == part
  let mut axioms : Array Name := #[]
  let mut refused := 0
  for (line, i) in lines do
    try
      for a in ← checkLine i line do unless axioms.contains a do axioms := axioms.push a
    catch e =>
      refused := refused + 1
      logError m!"{line}: {e.toMessageData}"
  logInfo m!"{lines.length - refused} of {lines.length} environments: the kernel has a proof of `Most`. \
    Axioms: {axioms}"
