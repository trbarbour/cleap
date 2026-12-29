import Cleap.Tests.REP154Six

/-!
# The kernel checks the environments that fractions settle (step REP154)

Not a part of the build. From the root of the repository:

```text
python3 scripts/rep154/parts.py --certificates /tmp/parts.txt
lake build Cleap.Tests.REP154Six
REP154_PARTS=/tmp/parts.txt lake env lean scripts/rep154/Kernel.lean
```

Each line of the file has the number of a form, the six numbers of further choices, and three numbers for each pair of
weights: the two numerators and the common denominator. The file isn't trusted: for each line the kernel checks a proof
of `Mostly`, that nine tests are enough in this environment. A line that it refuses is an error, and so is one that
names an environment for the second time.
-/

open Lean Elab Command Term Meta
open Cleap.Tests.REP143Six (of)
open Cleap.Tests.REP154Six (certificate)
open Cleap.Trace.Obs.FieldsEnv.Nine (Frac Parted₂ Mostly)

/-- The pairs of weights at the end of a line. -/
def weights : List Nat → CommandElabM (List (TSyntax `term))
  | [] => return []
  | x :: y :: m :: l => return (← `(Frac.mk $(quote x) $(quote y) $(quote m))) :: (← weights l)
  | _ => throwError "no triples"

/-- Adds the theorem for one line. The kernel checks it, or this throws. The result is the theorem's axioms. -/
def checkLine (index : Nat) (line : String) : CommandElabM (Array Name) := do
  let some (form :: rest) := (line.splitOn " ").mapM String.toNat? | throwError "no numbers"
  unless 6 < rest.length do throwError "no six runs with weights"
  let name := .mkSimple s!"line{index}"
  let pairs := (← weights (rest.drop 6)).toArray
  let value ← liftTermElabM do
    let d ← elabTermEnsuringType (← `(of $(quote form) $(quote (rest.take 6)))) none
    let l ← elabTermAndSynthesize (← `([$pairs,*])) (some (mkApp (mkConst ``List [0]) (mkConst ``Frac)))
    let l ← instantiateMVars l
    let p := mkApp2 (mkConst ``Parted₂) (← instantiateMVars d) l
    let yes := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
    let h := mkApp3 (mkConst ``of_decide_eq_true) p (← synthInstance (mkApp (mkConst ``Decidable) p)) yes
    return mkApp3 (mkConst ``certificate) (← instantiateMVars d) l h
  let d := value.getAppArgs[0]!
  liftCoreM <| addDecl <| .thmDecl { name, levelParams := [], type := mkApp (mkConst ``Mostly) d, value }
  liftCoreM <| collectAxioms name

-- `addDecl` has to wait for the kernel.
set_option Elab.async false

run_cmd do
  let some file ← IO.getEnv "REP154_PARTS" | throwError "REP154_PARTS names no file"
  let lines := (← IO.FS.lines file).toList
  let mut axioms : Array Name := #[]
  let mut seen : List String := []
  let mut refused := 0
  for (line, i) in lines.zipIdx do
    let env := " ".intercalate ((line.splitOn " ").take 7)
    try
      if seen.contains env then throwError "for the second time"
      for a in ← checkLine i line do unless axioms.contains a do axioms := axioms.push a
      seen := env :: seen
    catch e =>
      refused := refused + 1
      logError m!"{line}: {e.toMessageData}"
  logInfo m!"{lines.length - refused} of {lines.length} environments: the kernel has a proof of `Mostly`. \
    Axioms: {axioms}"
