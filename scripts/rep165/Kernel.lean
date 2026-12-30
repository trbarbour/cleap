import Cleap.Tests.REP165Six

/-!
# The kernel checks the environments with six runs where the counts of ends have no solution (step REP165)

Not a part of the build. From the root of the repository:

```text
python3 scripts/rep165/ends.py --certificates /tmp/met.txt
lake build Cleap.Tests.REP165Six
REP165_MET=/tmp/met.txt lake env lean scripts/rep165/Kernel.lean
```

Each line of the file has the number of a form and the six numbers of further choices. The file isn't trusted: for each
line the kernel checks a proof of `Met₂`, so nine tests are enough in this environment. A line that it refuses is an
error, and so is one that comes for the second time. A long file can be split, and its parts checked side by side.
-/

open Lean Elab Command Term Meta
open Cleap.Tests.REP143Six (of)
open Cleap.Trace.Obs.FieldsEnv.Nine (Met₂)

/-- Adds the theorem for one line. The kernel checks it, or this throws. The result is the theorem's axioms. -/
def checkLine (index : Nat) (line : String) : CommandElabM (Array Name) := do
  let some (form :: rest) := (line.splitOn " ").mapM String.toNat? | throwError "no numbers"
  unless rest.length = 6 do throwError "no six runs"
  let name := .mkSimple s!"line{index}"
  let (type, value) ← liftTermElabM do
    let d ← instantiateMVars (← elabTermEnsuringType (← `(of $(quote form) $(quote rest))) none)
    let p := mkApp (mkConst ``Met₂) d
    let yes := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
    return (p, mkApp3 (mkConst ``of_decide_eq_true) p (← synthInstance (mkApp (mkConst ``Decidable) p)) yes)
  liftCoreM <| addDecl <| .thmDecl { name, levelParams := [], type, value }
  liftCoreM <| collectAxioms name

-- `addDecl` has to wait for the kernel.
set_option Elab.async false

run_cmd do
  let some file ← IO.getEnv "REP165_MET" | throwError "REP165_MET names no file"
  let mut axioms : Array Name := #[]
  let mut seen : Std.HashSet String := {}
  let mut refused := 0
  let mut count := 0
  for line in (← IO.FS.lines file) do
    count := count + 1
    try
      if seen.contains line then throwError "for the second time"
      for a in ← checkLine count line do unless axioms.contains a do axioms := axioms.push a
      seen := seen.insert line
    catch e =>
      refused := refused + 1
      logError m!"{line}: {e.toMessageData}"
  logInfo m!"{count - refused} of {count} environments: the kernel has a proof of `Met₂`. Axioms: {axioms}"
