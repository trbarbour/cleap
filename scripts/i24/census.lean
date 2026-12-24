import Cleap.Bridge.AuditAllImports

/-!
Step I24 (doc/TASK-LEAN-AFTER-451.md): the two checks of `addGenTheorem`, on every generated theorem of the library. By
hand, after `lake build`, about three minutes:

    lake env lean scripts/i24/census.lean

Each generated theorem without universe levels is checked again: by `Meta` (`Meta.check`, and the comparison of its
type with the statement), and by the kernel under another name. The environment is left as it was. Any refusal is an
error. One line for each command that recorded what it generated; the theorems without a recorded command, which are
the lifter's evidence proofs for the most part, are together. A theorem's record doesn't say which function added it.
-/

open Lean Meta Elab Command

namespace Cleap.I24.Census

/-- The theorems of one command: how many, and the nanoseconds of the two checks. -/
structure Total where
  count : Nat := 0
  byMeta : Nat := 0
  byKernel : Nat := 0

def Total.add (t : Total) (byMeta byKernel : Nat) : Total :=
  { count := t.count + 1, byMeta := t.byMeta + byMeta, byKernel := t.byKernel + byKernel }

def ms (ns : Nat) : String := s!"{ns / 1000000} ms"

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut totals : Std.HashMap Name Total := {}
  let mut each : Array (Name × Nat × Nat) := #[]
  for n in Cleap.Meta.generatedProofExt.getState env do
    let some (.thmInfo t) := env.find? n | continue
    unless t.levelParams.isEmpty do continue
    let start ← IO.monoNanosNow
    unless ← liftTermElabM (do Meta.check t.value; isDefEq (← inferType t.value) t.type) do
      throwError "{n}: its proof does not have its statement, for `Meta`"
    let middle ← IO.monoNanosNow
    if let .error e := env.addDeclCore 0 0 (.thmDecl { t with name := `i24 ++ n }) none then
      throwError "the kernel refuses {n}: {e.toMessageData (← getOptions)}"
    let stop ← IO.monoNanosNow
    let command := (Cleap.Meta.findIn Cleap.Meta.declOriginExt env n).getD (.mkSimple "no recorded command")
    totals := totals.insert command ((totals.getD command {}).add (middle - start) (stop - middle))
    each := each.push (n, middle - start, stop - middle)
  for (command, t) in totals.toArray.qsort fun a b => a.2.byMeta > b.2.byMeta do
    IO.println s!"{command}: {t.count} theorems, Meta {ms t.byMeta}, kernel {ms t.byKernel}"
  IO.println "The slowest for `Meta`:"
  for (n, m, k) in (each.qsort fun a b => a.2.1 > b.2.1).take 10 do
    IO.println s!"{n}: Meta {ms m}, kernel {ms k}"

end Cleap.I24.Census
