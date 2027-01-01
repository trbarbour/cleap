import Cleap.Bridge.M159Confirm
import Cleap.Bridge.M98Client
import Cleap.Bridge.M13Client

/-!
# Cleap.Tests.M166ATests: `#logic_neg_confirm` checks a derivation on rows without zeros (step M166A)

doc/reports/REPORT-M166A.md. `M166Tests` compares this command's words, theorems, axioms and refusals with those of the former check, `#m159_before`. Here is what only the public command has to show: what the kernel computes for it, and what its theorem says.
-/

open Cleap.Source (Val)
open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M19Cert
open Cleap.Bridge.M13Client Cleap.Bridge.M98Client
open Lean Meta Elab Command

namespace Cleap.Tests.M166ATests

/-! ## What the kernel computes

`computed` lists the checks that the lemmas of one command state, in an environment that is put back. -/

def checks : List Name := [``M203Fast.confirmFast, ``M203Fast.confirmFastAny, ``M166Rows.confirmRows, ``M166Rows.confirmRowsAny, ``confirm, ``confirmAny]

/-- For each new constant that says `check … = true`: the check. -/
elab "#computed " c:command : command => do
  let s ← get
  withScope (fun s => { s with opts := Elab.async.set s.opts false }) do elabCommand c
  let failed := (← get).messages.hasErrors
  let said := (← getEnv).constants.map₂.toList.filterMap fun (n, i) =>
    if s.env.contains n then none else i.type.eq?.bind fun (_, l, r) => if r.isConstOf ``Bool.true then l.getAppFn.constName?.filter checks.contains else none
  set s
  if failed then throwError "the command failed"
  logInfo m!"{said}"

/- About every value, and about one. Evidence that is no derivation goes the same way, where the check leaves it to `Evidence.ok`. Since step M203A the rows are in a tree, and so the check is `M203Fast`'s. The two former checks, for comparison. -/
/-- info: [Cleap.Bridge.M203Fast.confirmFastAny] -/
#guard_msgs in
#computed #logic_neg_confirm (boxes.replyAny (Request.any (boxes.input 5 1)) runBoxes) by (.guards ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], 1)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 1)⟩], .line 1⟩) as t
/-- info: [Cleap.Bridge.M203Fast.confirmFast] -/
#guard_msgs in
#computed #logic_neg_confirm (oddSame.reply (Request.make oddSame.input (.ofNat 2)) runSame) by (.value ⟨[⟨.sum [(1, .row 0), (1, .row 3)], ([2, 2, 0], -5)⟩, ⟨.div 2 (.line 0), ([1, 1, 0], -2)⟩, ⟨.sum [(1, .row 1), (1, .row 2)], ([-2, -2, 0], 5)⟩, ⟨.sum [(2, .line 1), (1, .line 2)], ([0, 0, 0], 1)⟩], .line 3⟩) as t
/-- info: [Cleap.Bridge.M203Fast.confirmFastAny] -/
#guard_msgs in
#computed #logic_neg_confirm (round3.replyAny (Request.any round3.input) run3) by (.rule (.inl (.freeN 4 [1, 1, 1]))) as t
/-- info: [Cleap.Bridge.M166Rows.confirmRowsAny] -/
#guard_msgs in
#computed #m203_before (round3.replyAny (Request.any round3.input) run3) by (.rule (.inl (.freeN 4 [1, 1, 1]))) as t
/-- info: [Cleap.Bridge.M19Cert.confirmAny] -/
#guard_msgs in
#computed #m159_before (boxes.replyAny (Request.any (boxes.input 5 1)) runBoxes) by (.guards ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], 1)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 1)⟩], .line 1⟩) as t

/-! ## The theorem

It states `confirm`'s claim, and doesn't mention the rows. -/

#guard_msgs (drop info) in
#logic_neg_confirm (boxes.replyAny (Request.any (boxes.input 5 1)) runBoxes) by (.guards ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], 1)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 1)⟩], .line 1⟩) as checkedOnRows
example : AbsentBy boxes.negTable (boxes.input 5 1).env boxes.negQuery.body (.guards ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], 1)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 1)⟩], .line 1⟩) := boxes.checkedOnRows
/-- info: 'Cleap.Bridge.M98Client.boxes.checkedOnRows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms boxes.checkedOnRows

/-! ## Evidence that the kernel can't unfold

The one place where other words are shown than before: the kernel's own error, which names the check that it computed. -/

opaque dark : M23Round.Derivation := ⟨[], .row 0⟩
/--
error: (kernel) declaration type mismatch, '_private.Cleap.Tests.M166ATests.0._proof_33' has type
  true = true
but it is expected to have type
  M203Fast.confirmFastAny boxes.negTable (boxes.input 5 1).env boxes.negQuery.body (Evidence.guards dark) = true
-/
#guard_msgs in
#logic_neg_confirm (boxes.replyAny (Request.any (boxes.input 5 1)) runBoxes) by (.guards dark) as unseen

end Cleap.Tests.M166ATests
