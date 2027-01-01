import Cleap.Tests.M203Tests

/-!
# Cleap.Tests.M203ATests: `#logic_neg_confirm` with the functions of `M203Fast` (step M203A)

doc/reports/REPORT-M203A.md. `M203Tests` compares the command with the one before, `#m203_before`, on every kind of evidence and refusal, and `M166ATests` shows what the kernel computes. Here is what happens where the new check stops at the recursion depth.
-/

open Cleap.Source (Val)
open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M23Round (Derivation Line)
open Cleap.Bridge.M121Client Cleap.Bridge.M98Client
open Cleap.Bridge.M121Long (baked)
open Cleap.Tests.M166Tests Cleap.Tests.M203Tests
open Lean Elab Command

namespace Cleap.Tests.M203ATests

/-- The bakery's derivation, and one more line, which adds up `n` rows with the multiplier 0 and says that nothing is at most `k`. -/
def longSum (n : Nat) (k : Int) : Derivation := let D := baked 12 ten 48; ⟨D.lines ++ [⟨.sum ((List.range n).map fun _ => (0, .row 0)), (at_ 10 0 0, k)⟩], D.last⟩

/-- Which checks the kernel accepted for the command `c`, in an environment that is put back. -/
elab "#accepted_by " c:command : command => do
  let s ← get
  withScope (fun s => { s with opts := Elab.async.set s.opts false }) do elabCommand c
  let failed := (← get).messages.hasErrors
  let said := (← getEnv).constants.map₂.toList.filterMap fun (n, i) =>
    if s.env.contains n then none else i.type.eq?.bind fun (_, l, r) => if r.isConstOf ``Bool.true then l.getAppFn.constName? else none
  set s
  logInfo (if failed then "none" else m!"{said}")

/-! **A line that adds up more than about 1,000 rows** is too deep for the new check. Then the one before decides, so what was accepted still is. -/

/-- info: [Cleap.Bridge.M206Lazy.confirmMixedAny] -/
#guard_msgs in
#accepted_by #logic_neg_confirm (bakery.replyAny (Request.any (bakery.input 48)) runBakery) by (.guards (longSum 800 0)) as t
/-- info: [Cleap.Bridge.M166Rows.confirmRowsAny] -/
#guard_msgs in
#accepted_by #logic_neg_confirm (bakery.replyAny (Request.any (bakery.input 48)) runBakery) by (.guards (longSum 1300 0)) as t

/-! With a lower depth limit a shorter sum is too deep already, and the check before gets its turn too. -/

/-- info: [Cleap.Bridge.M206Lazy.confirmMixedAny] -/
#guard_msgs in
set_option maxRecDepth 100 in
#accepted_by #logic_neg_confirm (bakery.replyAny (Request.any (bakery.input 48)) runBakery) by (.guards (longSum 100 0)) as t
/-- info: [Cleap.Bridge.M166Rows.confirmRowsAny] -/
#guard_msgs in
set_option maxRecDepth 100 in
#accepted_by #logic_neg_confirm (bakery.replyAny (Request.any (bakery.input 48)) runBakery) by (.guards (longSum 300 0)) as t

/-- Whether there is such a line, in each kind of evidence. -/
example : M203Fast.longSum (.guards (longSum 500 0)) = false ∧ M203Fast.longSum (.guards (longSum 501 0)) = true ∧ M203Fast.longSum (.value (longSum 501 0)) = true ∧ M203Fast.longSum (.rule (.inl (.freeN 4 [1, 1, 1]))) = false := by decide +kernel

/- The words are those of the command before: right evidence, a wrong first line and a wrong last line, and evidence that is too deep for both checks. -/
/--
info: accepted, by [Quot.sound, propext]
#: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0] with the constant 4
#: this evidence is refused, but the reason can't be read:
#: The check stopped at the recursion depth limit. Whether this evidence is valid remains undecided.
-/
#guard_msgs in
#equal bakery (bakery.replyAny (Request.any (bakery.input 48)) runBakery) | (.guards (longSum 1300 0)) | (.guards (saying 0 (at_ 10 0 (-1), 5) (longSum 1300 0))) | (.guards (longSum 1300 1)) | (.guards (longSum 2600 0))

/-! ## The theorem

It states `confirm`'s claim, and mentions no check, whichever was used. -/

#guard_msgs (drop info) in
#logic_neg_confirm (bakery.replyAny (Request.any (bakery.input 48)) runBakery) by (.guards (longSum 1300 0)) as checkedBefore
example : M19Cert.AbsentBy bakery.negTable (bakery.input 48).env bakery.negQuery.body (.guards (longSum 1300 0)) := bakery.checkedBefore
#guard_msgs (drop info) in
#logic_neg_confirm (bakery.replyAny (Request.any (bakery.input 48)) runBakery) by (.guards (baked 12 ten 48)) as checkedInTree
example : M19Cert.AbsentBy bakery.negTable (bakery.input 48).env bakery.negQuery.body (.guards (baked 12 ten 48)) := bakery.checkedInTree
/-- info: 'Cleap.Bridge.M121Client.bakery.checkedInTree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms bakery.checkedInTree

end Cleap.Tests.M203ATests
