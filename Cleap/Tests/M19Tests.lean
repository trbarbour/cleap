import Cleap.Bridge.M12Client
import Cleap.Bridge.M14Client
import Cleap.Bridge.M15Tests
import Cleap.Bridge.M19Client
import Cleap.Bridge.M19Confirm

/-!
# Cleap.Tests.M19Tests: a "no result" confirmed by its certificate alone, and what that doesn't say (step M19)

doc/TASK-LEAN-AFTER-476.md, M19; doc/reports/REPORT-M19.md. The times are measured outside the library, by `scripts/m19`.
-/

open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M12Client Cleap.Bridge.M13Client Cleap.Bridge.M14Client Cleap.Bridge.M15Client Cleap.Bridge.M19Client
open Cleap.Bridge.M19Cert
open Cleap.Bridge.ValRule (libXV libXVChecker)
open Cleap.Source (Total Derives)

namespace Cleap.Tests.M19Tests

/-! ## Replay of one guard certificate and one value's exclusion

The command's reply on `round3` is "undecided", since its table adds up two guards at a time. -/

/--
info: #logic_neg_confirm Cleap.Bridge.M13Client.round3: Cleap.Bridge.M13Client.round3.given: there is no result at this input
evidence: Evidence.rule (Sum.inl (AbsCases.CertX.freeN 4 [1, 1, 1]))
The kernel checked the evidence, and no search. That the table's reply holds this evidence is not claimed, nor which other rules apply
-/
#guard_msgs in
#logic_neg_confirm (round3.replyAny (Request.any round3.input) run3) by (.rule (.inl (.freeN 4 [1, 1, 1]))) as given

/- Without `by`, the finder of step M14 supplies the same. -/
/--
info: #logic_neg_confirm Cleap.Bridge.M13Client.round3: Cleap.Bridge.M13Client.round3.found: there is no result at this input
evidence: Evidence.rule (Sum.inl (AbsCases.CertX.freeN 4 [1, 1, 1]))
The kernel checked the evidence, and no search. That the table's reply holds this evidence is not claimed, nor which other rules apply
-/
#guard_msgs in
#logic_neg_confirm (round3.replyAny (Request.any round3.input) run3) as found

/--
info: round3.found : AbsentBy round3.negTable round3.input.env round3.negQuery.body
  (Evidence.rule (Sum.inl (AbsCases.CertX.freeN 4 [1, 1, 1])))
-/
#guard_msgs in
#check @round3.found

/-- **What follows for a user.** -/
theorem round3_none : Cleap.Bridge.AbsRules.Excl (Inp.env round3.input) round3.negQuery.body := round3.found.absent

/- One value, which the table leaves open. That the value is total comes from the request. -/
/--
info: #logic_neg_confirm Cleap.Bridge.M13Client.pinned: Cleap.Bridge.M13Client.pinned.not1: the value `Source.Val.ofNat
  1` is no result at this input
evidence: Evidence.sum [1, 1, 0, 2]
The kernel checked the evidence, and no search. That the table's reply holds this evidence is not claimed, nor which other rules apply
-/
#guard_msgs in
#logic_neg_confirm (pinned.reply (Request.value pinned.input (.ofNat 1)) runP) as not1

theorem pinned_one : ¬ Derives (Inp.env pinned.input) pinned.negQuery.body (.ofNat 1) := pinned.not1.excluded

/- **The present command takes it already**, as a refutation supplied with the request. It then says "excluded". It asks its table all the
same, and it can't name the evidence. -/
/--
info: excluded: output excluded by a direct refutation, proved independently; rule applicability unknown (the checker's knowledge of the table is not supplied)
searches of the table not exact at this input: valueClash (checker: libXVChecker)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show pinned.reply (Request.value pinned.input (.ofNat 1) rfl (some ⟨pinned.not1.excluded⟩)) runP

/- An equation may have a negative multiplier. -/
/--
info: #logic_neg_confirm Cleap.Bridge.M19Client.equation: Cleap.Bridge.M19Client.equation.none: there is no result at this input
evidence: Evidence.rule (Sum.inl (AbsCases.CertX.freeN 3 [-1, 1, 1]))
The kernel checked the evidence, and no search. That the table's reply holds this evidence is not claimed, nor which other rules apply
-/
#guard_msgs in
#logic_neg_confirm (equation.replyAny (Request.any equation.input) runE) as none

/-! ## What a valid certificate doesn't say

`raised` and `summed` have the same guards and the same rules in another order. The sum of the guards refutes both. -/

/--
info: #logic_neg_confirm Cleap.Bridge.M19Client.raised: Cleap.Bridge.M19Client.raised.sum: there is no result at this input
evidence: Evidence.rule (Sum.inl (AbsCases.CertX.freeN 1 [1, 1]))
The kernel checked the evidence, and no search. That the table's reply holds this evidence is not claimed, nor which other rules apply
-/
#guard_msgs in
#logic_neg_confirm (raised.replyAny (Request.any raised.input) runR) by (.rule (.inl (.freeN 1 [1, 1]))) as sum
/--
info: #logic_neg_confirm Cleap.Bridge.M19Client.summed: Cleap.Bridge.M19Client.summed.sum: there is no result at this input
evidence: Evidence.rule (Sum.inl (AbsCases.CertX.freeN 1 [1, 1]))
The kernel checked the evidence, and no search. That the table's reply holds this evidence is not claimed, nor which other rules apply
-/
#guard_msgs in
#logic_neg_confirm (summed.replyAny (Request.any summed.input) M19Client.runS) by (.rule (.inl (.freeN 1 [1, 1]))) as sum

/-- The sum, as a certificate of the library. -/
def sum : libXV.Cert := .inl (.freeN 1 [1, 1])

/-- **It isn't said to be the first**: with the same evidence valid in both tables, the command returns it for one only. -/
theorem not_first : (raised.replyAny (Request.any raised.input) runR).outcome.status ≠ .absent sum ∧
    (summed.replyAny (Request.any summed.input) M19Client.runS).outcome.status = .absent sum := by decide +kernel

/-- **An answer of the command's type can hold it all the same.** So the type of an answer doesn't promise the first certificate; only an equation
about the command's reply does. -/
theorem same_type : ∃ a b : AnyAnswer raised.negChecker raised.negQuery raised.negTable (Request.any raised.input) Cleap.Std.N runR,
    a = raised.replyAny (Request.any raised.input) runR ∧ a.outcome.status ≠ .absent sum ∧ b.outcome.status = .absent sum :=
  ⟨_, raised.sum.answer raised.negChecker (req := Request.any raised.input) runR, rfl, not_first.1,
    AbsentBy.answer_status (req := Request.any raised.input) raised.sum runR (by decide)⟩

/-- **Nor that no other rule applies**: the exact listing has three. -/
theorem not_all : (libXVChecker.listAll raised.negTable (Inp.env raised.input) raised.negQuery.body (.ofNat 0)).map libXV.root =
    [.inl .letFree, .inr .guardsClash, .inl .freeN] := by decide +kernel

/- So the command refuses a request for the list. -/
/-- error: #logic_neg_confirm: the request asks for every rule that applies. One certificate doesn't show that a list is complete -/
#guard_msgs in
#logic_neg_confirm (raised.reply (Request.value raised.input (.ofNat 0) (listAll := true)) runR) as list

/- **Nor does a miss say anything**: `control` has no result (`M13Tests`), and no sum of its guards shows it. -/
/--
error: #logic_neg_confirm: no evidence found, and none was supplied:
  freeN: undecided: an elimination with 9 combinations gave 0 vectors, and the check accepts none
This says nothing about the request, nor about the table's other rules
-/
#guard_msgs in
#logic_neg_confirm (control.replyAny (Request.any control.input) runC) as none

/- `pinned` has the result 0, and the reply is the same. -/
/--
error: #logic_neg_confirm: no evidence found, and none was supplied:
  freeN: no sum of these guards refutes them, and no elimination was started: there are at most two
  valueClash, with the value's equation: undecided: an elimination with 3 combinations gave 0 vectors, and the check accepts none
This says nothing about the request, nor about the table's other rules
-/
#guard_msgs in
#logic_neg_confirm (pinned.reply (Request.value pinned.input (.ofNat 0)) runP) as not0

/-- **No evidence at all passes for a result.** -/
theorem pinned_zero (w : Evidence) : confirm pinned.negTable (Inp.env pinned.input) pinned.negQuery.body (.ofNat 0) w = false :=
  confirm_of_derives (Total.ofNat 0) M15Tests.pinned_zero w

/-! ## Evidence for another request

Each line changes one thing. The evidence is that of `pinned` at 1 and that of `round3`. -/

/-- The sum of `pinned` at 1. -/
def twice : Evidence := .sum [1, 1, 0, 2]

/-- **The value**: refused at 0, which is a result. At 2 it checks again, so there it is a proof. -/
theorem other_value : [0, 1, 2].map (fun n => refusal? pinned.negTable (Inp.env pinned.input) pinned.negQuery.body (.ofNat n) twice) =
    [some (.sum (.holds (-1))), none, none] := by decide +kernel

/-- **The environment**: the bound of `pinnedBy` is public. With 2 the value 1 is a result. -/
theorem other_environment :
    [0, 1, 2].map (fun k => refusal? pinnedBy.negTable (Inp.env (pinnedBy.input k)) pinnedBy.negQuery.body (.ofNat 1) twice) =
      [none, none, some (.sum (.holds 0))] := by decide +kernel

/-- **The table**: the same term, and a table without `valueClash`. -/
theorem other_table : refusal? pinnedOff.negTable (Inp.env pinnedOff.input) pinnedOff.negQuery.body (.ofNat 1) twice =
    some (.notEnabled (.inr .valueClash)) := by decide +kernel

/-- **A guard**: another constant; and stale evidence, from before the guard `a ≤ 3` was added. -/
theorem other_guard : refusal? pinned2.negTable (Inp.env pinned2.input) pinned2.negQuery.body (.ofNat 1) twice = some (.sum (.holds 0)) ∧
    refusal? pinnedCap.negTable (Inp.env pinnedCap.input) pinnedCap.negQuery.body (.ofNat 1) twice = some (.sum (.length 5 4)) := by
  decide +kernel

/-- **The root**: a rule that the table has, with a certificate that isn't one here; and a rule that it doesn't have. -/
theorem other_root :
    [.rule (.inr (.guardsClash 3 [1, 1])), .rule (.inl .fail)].map
        (refusalAny? round3.negTable (Inp.env round3.input) round3.negQuery.body) =
      [some .fails, some (.notEnabled (.inl .fail))] := by decide +kernel

/-- **The multipliers**: two of them, four, a negative one for an inequality, another sum, and another number of unknowns. Twice the right ones will do. -/
theorem other_multipliers :
    [Cleap.Bridge.AbsCases.CertX.freeN 4 [1, 1], .freeN 4 [1, 1, 1, 0], .freeN 4 [1, 1, -1], .freeN 4 [1, 1, 2], .freeN 3 [1, 1, 1], .freeN 4 [2, 2, 2]].map
        (fun c => refusalAny? round3.negTable (Inp.env round3.input) round3.negQuery.body (.rule (.inl c))) =
      [some (.length 3 2), some (.length 3 4), some (.negative 2 (-1)), some .fails, some (.unknowns 4 3), none] := by decide +kernel

/-- **The scope**: evidence about one value says nothing about every value. -/
theorem other_scope : refusalAny? pinned.negTable (Inp.env pinned.input) pinned.negQuery.body twice = some .oneValue := by decide +kernel

/- The command refuses with the reason, and adds nothing: the name is free afterwards. -/
/--
error: #logic_neg_confirm: this evidence is refused: the sum says 0 ≤ 0, which is no contradiction
Other evidence may exist
-/
#guard_msgs in
#logic_neg_confirm (pinned2.reply (Request.value pinned2.input (.ofNat 1)) run2) by (.sum [1, 1, 0, 2]) as not1
/--
error: #logic_neg_confirm: this evidence is refused: the table doesn't have the rule valueClash
Other evidence may exist
-/
#guard_msgs in
#logic_neg_confirm (pinnedOff.reply (Request.value pinnedOff.input (.ofNat 1)) runO) by (.sum [1, 1, 0, 2]) as not1
/--
error: #logic_neg_confirm: no evidence found, and none was supplied:
  freeN: no sum of these guards refutes them, and no elimination was started: there are at most two
This says nothing about the request, nor about the table's other rules
-/
#guard_msgs in
#logic_neg_confirm (pinnedOff.reply (Request.value pinnedOff.input (.ofNat 1)) runO) as not1
/--
error: #logic_neg_confirm: this evidence is refused: row 1 is an inequality, and its multiplier -1 is negative
Other evidence may exist
-/
#guard_msgs in
#logic_neg_confirm (equation.replyAny (Request.any equation.input) runE) by (.rule (.inl (.freeN 3 [1, -1, 1]))) as again
/-- error: Unknown identifier `pinned2.not1` -/
#guard_msgs in
#check pinned2.not1

/- **A theorem is about its own request**, by its type. -/
/--
error: Type mismatch
  pinned.not1.excluded
has type
  ¬Derives pinned.input.env pinned.negQuery.body (Source.Val.ofNat 1)
but is expected to have type
  ¬Derives pinned2.input.env pinned2.negQuery.body (Source.Val.ofNat 1)
-/
#guard_msgs in
example : ¬ Derives (Inp.env pinned2.input) pinned2.negQuery.body (.ofNat 1) := pinned.not1.excluded

/- A name isn't used twice, and only an answer of a table has a request. -/
/-- error: #logic_neg_confirm: `Cleap.Bridge.M13Client.round3.found` already exists; the generator does not overwrite or reuse it -/
#guard_msgs in
#logic_neg_confirm (round3.replyAny (Request.any round3.input) run3) as found
/-- error: #logic_neg_confirm: `round3.negTable` is not an answer of a table: Table libXV.Root -/
#guard_msgs in
#logic_neg_confirm (round3.negTable) as table

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M19Cert.first_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms first_iff
/-- info: 'Cleap.Bridge.M19Cert.check_of_certified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms check_of_certified
/-- info: 'Cleap.Bridge.M19Cert.absent_of_status' depends on axioms: [propext] -/
#guard_msgs in
#print axioms absent_of_status
/-- info: 'Cleap.Bridge.M19Cert.Enabled.excl' does not depend on any axioms -/
#guard_msgs in
#print axioms Enabled.excl
/-- info: 'Cleap.Bridge.M19Cert.Enabled.answer_status' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Enabled.answer_status
/-- info: 'Cleap.Bridge.M19Cert.ExcludedBy.of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ExcludedBy.of
/-- info: 'Cleap.Bridge.M19Cert.AbsentBy.of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms AbsentBy.of
/-- info: 'Cleap.Bridge.M19Cert.AbsentBy.answer_status' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms AbsentBy.answer_status
/-- info: 'Cleap.Bridge.M19Cert.confirm_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms confirm_of_check
/-- info: 'Cleap.Bridge.M19Cert.refusal?_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms refusal?_none
/-- info: 'Cleap.Bridge.M13Client.round3.given' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms round3.given
/-- info: 'Cleap.Tests.M19Tests.round3_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms round3_none
/-- info: 'Cleap.Bridge.M13Client.pinned.not1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pinned.not1
/-- info: 'Cleap.Tests.M19Tests.not_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms not_first

end Cleap.Tests.M19Tests
