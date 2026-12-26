import Cleap.Bridge.M65Reply
import Cleap.Bridge.M5Client
import Cleap.Bridge.M6Tests
import Cleap.Bridge.M12Client

/-!
# Cleap.Tests.M65Tests: a reply confirmed by one equation, and records that aren't the displayed one (step M65)

doc/TASK-LEAN-AFTER-726.md M65; doc/reports/REPORT-M65.md. The records are written out here. `scripts/m65` reads them by reduction in `Meta`.
-/

open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.ValRule (libXV)
open Cleap.Bridge.M65Reply
open Cleap.Bridge.M5Client

namespace Cleap.Tests.M65Tests

/-- The rules of the table. -/
def rules : List libXV.Root := [.inl .guardAtom, .inl .letFree, .inr .outsideImage, .inr .fibreCover]

/-! ## Exact -/

/-- "Is 4 a result at 2?" -/
noncomputable abbrev four := sum2.reply (Request.value (sum2.input 2) (.ofNat 4)) full

def fourReply : ValueReply := ⟨2, rules, [⟨.budget, 2, none⟩], .hasResult 4 [2, 2], .nothing, none⟩

/-- **One equation for the whole reply.** -/
theorem four_exact : valueReply four = fourReply := by decide +kernel

/-- What it says of the request: with 2 and 2 for the private unknowns the term gives 4. -/
theorem four_says : Reaches [2, 2] (Inp.env (sum2.input 2)) sum2.negQuery.body (Source.Val.ofNat 4) := (ValueValid.of_eq four_exact).says.2

/-- "Is there any result at 2?" The law that made the witness is part of the reply. -/
theorem any_exact : anyReply (sum2.replyAny (Request.any (sum2.input 2)) full) =
    ⟨2, rules, [⟨.budget, 2, none⟩], .hasResult (.ofNat 4) (.generated .twoUnknowns), .nothing, none⟩ := by decide +kernel

noncomputable abbrev gap := M12Client.gap.replyAny (Request.any M12Client.gap.input) ⟨0, defaultSchedule, 2⟩

def gapReply : AnyReply .nat := ⟨2, [.inl .guardAtom, .inl .letFree, .inr .guardsClash], [⟨.budget, 2, none⟩],
  .noCertificate ⟨"libXVChecker", some [.inr .guardsClash]⟩, .why (.shared .spent 1801), some .freeN⟩

/-- **A search that stops**: 1,801 cases are left open, and a rule that the table leaves out has an answer. -/
theorem gap_exact : anyReply gap = gapReply := by decide +kernel

/-- What it says of the request: the checker returned nothing. It doesn't say that there is a result, or none. -/
theorem gap_says : M12Client.gap.negChecker.absent M12Client.gap.negTable (Inp.env M12Client.gap.input) M12Client.gap.negQuery.body = none :=
  (AnyValid.of_eq gap_exact).says

/-! ## Valid, and not the displayed reply -/

/-- "Is 5 a result?", where no rule applies, and the reason is that the result isn't read. -/
noncomputable abbrev miss := M6Tests.twiceOnce.reply (Request.value (M6Tests.twiceOnce.input 2) (.ofNat 5)) ⟨0, defaultSchedule, 2⟩

/-- **Another explanation that is true as well**: the guards have no cycle. Each part of the record is true, and the equation refuses it. -/
theorem other_reason : ValueValid miss ⟨2, rules, [⟨.budget, 2, none⟩], .noRule, .cycle [], none⟩ ∧
    valueReply miss ≠ ⟨2, rules, [⟨.budget, 2, none⟩], .noRule, .cycle [], none⟩ :=
  ⟨of_decide_eq_true (inst := valueDecides _ _) (by decide +kernel), by decide +kernel⟩

/-- **A reason that isn't mentioned.** The same. -/
theorem missing_reason : ValueValid miss ⟨2, rules, [⟨.budget, 2, none⟩], .noRule, .nothing, none⟩ ∧
    valueReply miss ≠ ⟨2, rules, [⟨.budget, 2, none⟩], .noRule, .nothing, none⟩ :=
  ⟨of_decide_eq_true (inst := valueDecides _ _) (by decide +kernel), by decide +kernel⟩

/-- **The weaker equation** accepts a record that doesn't mention the rule left out, and only that. -/
theorem core_omits : { anyReply gap with leftOut := none } = { gapReply with leftOut := none } ∧ anyReply gap ≠ { gapReply with leftOut := none } := by
  rw [gap_exact]; decide

/-! ## Refused: one part wrong at a time -/

theorem wrong_value : valueReply four ≠ { fourReply with status := .hasResult 5 [2, 2] } := by rw [four_exact]; decide
theorem wrong_witness : valueReply four ≠ { fourReply with status := .hasResult 4 [1, 3] } := by rw [four_exact]; decide
theorem wrong_status : valueReply four ≠ { fourReply with status := .noRule } := by rw [four_exact]; decide
theorem wrong_cuts : valueReply four ≠ { fourReply with cuts := [] } := by rw [four_exact]; decide
theorem wrong_names : valueReply four ≠ { fourReply with names := [] } := by rw [four_exact]; decide
theorem wrong_round : valueReply four ≠ { fourReply with round := 3 } := by rw [four_exact]; decide
theorem wrong_leftOut : valueReply four ≠ { fourReply with leftOut := some .parity } := by rw [four_exact]; decide

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M65Reply.ValueValid.of_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ValueValid.of_eq
/-- info: 'Cleap.Bridge.M65Reply.AnyValid.of_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AnyValid.of_eq
/-- info: 'Cleap.Bridge.M65Reply.ValueValid.of_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ValueValid.of_core
/-- info: 'Cleap.Bridge.M65Reply.AnyValid.of_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AnyValid.of_core
/-- info: 'Cleap.Bridge.M65Reply.ValueValid.fixed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ValueValid.fixed
/-- info: 'Cleap.Bridge.M65Reply.AnyValid.fixed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AnyValid.fixed
/-- info: 'Cleap.Bridge.M65Reply.ValueValid.says' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ValueValid.says
/-- info: 'Cleap.Bridge.M65Reply.AnyValid.says' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AnyValid.says
/-- info: 'Cleap.Bridge.M65Reply.mem_trueValueDetails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mem_trueValueDetails
/-- info: 'Cleap.Bridge.M65Reply.mem_trueAnyDetails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mem_trueAnyDetails
/-- info: 'Cleap.Tests.M65Tests.gap_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms gap_exact
/-- info: 'Cleap.Tests.M65Tests.other_reason' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms other_reason
/-- info: 'Cleap.Tests.M65Tests.wrong_names' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms wrong_names

end Cleap.Tests.M65Tests
