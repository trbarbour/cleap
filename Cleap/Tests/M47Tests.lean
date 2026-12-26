import Cleap.Bridge.M47Reply
import Cleap.Bridge.M5Client
import Cleap.Bridge.M1Client
import Cleap.Bridge.M6Tests
import Cleap.Bridge.M12Client

/-!
# Cleap.Tests.M47Tests: a reply as one record, confirmed and refused by the kernel (step M47)

doc/TASK-LEAN-AFTER-654.md M47; doc/reports/REPORT-M47.md. The records are written out here. `scripts/m47` runs the search as a program to get them.
-/

open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.AbsCases (RootX)
open Cleap.Bridge.ValRule (libXV)
open Cleap.Bridge.M47Reply
open Cleap.Bridge.M5Client
open Cleap.Bridge.M1Client

namespace Cleap.Tests.M47Tests

/-- The rules of both tables. -/
def rules : List libXV.Root := [.inl .guardAtom, .inl .letFree, .inr .outsideImage, .inr .fibreCover]

/-- "Is 4 a result at 2?" -/
noncomputable abbrev four := sum2.reply (Request.value (sum2.input 2) (.ofNat 4)) full

def fourReply : ValueReply := ⟨2, rules, [⟨.budget, 2, none⟩], .hasResult 4 [2, 2], .nothing, none⟩

/-! ## Confirmed -/

/-- **One equation confirms the whole record**: the kernel runs the function and compares. -/
theorem four_holds : ValueHolds four fourReply := .of_eq (by decide +kernel)

/-- What it says of the request: with 2 and 2 for the private unknowns the term gives 4. -/
theorem four_says : Reaches [2, 2] (Inp.env (sum2.input 2)) sum2.negQuery.body (Source.Val.ofNat 4) := four_holds.says.2

/-- info: "has a result: 4, with a = 2 and b = 2 (checked: every guard holds there, and the result is the requested value)\ncuts of the round, beside the outcome: budget cut at stage 2" -/
#guard_msgs in #eval valueText ["b", "a", "lo"] fourReply

/-- "Is there any result at 2?" The law that made the witness is confirmed with it. -/
theorem any_holds : AnyHolds (sum2.replyAny (Request.any (sum2.input 2)) full)
    ⟨2, rules, [⟨.budget, 2, none⟩], .hasResult (.ofNat 4) (.generated .twoUnknowns), .nothing, none⟩ := .of_eq (by decide +kernel)

/-! ### Misses -/

/-- "Is 5 a result?", where no rule applies. -/
noncomputable abbrev miss := M6Tests.twiceOnce.reply (Request.value (M6Tests.twiceOnce.input 2) (.ofNat 5)) ⟨0, defaultSchedule, 2⟩

def missReply : ValueReply := ⟨2, rules, [⟨.budget, 2, none⟩], .noRule, .unread .result, none⟩

/-- The record says why, and that is confirmed with it. -/
theorem miss_holds : ValueHolds miss missReply := .of_eq (by decide +kernel)

noncomputable abbrev gap := M12Client.gap.replyAny (Request.any M12Client.gap.input) ⟨0, defaultSchedule, 2⟩

/-- **A search that stops**: 1,801 cases are left open, and a rule that the table leaves out has an answer. The kernel repeats the search. -/
theorem gap_holds : AnyHolds gap ⟨2, [.inl .guardAtom, .inl .letFree, .inr .guardsClash], [⟨.budget, 2, none⟩],
    .noCertificate ⟨"libXVChecker", some [.inr .guardsClash]⟩, .why (.shared .spent 1801), some .freeN⟩ := .of_eq (by decide +kernel)

/-- What it says of the request: the checker returned nothing. It doesn't say that there is a result, or none. -/
theorem gap_says : M12Client.gap.negChecker.absent M12Client.gap.negTable (Inp.env M12Client.gap.input) M12Client.gap.negQuery.body = none := gap_holds.says

/-- An input that isn't total. -/
theorem undefined_holds : AnyHolds (bounded.replyAny (Request.any (.bot : Source.Val .nat)) ⟨0, defaultSchedule, 2⟩)
    ⟨2, bounded.negTable.names, [], .unattainable, .nothing, none⟩ := .of_eq (by decide +kernel)

/-! ## Refused: one part wrong at a time -/

theorem wrong_value : ¬ ValueHolds four ⟨2, rules, [⟨.budget, 2, none⟩], .hasResult 5 [2, 2], .nothing, none⟩ :=
  of_decide_eq_false (inst := valueDecides _ _) (by decide +kernel)

theorem wrong_source : ¬ ValueHolds four ⟨2, rules, [⟨.budget, 2, none⟩], .hasResult 4 [1, 3], .nothing, none⟩ :=
  of_decide_eq_false (inst := valueDecides _ _) (by decide +kernel)

theorem wrong_status : ¬ ValueHolds four ⟨2, rules, [⟨.budget, 2, none⟩], .noRule, .nothing, none⟩ :=
  of_decide_eq_false (inst := valueDecides _ _) (by decide +kernel)

theorem wrong_cuts : ¬ ValueHolds four ⟨2, rules, [], .hasResult 4 [2, 2], .nothing, none⟩ :=
  of_decide_eq_false (inst := valueDecides _ _) (by decide +kernel)

theorem wrong_reason : ¬ ValueHolds four ⟨2, rules, [⟨.budget, 2, none⟩], .hasResult 4 [2, 2], .unread .result, none⟩ :=
  of_decide_eq_false (inst := valueDecides _ _) (by decide +kernel)

theorem wrong_leftOut : ¬ ValueHolds four ⟨2, rules, [⟨.budget, 2, none⟩], .hasResult 4 [2, 2], .nothing, some .parity⟩ :=
  of_decide_eq_false (inst := valueDecides _ _) (by decide +kernel)

def missingReply : ValueReply := ⟨2, rules, [⟨.budget, 2, none⟩], .noRule, .nothing, none⟩

/-- **What is missing isn't wrong**: a record without its reason holds, part by part. The equation refuses it. -/
theorem missing_reason : ValueHolds miss missingReply ∧ valueReply miss ≠ missingReply :=
  ⟨of_decide_eq_true (inst := valueDecides _ _) (by decide +kernel), by decide +kernel⟩

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M47Reply.valueReply_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms valueReply_holds
/-- info: 'Cleap.Bridge.M47Reply.anyReply_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms anyReply_holds
/-- info: 'Cleap.Bridge.M47Reply.ValueHolds.of_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ValueHolds.of_eq
/-- info: 'Cleap.Bridge.M47Reply.AnyHolds.of_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AnyHolds.of_eq
/-- info: 'Cleap.Bridge.M47Reply.ValueHolds.says' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ValueHolds.says
/-- info: 'Cleap.Bridge.M47Reply.AnyHolds.says' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AnyHolds.says
/-- info: 'Cleap.Tests.M47Tests.four_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms four_holds
/-- info: 'Cleap.Tests.M47Tests.gap_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms gap_holds
/-- info: 'Cleap.Tests.M47Tests.wrong_status' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms wrong_status
/-- info: 'Cleap.Tests.M47Tests.missing_reason' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms missing_reason

end Cleap.Tests.M47Tests
