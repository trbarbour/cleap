import Cleap.Bridge.M81Shown
import Cleap.Bridge.M12Client

/-!
# Cleap.Tests.M81Tests: a hidden rule, and evidence that there is none (step M81)

doc/reports/REPORT-M81.md.
-/

namespace Cleap.Tests.M81Tests

open Cleap.Bridge.NegTable
open Cleap.Bridge.M65Reply
open Cleap.Bridge.M81Shown
open Cleap.Bridge.ValRule (libXV)

/-- A reply that names a rule left out, and the same without it. -/
def named : ValueReply := ⟨0, [], [], .noRule, .nothing, some .parity⟩
def hidden : ValueReply := { named with leftOut := none }

/-- **One core, two messages**: so the message can't be made from the core. -/
theorem two_messages : core named = core hidden ∧ valueText [] named ≠ valueText [] hidden := ⟨rfl, by decide +kernel⟩

theorem no_factor : ¬ ∃ f : View _ ValueDetail → String, ∀ r, valueText [] r = f (core r) := fun ⟨f, h⟩ =>
  two_messages.2 ((h named).trans ((congrArg f two_messages.1).trans (h hidden).symm))

/-- The number of the round isn't shown. So equal records are more than is needed. -/
theorem round_unseen : SameShown valueText named { named with round := 1 } ∧ named ≠ { named with round := 1 } := ⟨⟨fun _ => rfl, rfl⟩, by decide⟩

/-- Two reasons that can both be true give two messages, though the claims about the request are the same. -/
theorem two_reasons : valueText [] { hidden with detail := .unread .value } ≠ valueText [] { hidden with detail := .unread .result } := by decide +kernel

/-- Other cuts give another message. -/
theorem other_cuts : valueText [] { hidden with cuts := [⟨.fuel, 0, none⟩] } ≠ valueText [] hidden := by decide +kernel

/-- info: 'Cleap.Bridge.M81Shown.value_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms value_exact
/-- info: 'Cleap.Bridge.M81Shown.any_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms any_exact

end Cleap.Tests.M81Tests
