import Text
import Cleap.Bridge.M81Shown

/-!
# The texts of `#logic_neg_show` are made from the view, and not from the core (step M81)

`valueText` and `anyText` are step M65's texts, which the arms display. The theorems are outside the library, because their statements name Lean's functions on strings, whose
own proofs use the axiom of choice.
-/

open Cleap.Bridge.NegTable
open Cleap.Bridge.M65Reply
open Cleap.Bridge.M81Shown
open Cleap.Bridge.ValRule (libXV)

theorem value_factors : Factors (S := Status libXV.Cert libXV.Root) (D := ValueDetail) valueText := fun _ _ => rfl
theorem any_factors {a : Cleap.Source.Ty} : Factors (S := AnyStatus libXV.Cert libXV.Root (Cleap.Source.Val a)) (D := AnyDetail) anyText := fun _ _ => rfl

/-- A reply that names a rule left out, and the same without it. -/
def named : ValueReply := ⟨0, [], [], .noRule, .nothing, some .parity⟩
def hidden : ValueReply := { named with leftOut := none }

/-- **One core, two messages.** -/
theorem two_messages : core named = core hidden ∧ valueText [] named ≠ valueText [] hidden := ⟨rfl, by decide +kernel⟩

theorem no_factor : ¬ ∃ f : View _ ValueDetail → String, ∀ r, valueText [] r = f (core r) := fun ⟨f, h⟩ =>
  two_messages.2 ((h named).trans ((congrArg f two_messages.1).trans (h hidden).symm))

/-- Two reasons that can both be true give two messages, though the claims about the request are the same. -/
theorem two_reasons : valueText [] { hidden with detail := .unread .value } ≠ valueText [] { hidden with detail := .unread .result } := by decide +kernel

/-- Other cuts give another message. -/
theorem other_cuts : valueText [] { hidden with cuts := [⟨.fuel, 0, none⟩] } ≠ valueText [] hidden := by decide +kernel

/-- info: 'value_factors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms value_factors
/-- info: 'no_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_factor
