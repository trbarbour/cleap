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

/-- **One core, two claims**: so what is claimed can't be made from the core. -/
theorem no_factor : ¬ ∃ f : View (Status libXV.Cert libXV.Root) ValueDetail → Claims _, ∀ r, claims r = f (core r) := fun ⟨f, h⟩ => by
  have h2 : f (core named) = f (core hidden) := rfl
  have := congrArg (·.2.2) ((h named).trans (h2.trans (h hidden).symm))
  cases this

/-- The number of the round isn't part of the view. So equal records are more than is needed. -/
theorem round_unseen : view named = view { named with round := 1 } ∧ named ≠ { named with round := 1 } := ⟨rfl, by decide⟩

/-- info: 'Cleap.Bridge.M81Shown.value_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms value_exact
/-- info: 'Cleap.Bridge.M81Shown.any_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms any_exact

end Cleap.Tests.M81Tests
