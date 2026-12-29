import Cleap.Tests.REP151BNone
import Cleap.Tests.REP158Short
import Cleap.Tests.REP159Long

/-!
# Cleap.Tests.REP162Join: 6,400 orders follow from two exclusions on six fields (step REP162)

doc/TASK-LEAN-AFTER-1379.md; doc/NOTE-LEAN-1379-FACES.md; results in doc/reports/REPORT-REP162.md. Step REP151B left two shapes for the
extra lists of a table for seven fields. Steps REP158 and REP159 bring each of them down to searches on six fields.

* **`none_left`**: with both exclusions no table has either shape. **`no_kind`**: so none has three extra lists of any kind of step REP140.
* **`next_bound`**: so any orders that decide equality for seven fields are 6,400 or more. The two exclusions are the only premises. Steps
  REP160 and REP161 have to prove them, and nothing here claims the bound without them.
* `one_middle`: in each of the twelve arrangements exactly one of three fields is in the middle, except for `0 1 2`.
* Controls. `shapes`: each premise is about a shape that the other one doesn't have. `real_kept`: an actual
  arrangement of six fields is not among the excluded ones.
-/

namespace Cleap.Tests.REP162

set_option maxRecDepth 100000

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest
open Cleap.Trace.Obs.Coins.Any.Chain (Order Decides)
open Cleap.Tests.REP151B (Left)

section
variable (short : REP158.Excluded) (long : REP159.Excluded) {α : Type} [DecidableEq α] {ws : List (List α)} {xs p q r : List α}

include short long

/-- **Neither shape of step REP151B is left.** -/
theorem none_left (h : With₀ ws xs p q) (hx : xs.Nodup) (h₇ : xs.length = 7) : ¬ Left p q := fun l =>
  l.elim (fun ⟨a, b, same⟩ => REP158.no_same short h hx h₇ a b same) fun ⟨a, b, c⟩ => REP159.no_five long h hx h₇ a b c

/-- **No table for seven fields has three extra lists of any kind** (step REP140). -/
theorem no_kind (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) : ¬ Kind ws xs p q r := fun k =>
  have ⟨_, w, l⟩ := REP151B.kinds k hx h₇ all
  none_left short long w hx h₇ l

omit α in
/-- **At least 6,400 orders for seven fields**, if steps REP160 and REP161 prove the two exclusions. -/
theorem next_bound {c : Ty} {F : List (Order c)} (h : (Leaf.all c).length = 7) (hd : Decides F) : 6400 ≤ F.length :=
  REP151B.next_bound h (fun _ _ _ w => none_left short long w (List.nodup_finRange 7) List.length_finRange) hd

end

/-! ## The twelve arrangements -/

/-- **Exactly one of three fields is in the middle**, for each three but `0 1 2`. -/
theorem one_middle : (REP158.joint.all fun J => (List.range 7).all fun a => (List.range 7).all fun b => (List.range 7).all fun c =>
    !(Nat.blt a b && Nat.blt b c) || Nat.beq c 2 || Nat.beq (([a, b, c].filter fun m => (REP158.middle m [a, b, c]).all fun w =>
      J.testBit (REP111Empty.code w)).length) 1) = true := by decide +kernel

/-! ## Controls -/

/-- **The two shapes are different**, so each premise is needed for its own one. -/
theorem shapes : Left [0, 1, 2] [2, 1, 0] ∧ Left [0, 1, 2, 3, 4] [0, 1, 2, 5, 6] ∧ ∀ {p : List Nat}, p.length = 3 → ¬ p.length = 5 :=
  ⟨.inl ⟨rfl, rfl, fun _ => (List.mem_reverse (as := [0, 1, 2])).symm⟩, .inr (by decide), fun h e =>
    absurd (h.symm.trans e) (by decide)⟩

/-- The arrangement of an ordinary table for six fields (step REP111), as twenty digits. -/
def ordinary : List Nat := [1, 1, 0, 0, 3, 4, 5, 4, 3, 0, 1, 2, 2, 3, 5, 5, 4, 3, 2, 5]

/-- **An actual arrangement isn't excluded.** -/
theorem real_kept : (REP111Six.real.all fun w => (REP158.words ordinary).contains w) = true ∧
    (REP158.short :: REP159.codes).contains ordinary = false := by decide +kernel

end Cleap.Tests.REP162

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP162.none_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP162.none_left
/-- info: 'Cleap.Tests.REP162.no_kind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP162.no_kind
/-- info: 'Cleap.Tests.REP162.next_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP162.next_bound
/-- info: 'Cleap.Tests.REP162.one_middle' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP162.one_middle
/-- info: 'Cleap.Tests.REP162.shapes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP162.shapes
/-- info: 'Cleap.Tests.REP162.real_kept' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP162.real_kept
