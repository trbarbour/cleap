import Cleap.Tests.Exhibits
import Cleap.Tests.Constrained
import KicsLean.Capsule

/-!
# Cleap.Tests.Capsule: capsules, first slice (step C2a)

doc/TASK-C2.md; `KicsLean/Capsule.lean`; doc/REVIEW-D23-25.md (accepted). The tests of
doc/ADOPTION.md C1 that concern capsules, at the level of sets:

* `zero` against `zero <|> zero`: both decided, with the same members. (Their raw answer lists
  have lengths 1 and 2: `Cleap.Tests.Exhibits.multiplicity`, not promised.)
* swapped branches: the same capsule, by `Quotient.sound`;
* a repeated fuel round: the same capsule;
* an unfinished inner search: undecided at every fuel;
* a budget cut: undecided;
* a residual answer (`positive`): undecided, although the search is exhaustive;
* an outer choice at the query level: one capsule per arm, not multiplied.
-/

namespace Cleap.Tests.Capsule

open Cleap.Tests
open Cleap.Tests.Exhibits
open KicsLean (capsule Capsule Bag readAll)

/-- Reading ground answers of the generated Peano type. -/
instance : KicsLean.GroundRead N.L N where
  read t := (KicsLean.N.L.toNat? t.toRef).map n
  sound {t v} h σ := by
    cases hk : KicsLean.N.L.toNat? t.toRef with
    | none => simp only [hk] at h; cases h
    | some k =>
      simp only [hk, Option.map_some, Option.some.injEq] at h
      subst h
      exact Constrained.instance_of_toNat' σ hk

/-- Does a capsule decide `v` a member? (`none` when undecided.) -/
def memberOf (c : Capsule N) (v : N) : Option Bool :=
  match c with
  | .decided B => some (B.member v)
  | .undecided => none

/-! ## `zero` against `zero <|> zero` -/

theorem zero_capsules :
    memberOf (capsule zero1.R 4) (n 0) = some true ∧ memberOf (capsule zero1.R 4) (n 1) = some false ∧
    memberOf (capsule zero2.R 4) (n 0) = some true ∧ memberOf (capsule zero2.R 4) (n 1) = some false := by
  decide +kernel

/-- Membership in either capsule is the denotation, by `capsule_mem_iff`. -/
theorem zero2_mem_iff {B : Bag N} (h : capsule zero2.R 4 = .decided B) (v : N) :
    B.Mem v ↔ KicsLean.answers zero2.R.run v :=
  KicsLean.capsule_mem_iff zero2.R (fun n => zero2.good n) h v

/-! ## Swapped branches -/

theorem swapped : capsule (β := N) zeroOne.R 4 = capsule oneZero.R 4 := by
  rw [KicsLean.capsule_of (vs := [n 0, n 1]) (by decide +kernel) (by decide +kernel),
    KicsLean.capsule_of (vs := [n 1, n 0]) (by decide +kernel) (by decide +kernel)]
  exact congrArg Capsule.decided (Bag.ofList_perm (List.Perm.swap _ _ []))

/-! ## A repeated fuel round -/

theorem repeated_round : capsule (β := N) zero2.R 1 = capsule zero2.R 8 := by
  rw [KicsLean.capsule_of (vs := [n 0, n 0]) (by decide +kernel) (by decide +kernel),
    KicsLean.capsule_of (vs := [n 0, n 0]) (by decide +kernel) (by decide +kernel)]

/-! ## An unfinished inner search -/

/-- A search that never finishes: `x` narrows forever. -/
@[logic] def endless : N := let x : N := free; Fairness.never x &> N.zero

/-- At 16 nodes, rounds up to fuel 8 are not exhaustive, and the round at fuel 8 has no
narrowing cut (the budget runs out first), so it repeats at every larger fuel. -/
theorem endless_rounds :
    (∀ f, f ≤ 8 → (KicsLean.searchAt endless.R.run f 16).flags.exhaustive = false) ∧
    (KicsLean.searchAt endless.R.run 8 16).flags.narrowingCut = false := by
  refine ⟨fun f hf => ?_, by decide +kernel⟩
  match f, hf with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => decide +kernel

/-- **Undecided at every fuel.** -/
theorem endless_undecided (k : Nat) : capsule (β := N) endless.R k 16 = .undecided := by
  apply KicsLean.capsule_undecided_of_rounds
  intro f
  rcases Nat.le_total f 8 with h | h
  · exact endless_rounds.1 f h
  · rw [KicsLean.Refining.searchAt_stable endless.R 16 h endless_rounds.2]
    exact endless_rounds.1 8 (Nat.le_refl _)

/-! ## A budget cut -/

theorem budget_cut : capsule (β := N) zero2.R 4 1 = .undecided :=
  KicsLean.capsule_undecided_of_not_exhaustive _ _ _ (by decide +kernel)

/-! ## A residual answer -/

/-- `positive`'s search is exhaustive with one open answer `S(_1)`: no ground reading, so the
capsule is undecided (D24: no certified projection here). -/
theorem positive_undecided : capsule (β := N) OpenAnswer.positive.R 4 = .undecided ∧
    (OpenAnswer.positive.R.search 4).flags.exhaustive = true :=
  ⟨KicsLean.capsule_of_none (by decide +kernel), by decide +kernel⟩

/-! ## An outer choice at the query level -/

/-- An inner query with a parameter. -/
@[logic] def inner (b : Bool) : N :=
  match b with
  | true => N.zero
  | false => (N.zero <|> N.succ N.zero)

/-- One capsule per value of the outer choice; neither is multiplied by the other. -/
theorem outer_choice :
    memberOf (capsule (inner.R true) 4) (n 0) = some true ∧
    memberOf (capsule (inner.R true) 4) (n 1) = some false ∧
    memberOf (capsule (inner.R false) 4) (n 0) = some true ∧
    memberOf (capsule (inner.R false) 4) (n 1) = some true := by
  decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.Capsule.swapped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms swapped
/-- info: 'Cleap.Tests.Capsule.endless_undecided' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms endless_undecided
/-- info: 'Cleap.Tests.Capsule.zero2_mem_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms zero2_mem_iff

end Cleap.Tests.Capsule
