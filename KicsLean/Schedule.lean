import KicsLean.LocalDiscovery
theorem CleapLibraryModule.KicsLean.Schedule.runtime : True := trivial

/-!
# KicsLean.Schedule: a stage schedule that eventually witnesses (after K2, W1)

doc/REVIEW-K2-DESIGN.md W1 (Astra's review of step K2, accepted 17 December).

The scheduler chooses the solver's stage; the driver spends fuel. For the reference solver, the
candidate schedule gives stage `j` radius `j`, root credit `2 ^ j` and node budget `2 ^ j`. H5
(`witnessed_of_derivation`) asks, for a fixed derivation of depth `d` under branching bound `A`,
slice `c` and exact leaf store `Γ` of width `w`, for a radius covering a model, nodes
`width A d` and credit `(2 (2 r + 3) ^ w + d c) A ^ d`. The credit bound is polynomial in the
radius and the schedule's credit exponential, so the schedule meets all three obligations from
some stage on:

* `pow_dominates`: `K (2 j + 3) ^ w ≤ 2 ^ j` from some stage on, for all `K` and `w`, by induction
  on `w`, halving the stage;
* `schedule_threshold` (step U1, N2): the stage from which nodes, radius and credit suffice, with
  no term mentioned;
* `schedule_witnessed`: from some stage on, the round witnesses the derivation's leaf.

The stage is an existence: no client computes it yet (L24, L13). The exact store stays a
hypothesis: where it is not built, no credit gives a witness.
-/

namespace KicsLean

open Linear

/-! ## The exponential dominates -/

theorem lt_two_pow_self' : ∀ n : Nat, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
    have := lt_two_pow_self' n
    rw [Nat.pow_succ]; omega

theorem lin_le_two_pow : ∀ i, 4 ≤ i → 2 * i + 3 ≤ 2 ^ i
  | 4, _ => by decide
  | i + 5, _ => by
    have := lin_le_two_pow (i + 4) (by omega)
    rw [Nat.pow_succ]; omega

/-- **The exponential dominates the polynomial**: for every `K` and `w`, `K (2 j + 3) ^ w ≤ 2 ^ j`
from some stage on. -/
theorem pow_dominates : ∀ (w K : Nat), ∃ J, ∀ j, J ≤ j → K * (2 * j + 3) ^ w ≤ 2 ^ j
  | 0, K => ⟨K, fun j hj => by
      rw [Nat.pow_zero, Nat.mul_one]
      exact Nat.le_of_lt (Nat.lt_of_le_of_lt hj (lt_two_pow_self' j))⟩
  | w + 1, K => by
    obtain ⟨J', hJ'⟩ := pow_dominates w (K * 2 ^ (w + 1))
    refine ⟨2 * (J' + 4), fun j hj => ?_⟩
    have hi : J' ≤ j / 2 := by omega
    have hi4 : 4 ≤ j / 2 := by omega
    have h1 := hJ' (j / 2) hi
    have h2 := lin_le_two_pow (j / 2) hi4
    have h3 : 2 * j + 3 ≤ 2 * (2 * (j / 2) + 3) := by omega
    have h4 : (2 * j + 3) ^ (w + 1) ≤ 2 ^ (w + 1) * (2 * (j / 2) + 3) ^ (w + 1) := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left h3 _
    have h5 : 2 ^ (j / 2) * 2 ^ (j / 2) ≤ 2 ^ j := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    calc K * (2 * j + 3) ^ (w + 1)
        ≤ K * (2 ^ (w + 1) * (2 * (j / 2) + 3) ^ (w + 1)) := Nat.mul_le_mul_left _ h4
      _ = (K * 2 ^ (w + 1) * (2 * (j / 2) + 3) ^ w) * (2 * (j / 2) + 3) := by
          rw [Nat.pow_succ (2 * (j / 2) + 3) w, Nat.mul_assoc, Nat.mul_assoc]
      _ ≤ 2 ^ (j / 2) * 2 ^ (j / 2) := Nat.mul_le_mul h1 h2
      _ ≤ 2 ^ j := h5

/-! ## A radius that covers a model -/

/-- The largest `|ρ i|` below `w`. -/
def radiusOf (ρ : Nat → Int) : Nat → Nat
  | 0 => 0
  | w + 1 => max (ρ w).natAbs (radiusOf ρ w)

theorem le_radiusOf (ρ : Nat → Int) : ∀ (w i : Nat), i < w → (ρ i).natAbs ≤ radiusOf ρ w
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | w + 1, i, h => by
    show (ρ i).natAbs ≤ max (ρ w).natAbs (radiusOf ρ w)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h | rfl
    · exact Nat.le_trans (le_radiusOf ρ w i h) (Nat.le_max_right _ _)
    · exact Nat.le_max_left _ _

/-! ## The threshold, independent of the term (step U1, N2) -/

/-- **N2, the threshold.** For a branching bound `A`, a depth `d`, a slice, a store `Γ` with a model
`ρ`, and a least stage `n₀`, there is a stage from which the nodes `width A d`, a radius reaching
`ρ`, and the credit of `witnessed_of_derivation` are all within `2 ^ j`. No term is mentioned. -/
theorem schedule_threshold (A d slice n₀ : Nat) (Γ : List Atom) (ρ : Nat → Int) :
    ∃ J, ∀ j, J ≤ j → n₀ ≤ j ∧ width A d ≤ 2 ^ j ∧
      (∀ i < storeWidth Γ, (ρ i).natAbs ≤ j) ∧ (refFuel j Γ + d * slice) * A ^ d ≤ 2 ^ j := by
  let K := A ^ d * (2 + d * slice)
  obtain ⟨Jc, hJc⟩ := pow_dominates (storeWidth Γ) K
  refine ⟨Jc + radiusOf ρ (storeWidth Γ) + width A d + n₀, fun j hj => ⟨by omega, ?_, ?_, ?_⟩⟩
  · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (by omega) (lt_two_pow_self' j))
  · exact fun i hi => Nat.le_trans (le_radiusOf ρ _ i hi) (by omega)
  · have hk := hJc j (by omega)
    have h1 : 1 ≤ (2 * j + 3) ^ storeWidth Γ := Nat.pow_pos (by omega)
    have h2 : d * slice ≤ d * slice * (2 * j + 3) ^ storeWidth Γ := by
      have := Nat.mul_le_mul_left (d * slice) h1
      rwa [Nat.mul_one] at this
    calc (refFuel j Γ + d * slice) * A ^ d
        = (2 * (2 * j + 3) ^ storeWidth Γ + d * slice) * A ^ d := rfl
      _ ≤ (2 * (2 * j + 3) ^ storeWidth Γ + d * slice * (2 * j + 3) ^ storeWidth Γ) * A ^ d :=
          Nat.mul_le_mul_right _ (Nat.add_le_add_left h2 _)
      _ = K * (2 * j + 3) ^ storeWidth Γ := by
          show _ = A ^ d * (2 + d * slice) * _
          rw [← Nat.add_mul, Nat.mul_comm ((2 + d * slice) * _) (A ^ d), ← Nat.mul_assoc]
      _ ≤ 2 ^ j := hk

/-! ## The schedule -/

section Schedule

variable {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [Simulates α β]
  [TermTyping α β] [BranchTerm α β] (S : TypingCtx)

/-- **W1, the schedule eventually witnesses.** For a joint derivation of depth `d` under
branching bound `A`, whose leaf has the exact store `E`, a non-empty log and a model `ρ`, the
round of stage `j` (reference solver of radius `j`, with any closer; credit and nodes `2 ^ j`;
any slice) witnesses the leaf, which holds under the derivation's valuation, from some stage on. -/
theorem schedule_witnessed (closer : List Atom → Option Comb) (slice : Nat) {t : α}
    {σ : Valuation} {A d : Nat} (hA : BBranching S t A) {b : Branch} {v : α}
    (hD : JDerivation S t σ d b v) (hne : b.log.isEmpty = false) {E : ExactStore}
    (hE : exactStore S b.map b.clog.cols = some E) {ρ : Nat → Int}
    (hρ : Linear.Models ρ (E.atoms ++ b.clog.toAtoms)) :
    ∃ J, ∀ j, J ≤ j → ∃ m, ⟨⟨v, b⟩, .witnessed m⟩ ∈
      (searchP S (refSolverC closer j) (2 ^ j) slice t (2 ^ j)).candidates ∧ b.Holds S σ := by
  obtain ⟨J, hJ⟩ := schedule_threshold A d slice 0 (E.atoms ++ b.clog.toAtoms) ρ
  refine ⟨J, fun j hj => ?_⟩
  obtain ⟨-, hb, hr, hc⟩ := hJ j hj
  exact witnessed_of_derivation S closer slice hA hD hne hE hρ hr hb hc

end Schedule

/-! ## Pins -/

/-- info: 'KicsLean.pow_dominates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pow_dominates
/-- info: 'KicsLean.schedule_threshold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms schedule_threshold
/-- info: 'KicsLean.schedule_witnessed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms schedule_witnessed

end KicsLean
