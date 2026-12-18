import Cleap.Tests.LocalDiscovery
import KicsLean.Prediction

/-!
# Tests of predicted delivery (after K2, W8)

doc/REVIEW-K2-DESIGN.md W8. The prediction starts from `sib`'s joint derivation
(`Cleap.Tests.LocalDiscovery`), not from a path of the pruned tree. Its edges are `(2, 0)`: the
root has two children and the middle branch, with an empty log, pays nothing; then `(1, 5)`: one
child, whose check takes at most the slice 5. The backward requirement for leaf credit 1 is
`2 · (1 · (1 + 5) + 0) = 12`; the forward bound of `delivery_stage` for the same derivation is
`(1 + 2 · 5) · 2 ^ 2 = 44`.

* `sib_predicted`: for every solver, the round with credit 12 and 7 nodes answers the leaf with
  credit at least 1 (`predicted_delivery`);
* `sib_predicted_forward`: the uniform bound, credit 44 (`predicted_delivery_capped`);
* `sib_credit_rows`: 12 is the least such credit for the comb solver: at 11 the leaf is answered
  with credit 0.
-/

namespace Cleap.Tests.Prediction

set_option synthInstance.maxSize 1024

open KicsLean
open Cleap.Tests.Branch
open Cleap.Tests.LocalDiscovery
open KicsLean.Linear
open Cleap.Tests.ExactStore (combSolver)

/-- `sib`'s derivation with its edges. -/
theorem sib_edges {σ : Valuation} (hH : leafB.Holds ctx6 σ) :
    JEdges ctx6 sib σ (5 : FeePolicy) Branch.root [(2, 0), (1, 5)] leafB := by
  have hv0 := Branch.valid_root ctx6
  have hm₁ : midB ∈ bchildren ctx6 Branch.root (BranchProbe.bprobe Branch.root sib) := by
    show midB ∈ bchildren ctx6 Branch.root (KicsLean.N.L.bprobe Branch.root sib)
    rw [root_kids]; simp
  have hv₁ := bchildren_valid (β := Nat) sib_good sib_typed hv0 midB hm₁
  have hm₂ : leafB ∈ bchildren ctx6 midB (BranchProbe.bprobe midB sib) := mem_of_view mid_kids
  have hv₂ := bchildren_valid (β := Nat) sib_good sib_typed hv₁ leafB hm₂
  have h₀ : Branch.root.Holds ctx6 σ :=
    { coherent := hH.coherent, wellTyped := hH.wellTyped, sat := (fun _ h => nomatch h),
      atoms := AtomLog.true_nil σ }
  have h₁ : midB.Holds ctx6 σ :=
    { coherent := hH.coherent, wellTyped := hH.wellTyped, sat := hH.sat, atoms := AtomLog.true_nil σ }
  have hk₀ : (bchildren ctx6 Branch.root (BranchProbe.bprobe Branch.root sib)).length ≤ 2 := by
    show (bchildren ctx6 Branch.root (KicsLean.N.L.bprobe Branch.root sib)).length ≤ 2
    rw [root_kids]; decide
  have hk₁ : (bchildren ctx6 midB (BranchProbe.bprobe midB sib)).length ≤ 1 := by
    have := congrArg List.length mid_kids
    simp only [List.length_map, List.length_cons, List.length_nil] at this
    show (bchildren ctx6 midB (KicsLean.N.L.bprobe midB sib)).length ≤ 1
    omega
  refine .step hv0 h₀ hm₁ hk₀ (fun s => ?_) (.step hv₁ h₁ hm₂ hk₁ (fun s => ?_) (.nil hv₂ hH))
  · simp [fee, midB]
  · exact fee_le_of_capped (slice_capped 5) leafB s

/-- **W8 on `sib`**: credit 12, from the derivation's edges, delivers leaf credit 1, for every
solver. -/
theorem sib_predicted (solver : List Atom → Verdict) :
    ∃ k, (⟨.zero, leafB⟩, k) ∈ (pbfs ctx6 solver (5 : FeePolicy) sib 12 7).answers ∧ 1 ≤ k := by
  obtain ⟨σ, hH⟩ := exists_holding
  exact predicted_delivery ctx6 solver _ sib sib_branching (sib_edges hH) leaf_probe
    (by decide) (by decide)

/-- The uniform forward bound for the same derivation: credit 44. -/
theorem sib_predicted_forward (solver : List Atom → Verdict) :
    ∃ k, (⟨.zero, leafB⟩, k) ∈ (pbfs ctx6 solver (5 : FeePolicy) sib 44 7).answers ∧ 1 ≤ k := by
  obtain ⟨σ, hH⟩ := exists_holding
  exact predicted_delivery_capped ctx6 solver _ sib (by decide) sib_branching (slice_capped 5)
    (sib_derivation hH) (by decide) (by decide)

/-- Leaf credits of the comb solver's round at credits 11, 12 and 44: 12 is the least credit that
delivers 1. -/
theorem sib_credit_rows : [11, 12, 44].map (fun c =>
    (pbfs ctx6 combSolver (5 : FeePolicy) sib c 7).answers.map (·.2)) = [[0], [1], [17]] := by
  decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.Prediction.sib_predicted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sib_predicted

end Cleap.Tests.Prediction
