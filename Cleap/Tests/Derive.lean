import KicsLean.Derive
import Cleap.Tests.RunTheorem
open Cleap.Std (N)

/-!
# Tests of the derivation from success (step S4, Q1: K8, K9)

* **K8** (`k8`): a guard that reuses its key with the same payload, an atom on the number root `x`.
  The term is key-consistent and its atoms refer only to number roots (`k8_keyCons`,
  `k8_rootRefs`), so E9 (`derivation_of_semA`) gives a derivation under every coherent, well-typed
  valuation at which it succeeds (`k8_derivation`). The search returns one candidate and no
  refusal (`k8_search`).
* **K9** (`k9`): the brief's clash example. It is good and typed (`k9_good`, `k9_typed`), its atoms
  refer to no ID (`k9_rootRefs`), and `semA` gives `value 0` at every valuation (`k9_semA`). The
  search returns no candidate and one `clash` refusal at the key (`k9_search`). It is not
  key-consistent (`k9_not_keyCons`): of E9's premises, key consistency alone fails.
-/

namespace Cleap.Tests.Derive

open KicsLean
open KicsLean.Linear
open Cleap.Tests.Branch (g1 eqC ctx6)
open Cleap.Tests.Constrained (xId)

/-! ## K8 -/

def k8 : KicsLean.N.L := .guard g1 (.atom (eqC xId 0)) (.guard g1 (.atom (eqC xId 0)) .zero)

theorem k8_good : Completes.Good (β := Nat) k8 :=
  .guard ⟨trivial, fun _ h => nomatch h⟩ (.guard ⟨trivial, fun _ h => nomatch h⟩ .zero)

theorem k8_typed : TermTyping.Typed (β := Nat) ctx6 k8 := .guard trivial (.guard trivial .zero)

theorem k8_keyCons (σ : Valuation) : KeyCons (β := Nat) σ k8 := by
  intro g a a' h h'
  have e : ∀ {g' b}, (g', b) ∈ DemandBound.posts (β := Nat) σ k8 → b = eqC xId 0 := by
    intro g' b hm
    simp only [DemandBound.posts, k8, N.L.posts] at hm
    split at hm <;> simp_all
  rw [e h, e h']

theorem k8_rootRefs (σ : Valuation) : RootRefs (β := Nat) ctx6 σ k8 := by
  intro e he
  simp only [DemandBound.posts, k8, N.L.posts] at he
  split at he <;> simp at he <;> rcases he with rfl | rfl <;> decide

/-- **K8, E9 applies.** -/
theorem k8_derivation {σ : Valuation} (hc : Coherent σ) (hw : WellTypedValuation ctx6 σ) {v : Nat}
    (hv : BranchTerm.semA σ k8 = .value v) :
    ∃ d b a, JDerivation ctx6 k8 σ d b a ∧ Instance σ a v :=
  derivation_of_semA k8_good k8_typed (k8_keyCons σ) (k8_rootRefs σ) hc hw hv

/-- **K8, the search.** One candidate, no refusal. -/
theorem k8_search :
    let r := searchP ctx6 (refSolver 4) 100 5 k8 10
    (r.candidates.length, r.refused) = (1, []) := by
  decide +kernel

/-! ## K9 -/

def k9 : KicsLean.N.L := .guard g1 (.atom ⟨[], 0, .le⟩) (.guard g1 (.atom ⟨[], -1, .le⟩) .zero)

theorem k9_good : Completes.Good (β := Nat) k9 :=
  .guard ⟨trivial, fun _ h => nomatch h⟩ (.guard ⟨trivial, fun _ h => nomatch h⟩ .zero)

theorem k9_typed : TermTyping.Typed (β := Nat) ctx6 k9 := .guard trivial (.guard trivial .zero)

theorem k9_rootRefs (σ : Valuation) : RootRefs (β := Nat) ctx6 σ k9 := by
  intro e he
  simp only [DemandBound.posts, k9, N.L.posts] at he
  split at he <;> simp at he <;> rcases he with rfl | rfl <;> decide

theorem k9_semA (σ : Valuation) : BranchTerm.semA σ k9 = .value 0 := rfl

theorem k9_search :
    let r := searchP ctx6 (refSolver 4) 100 5 k9 10
    (r.candidates.length, r.refused) = (0, [⟨g1, .clash⟩]) := by
  decide +kernel

theorem k9_not_keyCons (σ : Valuation) : ¬ KeyCons (β := Nat) σ k9 := by
  intro h
  have := h g1 ⟨[], 0, .le⟩ ⟨[], -1, .le⟩ (by simp [DemandBound.posts, k9, N.L.posts])
    (by
      have h0 : LinAtom.truth σ ⟨[], 0, .le⟩ = true := rfl
      simp only [DemandBound.posts, k9, N.L.posts, h0, ite_true]
      exact List.mem_cons_of_mem _ List.mem_cons_self)
  exact absurd this (by decide)

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.Derive.k8_derivation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms k8_derivation

/-- info: 'Cleap.Tests.Derive.k9_not_keyCons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms k9_not_keyCons

end Cleap.Tests.Derive
