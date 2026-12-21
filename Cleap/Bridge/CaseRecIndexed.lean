import Cleap.Bridge.CaseRec
library_module bridge

/-!
# Cleap.Bridge.CaseRecIndexed: the reordered proof, and support indexed by fuel (step V8.1, V8.2)

doc/TASK-V8.md. `CmpF.caseRec` (`Cleap/Bridge/CaseRec.lean`) raises the scrutinee to the common
fuel `K = max i j + 1` under the scrutinee's own assignment, then moves the selection at `K` to
the final assignment, which needs the scrutinee's support **at `K`**. `K` depends on the branch's
witness `j`, chosen after the branch is built, so the branch must protect a support that holds at
every fuel. This module reorders the argument (H1):

1. get the scrutinee's witness at fuel `i`; protect its support at `i` (and the inherited roots)
   while the selected branch's witness is built at `j`;
2. move the selection made at `i` to the final assignment by agreement **at `i`** (`csel_agree`);
3. at that fixed assignment, raise the scrutinee to `K` by approximation (`csel_approx_succ`, its
   zero form), and the branch with `BodyMono` while its predecessor refines.

H2's three facts are the lemmas `sel_move` (the selection at `i` moves along an agreement on the
support at `i`), `sel_pred_supp` (the selected predecessor is supported at `i`), and
`case_raise_zero`/`case_raise_succ` (refinement under the final assignment). The branch theorem
that takes the protected set as a parameter is the premise of L2, `hz i`/`hf i p`.

* **L1, `CmpF.caseRec_reordered`**: the statement of `CmpF.caseRec`, proved by H1. Its support
  premise is used at the scrutinee's own fuel only.
* **L2, `CmpF.caseRecX`**: the scrutinee's support is a family `X i`; the branches are complete
  for the protected set `X i ++ R` at every `i`. `CmpF.caseRec` is the constant case
  (`CmpF.caseRec_of_caseRecX`).

**Finding (REPORT-V8 F1).** After the reordering, L2 needs neither monotonicity of `X` nor a
region: nothing in the proof compares `X i` with `X K`. Those conditions belong to the producers
of the premises (the recursion that builds `TS`, and the branch rules that must hold for every
protected set `X i`), which `Cleap/Bridge/AllocRec.lean` meets for one allocating recursion.
-/

namespace Cleap.Bridge

namespace CaseRecIndexed

open Cleap.Source (Val Tm Derives Env Ctx Le)
open KicsLean (Valuation GTerm)
open KicsLean.N.L (Approx)
open Cleap.Std (val)
open PVal PairComplete PairCompleteF PairLetF CaseRec

variable {Γ : Ctx} {S : KicsLean.TypingCtx} {R : List (List Nat)} {τ : TEnv Γ}

/-! ## H2: the three facts -/

/-- **H2 (2), the selection moves at `i`.** A selection made under `r₁` on a term supported by
`P` holds under every `r₂` that agrees with `r₁` on `P`; no support at another fuel is read. -/
theorem sel_move {P : List (List Nat)} {r₁ r₂ : List Nat → GTerm} (ha : AgreeOn P r₁ r₂)
    {t : KicsLean.N.L} (ht : Supp P t) {o : Option KicsLean.N.L} (h : csel (val r₁) t = some o) :
    csel (val r₂) t = some o := by
  rw [← csel_agree ha ht]; exact h

/-- **H2 (1), support of the selected predecessor**: at the scrutinee's own fuel. -/
theorem sel_pred_supp {P : List (List Nat)} {σ : Valuation} {t p : KicsLean.N.L} (ht : Supp P t)
    (h : csel σ t = some (some p)) : Supp P p :=
  ht.csel h

/-- **H2 (3), refinement under the final assignment, zero branch.** At a fixed valuation, a zero
selected on `TS i` is selected on `TS K`, and the zero branch at `j` is below the case at `K`. -/
theorem case_raise_zero (σ : Valuation) {TS TZ : Nat → KicsLean.N.L}
    {TF : Nat → KicsLean.N.L → KicsLean.N.L} (hsm : Refines TS) (hzm : Refines TZ) {i j : Nat}
    (hsel : csel σ (TS i) = some none) :
    pval σ (TZ j) ⊑ pval σ (caseL (max i j + 1) (TZ (max i j + 1)) (TF (max i j + 1))
      (TS (max i j + 1))) := by
  have hselK := csel_approx_zero σ (hsm (Nat.le_succ_of_le (Nat.le_max_left i j))) hsel
  rw [caseL_sel_zero _ _ _ _ hselK]
  exact pval_mono _ (hzm (Nat.le_succ_of_le (Nat.le_max_right i j)))

/-- **H2 (3), refinement under the final assignment, successor branch.** At a fixed valuation,
the predecessor `p` selected on `TS i` refines to the one selected on `TS K`, and `BodyMono`
raises the branch at `j` over `p` to the branch at `K` over the refined predecessor. -/
theorem case_raise_succ (σ : Valuation) {TS TZ : Nat → KicsLean.N.L}
    {TF : Nat → KicsLean.N.L → KicsLean.N.L} (hsm : Refines TS) (hfm : BodyMono TF) {i j : Nat}
    {p : KicsLean.N.L} (hsel : csel σ (TS i) = some (some p)) :
    pval σ (TF j p) ⊑ pval σ (caseL (max i j + 1) (TZ (max i j + 1)) (TF (max i j + 1))
      (TS (max i j + 1))) := by
  obtain ⟨p', hselK, hpp⟩ :=
    csel_approx_succ σ (hsm (Nat.le_succ_of_le (Nat.le_max_left i j))) hsel
  rw [caseL_sel_succ _ _ _ _ hselK]
  exact pval_mono _ (hfm (Nat.le_succ_of_le (Nat.le_max_right i j)) hpp)

/-! ## L2: support indexed by fuel -/

/-- **L2, `CmpF.caseRecX`.** The scrutinee is complete over a refining family `TS` whose member
at fuel `i` reads only `X i ++ R`; the zero branch, and the successor branch for every
predecessor `p`, are complete **for every protected set `X i ++ R`** (H2's branch theorem with the
protected set as a parameter). Then the case is complete at `k ↦ caseL k (TZ k) (TF k) (TS k)`.

`X` need not be monotone or bounded: the support at `i` is protected while the branch is built,
and the selection is moved at `i`, before the fuel rises (H1). -/
theorem CmpF.caseRecX (X : Nat → List (List Nat)) {s z : Tm Γ .nat} {f : Tm (.nat :: Γ) .nat}
    {TS TZ : Nat → KicsLean.N.L} {TF : Nat → KicsLean.N.L → KicsLean.N.L}
    (hs : CmpF S R τ s TS) (hsm : Refines TS) (hts : SuppEnv R τ → ∀ i, Supp (X i ++ R) (TS i))
    (hz : ∀ i, CmpF S (X i ++ R) τ z TZ) (hzm : Refines TZ)
    (hf : ∀ i p, CmpF S (X i ++ R) (.cons p τ) f fun j => TF j p) (hfm : BodyMono TF) :
    CmpF S R τ (.caseNat s z f) fun k => caseL k (TZ k) (TF k) (TS k) := by
  intro hτ r ρ v hr hρ h
  rcases Derives.caseNat_iff.mp h with rfl | ⟨h₀, hv⟩ | ⟨u, h₀, hv⟩
  · exact ⟨0, r, hr, AgreeOn.refl R r, .bot⟩
  · -- (1) the scrutinee at `i`; the branch at `j`, protecting `X i ++ R`
    obtain ⟨i, r₁, hr₁, ha₁, hle₁⟩ := hs hτ r ρ _ hr hρ h₀
    have hsel : csel (val r₁) (TS i) = some none := csel_of_pval_zero _ (le_nzero_eq hle₁)
    have hρ₁ : Env.Le ρ (envOf (val r₁) τ) := by rw [← envOf_agree ha₁ hτ]; exact hρ
    obtain ⟨j, r₂, hr₂, ha₂, hle₂⟩ := hz i (hτ.mono_append (X i)) r₁ ρ v hr₁ hρ₁ hv
    -- (2) the selection moves at `i`; (3) the fuel rises under `r₂`
    refine ⟨max i j + 1, r₂, hr₂, ha₁.trans ha₂.append_right, ?_⟩
    exact Le.trans hle₂ (case_raise_zero _ hsm hzm (sel_move ha₂ (hts hτ i) hsel))
  · obtain ⟨i, r₁, hr₁, ha₁, hle₁⟩ := hs hτ r ρ _ hr hρ h₀
    obtain ⟨w, hw, hu⟩ := le_succ_eq hle₁
    obtain ⟨p, hsel, hp⟩ := csel_of_pval_succ (AtomPaired.coherent_val r₁) hw
    have hsp : Supp (X i ++ R) p := sel_pred_supp (hts hτ i) hsel
    have hρ₁ : Env.Le (.cons u ρ) (envOf (val r₁) (.cons p τ)) :=
      Env.Le.cons (by rw [hp]; exact hu) (by rw [← envOf_agree ha₁ hτ]; exact hρ)
    obtain ⟨j, r₂, hr₂, ha₂, hle₂⟩ := hf i p ⟨hsp, hτ.mono_append (X i)⟩ r₁ _ v hr₁ hρ₁ hv
    refine ⟨max i j + 1, r₂, hr₂, ha₁.trans ha₂.append_right, ?_⟩
    exact Le.trans hle₂ (case_raise_succ _ hsm hfm (sel_move ha₂ (hts hτ i) hsel))

/-- **`CmpF.caseRec` is L2's constant case.** -/
theorem CmpF.caseRec_of_caseRecX (X : List (List Nat)) {s z : Tm Γ .nat} {f : Tm (.nat :: Γ) .nat}
    {TS TZ : Nat → KicsLean.N.L} {TF : Nat → KicsLean.N.L → KicsLean.N.L}
    (hs : CmpF S R τ s TS) (hsm : Refines TS) (hts : SuppEnv R τ → ∀ i, Supp (X ++ R) (TS i))
    (hz : CmpF S (X ++ R) τ z TZ) (hzm : Refines TZ)
    (hf : ∀ p, CmpF S (X ++ R) (.cons p τ) f fun j => TF j p) (hfm : BodyMono TF) :
    CmpF S R τ (.caseNat s z f) fun k => caseL k (TZ k) (TF k) (TS k) :=
  CmpF.caseRecX (fun _ => X) hs hsm hts (fun _ => hz) hzm (fun _ => hf) hfm

/-! ## L1: the statement of `CmpF.caseRec`, by H1 -/

/-- **L1, `CmpF.caseRec_reordered`.** The statement of `CmpF.caseRec`, word for word, proved by
the reordering H1 rather than by raising the scrutinee first. The support premise `hts` is read
at the scrutinee's witness `i` only (`sel_move`, `sel_pred_supp`), never at the common fuel. -/
theorem CmpF.caseRec_reordered (X : List (List Nat)) {s z : Tm Γ .nat} {f : Tm (.nat :: Γ) .nat}
    {TS TZ : Nat → KicsLean.N.L} {TF : Nat → KicsLean.N.L → KicsLean.N.L}
    (hs : CmpF S R τ s TS) (hsm : Refines TS) (hts : SuppEnv R τ → ∀ i, Supp (X ++ R) (TS i))
    (hz : CmpF S (X ++ R) τ z TZ) (hzm : Refines TZ)
    (hf : ∀ p, CmpF S (X ++ R) (.cons p τ) f fun j => TF j p) (hfm : BodyMono TF) :
    CmpF S R τ (.caseNat s z f) fun k => caseL k (TZ k) (TF k) (TS k) := by
  intro hτ r ρ v hr hρ h
  rcases Derives.caseNat_iff.mp h with rfl | ⟨h₀, hv⟩ | ⟨u, h₀, hv⟩
  · exact ⟨0, r, hr, AgreeOn.refl R r, .bot⟩
  · obtain ⟨i, r₁, hr₁, ha₁, hle₁⟩ := hs hτ r ρ _ hr hρ h₀
    have hsel : csel (val r₁) (TS i) = some none := csel_of_pval_zero _ (le_nzero_eq hle₁)
    have hρ₁ : Env.Le ρ (envOf (val r₁) τ) := by rw [← envOf_agree ha₁ hτ]; exact hρ
    obtain ⟨j, r₂, hr₂, ha₂, hle₂⟩ := hz (hτ.mono_append X) r₁ ρ v hr₁ hρ₁ hv
    refine ⟨max i j + 1, r₂, hr₂, ha₁.trans ha₂.append_right, ?_⟩
    exact Le.trans hle₂ (case_raise_zero _ hsm hzm (sel_move ha₂ (hts hτ i) hsel))
  · obtain ⟨i, r₁, hr₁, ha₁, hle₁⟩ := hs hτ r ρ _ hr hρ h₀
    obtain ⟨w, hw, hu⟩ := le_succ_eq hle₁
    obtain ⟨p, hsel, hp⟩ := csel_of_pval_succ (AtomPaired.coherent_val r₁) hw
    have hsp : Supp (X ++ R) p := sel_pred_supp (hts hτ i) hsel
    have hρ₁ : Env.Le (.cons u ρ) (envOf (val r₁) (.cons p τ)) :=
      Env.Le.cons (by rw [hp]; exact hu) (by rw [← envOf_agree ha₁ hτ]; exact hρ)
    obtain ⟨j, r₂, hr₂, ha₂, hle₂⟩ := hf p ⟨hsp, hτ.mono_append X⟩ r₁ _ v hr₁ hρ₁ hv
    refine ⟨max i j + 1, r₂, hr₂, ha₁.trans ha₂.append_right, ?_⟩
    exact Le.trans hle₂ (case_raise_succ _ hsm hfm (sel_move ha₂ (hts hτ i) hsel))

/-- L1 has exactly `CmpF.caseRec`'s type: either proves the other's statement. -/
example : @CmpF.caseRec_reordered = @CaseRec.CmpF.caseRec := rfl

/-! ## Pins -/

/-- info: 'Cleap.Bridge.CaseRecIndexed.CmpF.caseRec_reordered' depends on axioms: [propext] -/
#guard_msgs in #print axioms CmpF.caseRec_reordered

/-- info: 'Cleap.Bridge.CaseRecIndexed.CmpF.caseRecX' depends on axioms: [propext] -/
#guard_msgs in #print axioms CmpF.caseRecX

end CaseRecIndexed

end Cleap.Bridge
