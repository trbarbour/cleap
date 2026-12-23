import Cleap.Bridge.PairGenRules
library_module bridge

/-!
# Cleap.Bridge.CaseRec: a case whose branches recur, and a recursive scrutinee (step V6)

doc/TASK-V6.md. The generated pairing refused a case whose branch recurs (`caseRec`): `Cmp.case`
relates each branch to one target term, and a recursion has a family of them (D38). This module
adds rules beside `Cmp.case` and `CmpF.letF`, changing none of `CmpF`, `Cmp`, `Snd`, `LetCmp`,
`Cmp.case` or `Cmp.caseC`:

* **L2, `caseL_mono_all`** (W3): the reference case function is jointly monotone in its fuel,
  zero branch, successor branch and scrutinee, in the term order; beside `recL_mono_all`.
* **L1, `CmpF.caseF`** (W1, stage one): the scrutinee is paired in `Cmp` at one target, the
  branches in `CmpF`. Fuel is taken for the branch the derivation uses and for no other (W2), and
  raised by one so that the case narrows a hole; the predecessor is selected under the final
  assignment, and the scrutinee's support (`X ++ R`) is protected across the branch, as in
  `Cmp.case`. Its soundness companion is `Snd.case` at each fuel (`Snd.caseF`): nothing is
  missing.
* **L6, `CmpF.caseRec`** (W5, stage two, the first route): the scrutinee is paired in `CmpF` over
  a refining family. The constructor selected at a smaller fuel is selected at every larger one,
  and the predecessor selected at the smaller fuel approximates the one at the larger, in the
  term order (`csel_approx`). With the branches monotone in fuel **and argument** (`BodyMono`),
  the case is complete at the one-fuel family `k ↦ caseL k (TZ k) (TF k) (TS k)`.
-/

namespace Cleap.Bridge

namespace CaseRec

open Cleap.Source (Val Tm Derives Env Ctx Le)
open KicsLean (Valuation Coherent GTerm ID)
open KicsLean.N.L (Approx)
open Cleap.Std (val)
open PVal PairSound PairComplete PairCompleteF PairRec PairLetF

variable {Γ : Ctx} {S : KicsLean.TypingCtx} {R : List (List Nat)} {τ : TEnv Γ}

/-! ## L2: monotonicity of the lifted case -/

/-- One level of the reference case, monotone in its continuation, branches and scrutinee. -/
theorem caseG_mono_all {k k' : KicsLean.N.L → KicsLean.N.L} {z z' : KicsLean.N.L}
    {f f' : KicsLean.N.L → KicsLean.N.L}
    (hk : ∀ {y y'}, Approx y y' → Approx (k y) (k' y')) (hz : Approx z z')
    (hf : ∀ {p p'}, Approx p p' → Approx (f p) (f' p')) :
    ∀ {x x' : KicsLean.N.L}, Approx x x' → Approx (caseG k z f x) (caseG k' z' f' x')
  | _, _, .cut _ => .cut _
  | _, _, .zero => hz
  | _, _, .succ h => hf h
  | _, _, .choice h => .choice fun j => caseG_mono_all hk hz hf (h j)
  | _, _, .fail => .fail
  | _, _, .hole _ => narrow_approx fun _ => hk (Approx.refl _)
  | _, _, .guard h => .guard (caseG_mono_all hk hz hf h)

/-- **L2. The reference case is jointly monotone** in its fuel, zero branch, successor branch and
scrutinee. One lemma for every case; no lemma per query (W3). -/
theorem caseL_mono_all {z z' : KicsLean.N.L} {f f' : KicsLean.N.L → KicsLean.N.L}
    (hz : Approx z z') (hf : ∀ {p p'}, Approx p p' → Approx (f p) (f' p')) :
    ∀ {n m : Nat}, n ≤ m → ∀ {x x' : KicsLean.N.L}, Approx x x' →
      Approx (caseL n z f x) (caseL m z' f' x')
  | 0, 0, _, _, _, hx => caseG_mono_all (fun _ => .cut _) hz hf hx
  | 0, _ + 1, _, _, _, hx => caseG_mono_all (fun _ => .cut _) hz hf hx
  | _ + 1, 0, h, _, _, _ => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, h, _, _, hx =>
    caseG_mono_all (fun hy => caseL_mono_all hz hf (Nat.le_of_succ_le_succ h) hy) hz hf hx

/-- The case family over refining branches and a fixed scrutinee refines. -/
theorem caseL_refines {TZ : Nat → KicsLean.N.L} {TF : Nat → KicsLean.N.L → KicsLean.N.L}
    (hzm : Refines TZ) (hfm : BodyMono TF) (ts : KicsLean.N.L) :
    Refines fun k => caseL k (TZ k) (TF k) ts :=
  fun h => caseL_mono_all (hzm h) (fun hp => hfm h hp) h (Approx.refl _)

/-! ## L1: stage one, a scrutinee that doesn't depend on fuel -/

/-- **L1, `CmpF.caseF`.** The scrutinee is complete at one target `ts`, which reads only `X ++ R`
(read under the environment's support, as `Cmp.caseC`); the zero branch is complete over a
refining family `TZ` and the successor branch, for every predecessor term `p`, over the refining
family `j ↦ TF j p`. Then the case is complete at `k ↦ caseL k (TZ k) (TF k) ts`.

The fuel is the one the branch the derivation takes needs, plus one so that a hole scrutinee is
narrowed (W1); the branch that isn't taken is never asked for fuel and may fail (W2). -/
theorem CmpF.caseF (X : List (List Nat)) {s z : Tm Γ .nat} {f : Tm (.nat :: Γ) .nat}
    {ts : KicsLean.N.L} {TZ : Nat → KicsLean.N.L} {TF : Nat → KicsLean.N.L → KicsLean.N.L}
    (hs : Cmp S R τ s ts) (hts : SuppEnv R τ → Supp (X ++ R) ts)
    (hz : CmpF S (X ++ R) τ z TZ) (hzm : Refines TZ)
    (hf : ∀ p, CmpF S (X ++ R) (.cons p τ) f fun j => TF j p)
    (hfm : ∀ p, Refines fun j => TF j p) :
    CmpF S R τ (.caseNat s z f) fun k => caseL k (TZ k) (TF k) ts := by
  intro hτ r ρ v hr hρ h
  rcases Derives.caseNat_iff.mp h with rfl | ⟨h₀, hv⟩ | ⟨u, h₀, hv⟩
  · exact ⟨0, r, hr, AgreeOn.refl R r, .bot⟩
  · obtain ⟨r₁, hr₁, ha₁, hle₁⟩ := hs hτ r ρ _ hr hρ h₀
    have hsel : csel (val r₁) ts = some none := csel_of_pval_zero _ (le_nzero_eq hle₁)
    have hρ₁ : Env.Le ρ (envOf (val r₁) τ) := by rw [← envOf_agree ha₁ hτ]; exact hρ
    obtain ⟨j, r₂, hr₂, ha₂, hle₂⟩ := hz (hτ.mono_append X) r₁ ρ v hr₁ hρ₁ hv
    refine ⟨j + 1, r₂, hr₂, ha₁.trans ha₂.append_right, ?_⟩
    rw [csel_agree ha₂ (hts hτ)] at hsel
    show v ⊑ pval (val r₂) (caseL (j + 1) (TZ (j + 1)) (TF (j + 1)) ts)
    rw [caseL_sel_zero _ j _ _ hsel]
    exact Le.trans hle₂ (pval_mono _ (hzm (Nat.le_succ j)))
  · obtain ⟨r₁, hr₁, ha₁, hle₁⟩ := hs hτ r ρ _ hr hρ h₀
    obtain ⟨w, hw, hu⟩ := le_succ_eq hle₁
    obtain ⟨p, hsel, hp⟩ := csel_of_pval_succ (AtomPaired.coherent_val r₁) hw
    have hsp : Supp (X ++ R) p := (hts hτ).csel hsel
    have hρ₁ : Env.Le (.cons u ρ) (envOf (val r₁) (.cons p τ)) :=
      Env.Le.cons (by rw [hp]; exact hu) (by rw [← envOf_agree ha₁ hτ]; exact hρ)
    obtain ⟨j, r₂, hr₂, ha₂, hle₂⟩ := hf p ⟨hsp, hτ.mono_append X⟩ r₁ _ v hr₁ hρ₁ hv
    refine ⟨j + 1, r₂, hr₂, ha₁.trans ha₂.append_right, ?_⟩
    rw [csel_agree ha₂ (hts hτ)] at hsel
    show v ⊑ pval (val r₂) (caseL (j + 1) (TZ (j + 1)) (TF (j + 1)) ts)
    rw [caseL_sel_succ _ j _ _ hsel]
    exact Le.trans hle₂ (pval_mono _ (hfm p (Nat.le_succ j)))

/-- **L1's soundness companion.** Soundness is stated per fuel, so `Snd.case` serves the family at
every fuel; no new rule is needed. -/
theorem Snd.caseF {σ : Valuation} (hσ : Coherent σ) {ρ : Env Γ} {s z : Tm Γ .nat}
    {f : Tm (.nat :: Γ) .nat} {ts : KicsLean.N.L} {TZ : Nat → KicsLean.N.L}
    {TF : Nat → KicsLean.N.L → KicsLean.N.L} (hs : Snd σ ρ s ts) (hz : ∀ k, Snd σ ρ z (TZ k))
    (hf : ∀ k p, Snd σ (.cons (pval σ p) ρ) f (TF k p)) :
    ∀ k, Snd σ ρ (.caseNat s z f) (caseL k (TZ k) (TF k) ts) :=
  fun k => Snd.case hσ hs (hz k) (hf k)

/-! ## Stage two: the branch selected by a refining scrutinee -/

/-- **The selected branch is stable along the term order.** If `t` approximates `t'`, the branch a
case on `t` takes under `σ` is taken on `t'`, and a selected predecessor approximates the one
selected on `t'`. -/
theorem csel_approx (σ : Valuation) {t t' : KicsLean.N.L} (h : Approx t t') :
    ∀ {o : Option KicsLean.N.L}, csel σ t = some o →
      ∃ o', csel σ t' = some o' ∧ Option.Rel Approx o o' := by
  induction h with
  | cut => intro _ h; exact nomatch h
  | zero => intro _ h; cases h; exact ⟨none, rfl, .none⟩
  | @succ a b hab _ => intro _ h; cases h; exact ⟨some b, rfl, .some hab⟩
  | @choice i ars alts alts' _ ih =>
    intro o h
    rw [csel.eq_3] at h ⊢
    cases hc : KicsLean.choose σ i ars with
    | none => rw [hc] at h; cases h
    | some k => rw [hc] at h; exact ih k h
  | fail => intro _ h; exact nomatch h
  | hole i => intro o h; exact ⟨o, h, by cases o <;> constructor; exact Approx.refl _⟩
  | @guard g c x x' _ ih =>
    intro o h
    cases c with
    | bind bs =>
      rw [csel.eq_6] at h ⊢
      by_cases hb : (KicsLean.Constraint.bind bs).holds σ
      · rw [ite_eq_left hb] at h ⊢; exact ih h
      · rw [ite_eq_right hb] at h; cases h
    | atom a =>
      rw [csel.eq_7] at h ⊢
      by_cases hb : a.truth σ
      · rw [ite_eq_left hb] at h ⊢; exact ih h
      · rw [ite_eq_right hb] at h; cases h

theorem csel_approx_zero (σ : Valuation) {t t' : KicsLean.N.L} (h : Approx t t')
    (hs : csel σ t = some none) : csel σ t' = some none := by
  obtain ⟨o', h', hr⟩ := csel_approx σ h hs
  cases hr; exact h'

theorem csel_approx_succ (σ : Valuation) {t t' p : KicsLean.N.L} (h : Approx t t')
    (hs : csel σ t = some (some p)) : ∃ p', csel σ t' = some (some p') ∧ Approx p p' := by
  obtain ⟨o', h', hr⟩ := csel_approx σ h hs
  cases hr with
  | some hp => exact ⟨_, h', hp⟩

/-! ## L6: stage two, a recursive scrutinee -/

/-- **L6, `CmpF.caseRec`.** The scrutinee is complete over a refining family `TS`, every member of
which reads only `X ++ R` (uniform support, as `CmpF.letF`'s Y3); the zero branch over a refining
family `TZ`; the successor branch over `j ↦ TF j p` for every predecessor term `p`, with `TF`
monotone in its fuel and its argument (`BodyMono`). Then the case is complete at the one-fuel
family `k ↦ caseL k (TZ k) (TF k) (TS k)`.

The derivation's scrutinee is covered at some fuel `i`, its branch at `j`; at `K = max i j + 1`
the case on `TS K` takes the same branch (`csel_approx`), the predecessor selected at `i`
approximates the one selected at `K`, and the branch at `j` over the first approximates the
branch at `K` over the second. Monotonicity of `TF` in its fuel alone wouldn't give the last
step: the predecessor term itself changes between `i` and `K` (L5). -/
theorem CmpF.caseRec (X : List (List Nat)) {s z : Tm Γ .nat} {f : Tm (.nat :: Γ) .nat}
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
    let K := max i j + 1
    have hiK : i ≤ K := Nat.le_succ_of_le (Nat.le_max_left i j)
    have hjK : j ≤ K := Nat.le_succ_of_le (Nat.le_max_right i j)
    have hselK := csel_approx_zero _ (hsm hiK) hsel
    rw [csel_agree ha₂ (hts hτ K)] at hselK
    refine ⟨K, r₂, hr₂, ha₁.trans ha₂.append_right, ?_⟩
    show v ⊑ pval (val r₂) (caseL (max i j + 1) (TZ K) (TF K) (TS K))
    rw [caseL_sel_zero _ _ _ _ hselK]
    exact Le.trans hle₂ (pval_mono _ (hzm hjK))
  · obtain ⟨i, r₁, hr₁, ha₁, hle₁⟩ := hs hτ r ρ _ hr hρ h₀
    obtain ⟨w, hw, hu⟩ := le_succ_eq hle₁
    obtain ⟨p, hsel, hp⟩ := csel_of_pval_succ (AtomPaired.coherent_val r₁) hw
    have hsp : Supp (X ++ R) p := (hts hτ i).csel hsel
    have hρ₁ : Env.Le (.cons u ρ) (envOf (val r₁) (.cons p τ)) :=
      Env.Le.cons (by rw [hp]; exact hu) (by rw [← envOf_agree ha₁ hτ]; exact hρ)
    obtain ⟨j, r₂, hr₂, ha₂, hle₂⟩ := hf p ⟨hsp, hτ.mono_append X⟩ r₁ _ v hr₁ hρ₁ hv
    let K := max i j + 1
    have hiK : i ≤ K := Nat.le_succ_of_le (Nat.le_max_left i j)
    have hjK : j ≤ K := Nat.le_succ_of_le (Nat.le_max_right i j)
    obtain ⟨p', hselK, hpp⟩ := csel_approx_succ _ (hsm hiK) hsel
    rw [csel_agree ha₂ (hts hτ K)] at hselK
    refine ⟨K, r₂, hr₂, ha₁.trans ha₂.append_right, ?_⟩
    show v ⊑ pval (val r₂) (caseL (max i j + 1) (TZ K) (TF K) (TS K))
    rw [caseL_sel_succ _ _ _ _ hselK]
    exact Le.trans hle₂ (pval_mono _ (hfm hjK hpp))

/-- **Stage one is stage two at a constant scrutinee**, except that stage one asks less of the
successor branch: refinement in fuel at each predecessor, not monotonicity in the predecessor. -/
theorem CmpF.caseF_of_caseRec (X : List (List Nat)) {s z : Tm Γ .nat} {f : Tm (.nat :: Γ) .nat}
    {ts : KicsLean.N.L} {TZ : Nat → KicsLean.N.L} {TF : Nat → KicsLean.N.L → KicsLean.N.L}
    (hs : Cmp S R τ s ts) (hts : SuppEnv R τ → Supp (X ++ R) ts)
    (hz : CmpF S (X ++ R) τ z TZ) (hzm : Refines TZ)
    (hf : ∀ p, CmpF S (X ++ R) (.cons p τ) f fun j => TF j p) (hfm : BodyMono TF) :
    CmpF S R τ (.caseNat s z f) fun k => caseL k (TZ k) (TF k) ts :=
  CmpF.caseRec (TS := fun _ => ts) X (Cmp.toF (n := 0) hs) (fun _ => Approx.refl _)
    (fun h _ => hts h) hz hzm hf hfm

/-! ## Pins -/

/-- info: 'Cleap.Bridge.CaseRec.caseL_mono_all' does not depend on any axioms -/
#guard_msgs in #print axioms caseL_mono_all

/-- info: 'Cleap.Bridge.CaseRec.CmpF.caseF' depends on axioms: [propext] -/
#guard_msgs in #print axioms CmpF.caseF

/-- info: 'Cleap.Bridge.CaseRec.csel_approx' does not depend on any axioms -/
#guard_msgs in #print axioms csel_approx

/-- info: 'Cleap.Bridge.CaseRec.CmpF.caseRec' depends on axioms: [propext] -/
#guard_msgs in #print axioms CmpF.caseRec

end CaseRec

end Cleap.Bridge
