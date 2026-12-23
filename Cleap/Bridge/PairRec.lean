import Cleap.Bridge.PairCompleteF
library_module bridge

/-!
# Cleap.Bridge.PairRec: the recursion rule (step V2.2, V3)

doc/TASK-V2.md, F5. A generated recursive definition on a number recurses **structurally on
the term** at one fuel level (its matcher's successor branch calls the matcher on the
predecessor term) and spends fuel only to narrow a hole. `recG`/`recL` are the reference form
of such a definition, with a zero branch `z n` and a step `st n p r` (predecessor `p`, recursive
result `r`), both at fuel `n`, which may close over the definition's other parameters.

* `IsRecL L z st`: the generated fuel wrapper agrees with `recL z st` (proved per definition by
  structural induction and `rfl`, `IsRecG.of_eqs`).
* **`Snd.recNat`** (soundness, F5): `recNat s z f` against `recL n z st ts`, from the scrutinee,
  the zero branch, and the step under the predecessor's and the recursive result's values. One
  scrutinee value, then the iteration (`Derives.recNat_iff`).
-/

namespace Cleap.Bridge

namespace PairRec

open Cleap.Source (Val Total Tm Derives Env Var Ctx Obs Le Iter)
open KicsLean (Valuation Coherent ID choose)
open PVal PairSound

/-! ## The reference recursion -/

/-- One fuel level of the reference recursion: `k` continues after narrowing a hole; the
successor branch recurses on the predecessor term at the same level. -/
def recG (k : KicsLean.N.L → KicsLean.N.L) (z : KicsLean.N.L)
    (st : KicsLean.N.L → KicsLean.N.L → KicsLean.N.L) : KicsLean.N.L → KicsLean.N.L
  | .zero => z
  | .succ p => st p (recG k z st p)
  | .choice i ars alts => .choice i ars fun j => recG k z st (alts j)
  | .fail => .fail
  | .hole i => KicsLean.N.L.narrow i k
  | .guard g c x => .guard g c (recG k z st x)
  | .cut => .cut

/-- The reference recursion at fuel `n`: a hole is narrowed once per level, cut at level 0. -/
def recL (z : Nat → KicsLean.N.L) (st : Nat → KicsLean.N.L → KicsLean.N.L → KicsLean.N.L) :
    Nat → KicsLean.N.L → KicsLean.N.L
  | 0 => recG (fun _ => .cut) (z 0) (st 0)
  | n + 1 => recG (recL z st n) (z (n + 1)) (st (n + 1))

/-! ## Soundness -/

variable {Γ : Ctx}

/-- The approximate value of a narrowed hole, by coherence: none, or the zero branch at zero, or
the successor branch at the successor of the hole's first child. -/
theorem pval_narrow {σ : Valuation} (hσ : Coherent σ) (i : ID) (k : KicsLean.N.L → KicsLean.N.L) :
    pval σ (KicsLean.N.L.narrow i k) = .bot ∨
    (pval σ (.hole i) = .nzero ∧ pval σ (KicsLean.N.L.narrow i k) = pval σ (k .zero)) ∨
    (pval σ (.hole i) = .succ (pval σ (.hole (.arg 0 i))) ∧
      pval σ (KicsLean.N.L.narrow i k) = pval σ (k (.succ (.hole (.arg 0 i))))) := by
  have e : KicsLean.N.L.narrow i k = KicsLean.NonDet.choice i [0, 1] fun
      | 0 => k .zero
      | 1 => k (.succ (.hole (i.child 0)))
      | _ => KicsLean.NonDet.fail := rfl
  rcases h : choose σ i [0, 1] with _ | q
  · exact .inl (by rw [e]; exact pval_choice_none σ _ h)
  · rcases choose_narrow hσ h with ⟨rfl, hz⟩ | ⟨rfl, hs⟩
    · exact .inr (.inl ⟨hz, by rw [e, pval_choice_some σ _ h]; rfl⟩)
    · exact .inr (.inr ⟨hs, by rw [e, pval_choice_some σ _ h]; rfl⟩)

/-- **The iteration.** Under the hypotheses of `Snd.recNat`, the reference recursion at every
fuel and on every term derives the recursor's iteration on the term's value. -/
theorem iter_recL {σ : Valuation} (hσ : Coherent σ) {ρ : Env Γ} {z : Tm Γ .nat}
    {f : Tm (.nat :: .nat :: Γ) .nat} {tz : Nat → KicsLean.N.L}
    {st : Nat → KicsLean.N.L → KicsLean.N.L → KicsLean.N.L}
    (hz : ∀ n, Snd σ ρ z (tz n))
    (hf : ∀ n p r, Snd σ (.cons (pval σ r) (.cons (pval σ p) ρ)) f (st n p r)) :
    ∀ n x, Iter ρ z f (pval σ x) (pval σ (recL tz st n x)) := by
  intro n
  induction n with
  | zero =>
    intro x
    induction x with
    | zero => exact .zero (hz 0)
    | succ p ih => exact .succ ih (hf 0 p _)
    | choice i ars alts ih =>
      show Iter ρ z f (pval σ (.choice i ars alts)) (pval σ (.choice i ars _))
      rcases h : choose σ i ars with _ | q
      · simp only [pval, h]; exact .bot
      · simp only [pval, h]; exact ih q
    | fail => exact .bot
    | hole i =>
      change Iter ρ z f (pval σ (.hole i))
        (pval σ (KicsLean.N.L.narrow i (fun _ => (KicsLean.N.L.cut : KicsLean.N.L))))
      rcases pval_narrow hσ i (fun _ => .cut) with h | ⟨-, h⟩ | ⟨-, h⟩ <;> (rw [h]; exact .bot)
    | guard g c x ih =>
      cases c with
      | bind bs =>
        show Iter ρ z f (pval σ (.guard g (.bind bs) x)) (pval σ (.guard g (.bind bs) _))
        simp only [pval]
        by_cases hb : (KicsLean.Constraint.bind bs).holds σ
        · rw [ite_eq_left hb, ite_eq_left hb]; exact ih
        · rw [ite_eq_right hb, ite_eq_right hb]; exact .bot
      | atom a =>
        show Iter ρ z f (pval σ (.guard g (.atom a) x)) (pval σ (.guard g (.atom a) _))
        simp only [pval]
        by_cases hb : a.truth σ
        · rw [ite_eq_left hb, ite_eq_left hb]; exact ih
        · rw [ite_eq_right hb, ite_eq_right hb]; exact .bot
    | cut => exact .bot
  | succ n ihn =>
    intro x
    induction x with
    | zero => exact .zero (hz (n + 1))
    | succ p ih => exact .succ ih (hf (n + 1) p _)
    | choice i ars alts ih =>
      show Iter ρ z f (pval σ (.choice i ars alts)) (pval σ (.choice i ars _))
      rcases h : choose σ i ars with _ | q
      · simp only [pval, h]; exact .bot
      · simp only [pval, h]; exact ih q
    | fail => exact .bot
    | hole i =>
      change Iter ρ z f (pval σ (.hole i)) (pval σ (KicsLean.N.L.narrow i (recL tz st n)))
      rcases pval_narrow hσ i (recL tz st n) with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [h]; exact .bot
      · rw [h₁, h₂]; exact ihn .zero
      · rw [h₁, h₂]; exact ihn (.succ (.hole (.arg 0 i)))
    | guard g c x ih =>
      cases c with
      | bind bs =>
        show Iter ρ z f (pval σ (.guard g (.bind bs) x)) (pval σ (.guard g (.bind bs) _))
        simp only [pval]
        by_cases hb : (KicsLean.Constraint.bind bs).holds σ
        · rw [ite_eq_left hb, ite_eq_left hb]; exact ih
        · rw [ite_eq_right hb, ite_eq_right hb]; exact .bot
      | atom a =>
        show Iter ρ z f (pval σ (.guard g (.atom a) x)) (pval σ (.guard g (.atom a) _))
        simp only [pval]
        by_cases hb : a.truth σ
        · rw [ite_eq_left hb, ite_eq_left hb]; exact ih
        · rw [ite_eq_right hb, ite_eq_right hb]; exact .bot
    | cut => exact .bot

/-- **V3, soundness of recursion.** -/
theorem Snd.recNat {σ : Valuation} (hσ : Coherent σ) {ρ : Env Γ} {s z : Tm Γ .nat}
    {f : Tm (.nat :: .nat :: Γ) .nat} {ts : KicsLean.N.L} {tz : Nat → KicsLean.N.L}
    {st : Nat → KicsLean.N.L → KicsLean.N.L → KicsLean.N.L} (n : Nat)
    (hs : Snd σ ρ s ts) (hz : ∀ n, Snd σ ρ z (tz n))
    (hf : ∀ n p r, Snd σ (.cons (pval σ r) (.cons (pval σ p) ρ)) f (st n p r)) :
    Snd σ ρ (.recNat s z f) (recL tz st n ts) :=
  Derives.recNat_iff.mpr ⟨_, hs, iter_recL hσ hz hf n ts⟩

/-! ## Equations of the reference recursion -/

section Eqns

variable (tz : Nat → KicsLean.N.L) (st : Nat → KicsLean.N.L → KicsLean.N.L → KicsLean.N.L)

theorem recL_zero (n : Nat) : recL tz st n .zero = tz n := by cases n <;> rfl

theorem recL_succ (n : Nat) (p : KicsLean.N.L) : recL tz st n (.succ p) = st n p (recL tz st n p) := by
  cases n <;> rfl

theorem recL_choice (n : Nat) (i : ID) (ars : List Nat) (alts : Nat → KicsLean.N.L) :
    recL tz st n (.choice i ars alts) = KicsLean.NonDet.choice i ars fun j => recL tz st n (alts j) := by
  cases n <;> rfl

theorem recL_guard (n : Nat) (g : ID) (c : KicsLean.Constraint) (x : KicsLean.N.L) :
    recL tz st n (.guard g c x) = .guard g c (recL tz st n x) := by
  cases n <;> rfl

theorem recL_hole (n : Nat) (i : ID) :
    recL tz st (n + 1) (.hole i) = KicsLean.NonDet.choice i [0, 1] fun
      | 0 => recL tz st n .zero
      | 1 => recL tz st n (.succ (.hole (.arg 0 i)))
      | _ => KicsLean.NonDet.fail := rfl

end Eqns

/-! ## Monotonicity in fuel -/

open KicsLean.N.L (Approx) in
/-- Narrowing is monotone in its continuation. -/
theorem narrow_approx {i : ID} {k k' : KicsLean.N.L → KicsLean.N.L} (h : ∀ y, Approx (k y) (k' y)) :
    Approx (KicsLean.N.L.narrow i k) (KicsLean.N.L.narrow i k') :=
  Approx.choice fun
    | 0 => h _
    | 1 => h _
    | _ + 2 => .fail

open KicsLean.N.L (Approx) in
/-- One level of the reference recursion is monotone in its continuation, zero branch and step. -/
theorem recG_mono {k k' : KicsLean.N.L → KicsLean.N.L} {z z' : KicsLean.N.L}
    {st st' : KicsLean.N.L → KicsLean.N.L → KicsLean.N.L} (hk : ∀ y, Approx (k y) (k' y))
    (hz : Approx z z') (hst : ∀ p {q q'}, Approx q q' → Approx (st p q) (st' p q')) :
    ∀ x, Approx (recG k z st x) (recG k' z' st' x)
  | .zero => hz
  | .succ p => hst p (recG_mono hk hz hst p)
  | .choice _ _ alts => .choice fun j => recG_mono hk hz hst (alts j)
  | .fail => .fail
  | .hole _ => narrow_approx hk
  | .guard _ _ x => .guard (recG_mono hk hz hst x)
  | .cut => .cut _

section Mono

open KicsLean.N.L (Approx)
open PairCompleteF (Refines)

variable {tz : Nat → KicsLean.N.L} {st : Nat → KicsLean.N.L → KicsLean.N.L → KicsLean.N.L}

/-- The step refines with fuel and is monotone in the recursive result. -/
def StepMono (st : Nat → KicsLean.N.L → KicsLean.N.L → KicsLean.N.L) : Prop :=
  ∀ {n m : Nat} (p : KicsLean.N.L) {q q' : KicsLean.N.L}, n ≤ m → Approx q q' → Approx (st n p q) (st m p q')

theorem recL_step (hzm : Refines tz) (hfm : StepMono st) :
    ∀ n x, Approx (recL tz st n x) (recL tz st (n + 1) x)
  | 0, x => recG_mono (fun _ => .cut _) (hzm (Nat.zero_le 1)) (fun p _ _ h => hfm p (Nat.zero_le 1) h) x
  | n + 1, x => recG_mono (fun y => recL_step hzm hfm n y) (hzm (Nat.le_succ _))
      (fun p _ _ h => hfm p (Nat.le_succ _) h) x

/-- **The reference recursion refines with fuel.** -/
theorem recL_mono (hzm : Refines tz) (hfm : StepMono st) {n m : Nat} (h : n ≤ m) (x : KicsLean.N.L) :
    Approx (recL tz st n x) (recL tz st m x) := by
  induction h with
  | refl => exact Approx.refl _
  | step _ ih => exact ih.trans (recL_step hzm hfm _ x)

end Mono

/-! ## Supports -/

open PairComplete

theorem Supp.recG {R : List (List Nat)} {k : KicsLean.N.L → KicsLean.N.L} {z : KicsLean.N.L}
    {st : KicsLean.N.L → KicsLean.N.L → KicsLean.N.L} (hk : ∀ y, Supp R y → Supp R (k y))
    (hz : Supp R z) (hst : ∀ p q, Supp R p → Supp R q → Supp R (st p q)) :
    ∀ {x : KicsLean.N.L}, Supp R x → Supp R (recG k z st x)
  | _, .zero => hz
  | _, .succ hp => hst _ _ hp (Supp.recG hk hz hst hp)
  | _, .choice hi ha => .choice hi fun j => Supp.recG hk hz hst (ha j)
  | _, .fail => .fail
  | _, .hole hi => .choice hi fun
      | 0 => hk _ .zero
      | 1 => hk _ (.succ (.hole hi))
      | _ + 2 => .fail
  | _, .guard hc hx => .guard hc (Supp.recG hk hz hst hx)
  | _, .cut => .cut

/-- The reference recursion keeps supports. -/
theorem Supp.recL {R : List (List Nat)} {tz : Nat → KicsLean.N.L}
    {st : Nat → KicsLean.N.L → KicsLean.N.L → KicsLean.N.L} (hzs : ∀ n, Supp R (tz n))
    (hfs : ∀ n p q, Supp R p → Supp R q → Supp R (st n p q)) :
    ∀ (n : Nat) {x : KicsLean.N.L}, Supp R x → Supp R (recL tz st n x)
  | 0, _, h => Supp.recG (fun _ _ => .cut) (hzs 0) (hfs 0) h
  | n + 1, _, h => Supp.recG (fun _ hy => Supp.recL hzs hfs n hy) (hzs _) (hfs _) h

/-! ## Selection: the recursion at a selected branch -/

section Sel

open PairCompleteF (Refines pval_mono)

variable {tz : Nat → KicsLean.N.L} {st : Nat → KicsLean.N.L → KicsLean.N.L → KicsLean.N.L}

/-- A scrutinee that selects zero: one level up, the recursion covers the zero branch. -/
theorem sel_zero (σ : Valuation) (hzm : Refines tz) (m : Nat) :
    ∀ {x : KicsLean.N.L}, csel σ x = some none → pval σ (tz m) ⊑ pval σ (recL tz st (m + 1) x)
  | .zero, _ => by rw [recL_zero]; exact pval_mono σ (hzm (Nat.le_succ m))
  | .succ _, h => nomatch h
  | .choice i ars alts, h => by
    rw [csel.eq_3] at h
    rcases hc : choose σ i ars with _ | k
    · rw [hc] at h; cases h
    · rw [hc] at h
      rw [recL_choice, pval_choice_some σ _ hc]
      exact sel_zero σ hzm m h
  | .fail, h => nomatch h
  | .hole i, h => by
    rw [recL_hole, pval_choice_some σ _ (choose_zero (csel_hole_zero h))]
    show _ ⊑ pval σ (recL tz st m .zero)
    rw [recL_zero]; exact Le.refl _
  | .guard g (.bind bs) x, h => by
    rw [csel.eq_6] at h
    rw [recL_guard, pval.eq_6]
    by_cases hc : (KicsLean.Constraint.bind bs).holds σ = true
    · rw [ite_eq_left hc] at h ⊢; exact sel_zero σ hzm m h
    · rw [ite_eq_right hc] at h; cases h
  | .guard g (.atom a) x, h => by
    rw [csel.eq_7] at h
    rw [recL_guard, pval.eq_7]
    by_cases hc : a.truth σ = true
    · rw [ite_eq_left hc] at h ⊢; exact sel_zero σ hzm m h
    · rw [ite_eq_right hc] at h; cases h
  | .cut, h => nomatch h

/-- A scrutinee that selects a successor with predecessor `p`: one level up, the recursion
covers the recursion at the successor of `p`. -/
theorem sel_succ (σ : Valuation) (hzm : Refines tz) (hfm : StepMono st) (m : Nat) :
    ∀ {x p : KicsLean.N.L}, csel σ x = some (some p) →
      pval σ (recL tz st m (.succ p)) ⊑ pval σ (recL tz st (m + 1) x)
  | .zero, _, h => nomatch h
  | .succ _, _, h => by cases h; exact pval_mono σ (recL_step hzm hfm m _)
  | .choice i ars alts, _, h => by
    rw [csel.eq_3] at h
    rcases hc : choose σ i ars with _ | k
    · rw [hc] at h; cases h
    · rw [hc] at h
      rw [recL_choice, pval_choice_some σ _ hc]
      exact sel_succ σ hzm hfm m h
  | .fail, _, h => nomatch h
  | .hole i, _, h => by
    obtain ⟨g, hg, rfl⟩ := csel_hole_succ h
    rw [recL_hole, pval_choice_some σ _ (choose_one hg)]
    exact Le.refl _
  | .guard g (.bind bs) x, _, h => by
    rw [csel.eq_6] at h
    rw [recL_guard, pval.eq_6]
    by_cases hc : (KicsLean.Constraint.bind bs).holds σ = true
    · rw [ite_eq_left hc] at h ⊢; exact sel_succ σ hzm hfm m h
    · rw [ite_eq_right hc] at h; cases h
  | .guard g (.atom a) x, _, h => by
    rw [csel.eq_7] at h
    rw [recL_guard, pval.eq_7]
    by_cases hc : a.truth σ = true
    · rw [ite_eq_left hc] at h ⊢; exact sel_succ σ hzm hfm m h
    · rw [ite_eq_right hc] at h; cases h
  | .cut, _, h => nomatch h

end Sel

/-! ## Completeness of recursion -/

section Complete

open Cleap.Std (val)
open KicsLean (GTerm)
open PairCompleteF (CmpF Refines pval_mono)

variable {S : KicsLean.TypingCtx} {R : List (List Nat)} {τ : TEnv Γ}
  {tz : Nat → KicsLean.N.L} {st : Nat → KicsLean.N.L → KicsLean.N.L → KicsLean.N.L}

/-- **The iteration, complete.** From a root assignment under which the scrutinee's term covers
the iterated value, the recursion at some fuel covers the iteration's result, changing only roots
outside `X ++ R`. Induction on the iteration (F5). -/
theorem iter_cmp (X : List (List Nat)) {ρ : Env Γ} {z : Tm Γ .nat}
    {f : Tm (.nat :: .nat :: Γ) .nat} (hτ : SuppEnv (X ++ R) τ)
    (hz : CmpF S (X ++ R) τ z tz) (hzm : Refines tz) (hzs : ∀ n, Supp (X ++ R) (tz n))
    (hf : ∀ p q, CmpF S (X ++ R) (.cons q (.cons p τ)) f fun n => st n p q)
    (hfs : ∀ n p q, Supp (X ++ R) p → Supp (X ++ R) q → Supp (X ++ R) (st n p q))
    (hfm : StepMono st) {u v : Val .nat} (hi : Iter ρ z f u v) :
    ∀ (r : List Nat → GTerm) (x : KicsLean.N.L), RootsOK S r → Env.Le ρ (envOf (val r) τ) →
      Supp (X ++ R) x → u ⊑ pval (val r) x →
        ∃ n r', RootsOK S r' ∧ AgreeOn (X ++ R) r r' ∧ v ⊑ pval (val r') (recL tz st n x) := by
  induction hi with
  | bot => intro r _ hr _ _ _; exact ⟨0, r, hr, AgreeOn.refl _ r, .bot⟩
  | zero hzd =>
    intro r x hr hρ hx hux
    have hsel := csel_of_pval_zero _ (le_nzero_eq hux)
    obtain ⟨n, r', hr', ha, hle⟩ := hz hτ r ρ _ hr hρ hzd
    rw [csel_agree ha hx] at hsel
    exact ⟨n + 1, r', hr', ha, hle.trans (sel_zero _ hzm n hsel)⟩
  | @succ u' rs v' _ hfd ih =>
    intro r x hr hρ hx hux
    obtain ⟨w, hw, hu'⟩ := le_succ_eq hux
    obtain ⟨p, hsel, hp⟩ := csel_of_pval_succ (AtomPaired.coherent_val r) hw
    have hsp : Supp (X ++ R) p := hx.csel hsel
    obtain ⟨n₁, r₁, hr₁, ha₁, hle₁⟩ := ih r p hr hρ hsp (by rw [hp]; exact hu')
    have hq : Supp (X ++ R) (recL tz st n₁ p) := Supp.recL hzs hfs n₁ hsp
    have hρ₁ : Env.Le (.cons rs (.cons u' ρ))
        (envOf (val r₁) (.cons (recL tz st n₁ p) (.cons p τ))) :=
      Env.Le.cons hle₁ (Env.Le.cons (by rw [← pval_agree ha₁ hsp, hp]; exact hu')
        (by rw [← envOf_agree ha₁ hτ]; exact hρ))
    obtain ⟨n₂, r₂, hr₂, ha₂, hle₂⟩ := hf p (recL tz st n₁ p) ⟨hq, hsp, hτ⟩ r₁ _ _ hr₁ hρ₁ hfd
    have hsel₂ : csel (val r₂) x = some (some p) := by
      rw [← csel_agree (ha₁.trans ha₂) hx]; exact hsel
    refine ⟨max n₁ n₂ + 1, r₂, hr₂, ha₁.trans ha₂, ?_⟩
    refine hle₂.trans (Le.trans ?_ (sel_succ _ hzm hfm _ hsel₂))
    rw [recL_succ]
    exact pval_mono _ (hfm p (Nat.le_max_right _ _) (recL_mono hzm hfm (Nat.le_max_left _ _) p))

/-- **V3, completeness of recursion** (F5). The scrutinee's term reads only `X ++ R`; the zero
branch and the step are complete with fuel over `X ++ R`, keep supports, and refine with fuel.
The step is quantified over the predecessor's term `p` and the recursive result's term `q`; the
supports of the zero branch and the step may use those of the environment. -/
theorem CmpF.recNat (X : List (List Nat)) {s z : Tm Γ .nat} {f : Tm (.nat :: .nat :: Γ) .nat}
    {ts : KicsLean.N.L} (hs : Cmp S R τ s ts) (hts : SuppEnv R τ → Supp (X ++ R) ts)
    (hz : CmpF S (X ++ R) τ z tz) (hzm : Refines tz)
    (hzs : SuppEnv R τ → ∀ n, Supp (X ++ R) (tz n))
    (hf : ∀ p q, CmpF S (X ++ R) (.cons q (.cons p τ)) f fun n => st n p q)
    (hfs : SuppEnv R τ → ∀ n p q, Supp (X ++ R) p → Supp (X ++ R) q → Supp (X ++ R) (st n p q))
    (hfm : StepMono st) : CmpF S R τ (.recNat s z f) fun n => recL tz st n ts := by
  intro hτ r ρ v hr hρ h
  obtain ⟨u, hu, hit⟩ := Derives.recNat_iff.mp h
  obtain ⟨r₁, hr₁, ha₁, hle₁⟩ := hs hτ r ρ u hr hρ hu
  have hρ₁ : Env.Le ρ (envOf (val r₁) τ) := by rw [← envOf_agree ha₁ hτ]; exact hρ
  obtain ⟨n, r₂, hr₂, ha₂, hle₂⟩ := iter_cmp X (hτ.mono_append X) hz hzm (hzs hτ) hf (hfs hτ) hfm hit
    r₁ ts hr₁ hρ₁ (hts hτ) hle₁
  exact ⟨n, r₂, hr₂, ha₁.trans ha₂.append_right, hle₂⟩

end Complete

/-- info: 'Cleap.Bridge.PairRec.Snd.recNat' depends on axioms: [propext] -/
#guard_msgs in #print axioms Snd.recNat
/-- info: 'Cleap.Bridge.PairRec.CmpF.recNat' depends on axioms: [propext] -/
#guard_msgs in #print axioms CmpF.recNat

end PairRec

end Cleap.Bridge
