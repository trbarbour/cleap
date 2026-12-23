import Cleap.Bridge.A7Case
import Cleap.Bridge.CaseRec
import Cleap.Bridge.NoAtomRules
import Cleap.Source.CaseRefine
library_module bridge

/-!
# Cleap.Bridge.A7Rules: pairing a match on a predecessor (step A7, H1–H3)

doc/TASK-A7.md.

* **A branch that ignores its predecessor (H1)**: `Snd.caseSkip`, `Cmp.caseSkip`, `CmpF.caseSkip`. The
  successor branch is paired once, with its variable undefined on both sides; no premise quantifies
  over a predecessor. The source fact is that the branch does not read the variable
  (`Demandless.of_unread`, decided from the term).
* **Three alternatives (H3)**: `Snd.caseThree`, `Cmp.caseThree`, `CmpF.caseThree`. The source is a case
  whose successor branch `f` inspects the predecessor (`Needs`). `f` is paired twice: with the
  predecessor zero, and with it the successor of `w`. Wherever the branch is written with it, the
  predecessor is then a known constructor, as in the generated program. `Needs` is what completeness
  asks beyond that: with the predecessor undefined the program has no result, so the branch may have
  none (Z4). The inner case on the known predecessor is resolved by `*.knownZero` and `*.knownSucc`.
* **H2**, `three_iff`: the nested case derives exactly what the alternative selected by the compiled
  match (`select`) derives, at every number the scrutinee derives, undefined and half-defined ones included.
  `pval_caseThree` is the same reading of the generated matcher's reference form.
* **Four alternatives** (Z7) follow by iteration: `*.split` turns a branch paired at the two known
  predecessors into one paired at every predecessor, and it can be applied to its own premise.
* Supports, refinement and the absence of atoms for `caseV`, beside those of `caseL`.
-/

namespace Cleap.Bridge.A7Rules

open Cleap.Source (Val Tm Var Derives Env Ctx Le)
open KicsLean (Valuation Coherent GTerm)
open KicsLean.N.L (Approx NoAtom)
open Cleap.Std (val)
open PVal PairSound PairComplete PairCompleteF PairRec PairLetF CaseRec A7Case
open Cleap.Bridge.PairRoute (suppEnv_get)

variable {Γ : Ctx} {S : KicsLean.TypingCtx} {R : List (List Nat)} {τ : TEnv Γ}

/-! ## A variable a term does not read -/

/-- Two environments that agree except at one index. -/
def AgreeOff (i : Nat) (ρ ρ' : Env Γ) : Prop := ∀ (a : Cleap.Source.Ty) (x : Var Γ a), x.idx ≠ i → ρ.get x = ρ'.get x

theorem AgreeOff.cons {b : Cleap.Source.Ty} {i : Nat} {ρ ρ' : Env Γ} (h : AgreeOff i ρ ρ') (u : Val b) :
    AgreeOff (i + 1) (.cons u ρ) (.cons u ρ')
  | _, .here, _ => rfl
  | _, .there x, hx => h _ x fun e => hx (congrArg (· + 1) e)

theorem AgreeOff.symm {i : Nat} {ρ ρ' : Env Γ} (h : AgreeOff i ρ ρ') : AgreeOff i ρ' ρ :=
  fun a x hx => (h a x hx).symm

/-- **Whether a term can need a variable** (step A8): it reads it other than in a binding that nothing
needs. As `readsIdx`, except at a `let`. -/
def needs : {Γ : Ctx} → {a : Cleap.Source.Ty} → Tm Γ a → Nat → Bool
  | _, _, .var x, i => x.idx == i
  | _, _, .let_ e b, i => (needs b 0 && needs e i) || needs b (i + 1)
  | _, _, .choice a b, i => needs a i || needs b i
  | _, _, .failed, _ => false
  | _, _, .zero, _ => false
  | _, _, .one, _ => false
  | _, _, .pair a b, i => needs a i || needs b i
  | _, _, .fst e, i => needs e i
  | _, _, .snd e, i => needs e i
  | _, _, .caseBit s t f, i => needs s i || needs t i || needs f i
  | _, _, .nzero, _ => false
  | _, _, .succ e, i => needs e i
  | _, _, .caseNat s z f, i => needs s i || needs z i || needs f (i + 1)
  | _, _, .free, _ => false
  | _, _, .eq a b, i => needs a i || needs b i
  | _, _, .guard c e, i => needs c i || needs e i
  | _, _, .atom _ ts _, i => ts.any (·.2.idx == i)
  | _, _, .recNat s z f, i => needs s i || needs z i || needs f (i + 2)
  | _, _, .checked _ x y, i => x.idx == i || y.idx == i

/-- **A term that does not need a variable derives the same without its value.** -/
theorem derives_unneeded {Γ : Ctx} {a : Cleap.Source.Ty} (e : Tm Γ a) :
    ∀ {i : Nat} {ρ ρ' : Env Γ} {v : Val a}, needs e i = false → AgreeOff i ρ ρ' →
      Derives ρ e v → Derives ρ' e v := by
  induction e with
  | var x =>
    intro i ρ ρ' v hr h d
    have hx : x.idx ≠ i := by simpa [needs] using hr
    exact Derives.var_iff.mpr (h _ x hx ▸ Derives.var_iff.mp d)
  | let_ _ _ h₁ h₂ =>
    intro i ρ ρ' v hr h d
    simp only [needs, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hr
    obtain ⟨u, d₁, d₂⟩ := Derives.let_iff.mp d
    rcases hr.1 with hb | he
    · -- Nothing needs the bound value: it may be undefined.
      refine Derives.let_iff.mpr ⟨.bot, .bot, h₂ hr.2 (h.cons .bot) (h₂ hb ?_ d₂)⟩
      intro a x hx
      cases x with
      | here => exact absurd rfl hx
      | there x => rfl
    · exact Derives.let_iff.mpr ⟨u, h₁ he h d₁, h₂ hr.2 (h.cons u) d₂⟩
  | choice _ _ h₁ h₂ =>
    intro i ρ ρ' v hr h d
    simp only [needs, Bool.or_eq_false_iff] at hr
    exact Derives.choice_iff.mpr ((Derives.choice_iff.mp d).imp (h₁ hr.1 h) (h₂ hr.2 h))
  | failed => intro _ _ _ _ _ _ d; exact Derives.failed_iff.mpr (Derives.failed_iff.mp d)
  | zero => intro _ _ _ _ _ _ d; exact Derives.zero_iff.mpr (Derives.zero_iff.mp d)
  | one => intro _ _ _ _ _ _ d; exact Derives.one_iff.mpr (Derives.one_iff.mp d)
  | nzero => intro _ _ _ _ _ _ d; exact Derives.nzero_iff.mpr (Derives.nzero_iff.mp d)
  | free => intro _ _ _ _ _ _ _; exact .free
  | pair _ _ h₁ h₂ =>
    intro i ρ ρ' v hr h d
    simp only [needs, Bool.or_eq_false_iff] at hr
    exact Derives.pair_iff.mpr ((Derives.pair_iff.mp d).imp_right
      fun ⟨v₁, v₂, e, d₁, d₂⟩ => ⟨v₁, v₂, e, h₁ hr.1 h d₁, h₂ hr.2 h d₂⟩)
  | fst _ ih => intro i ρ ρ' v hr h d; exact Derives.fst_iff.mpr ((Derives.fst_iff.mp d).imp_right (ih hr h))
  | snd _ ih => intro i ρ ρ' v hr h d; exact Derives.snd_iff.mpr ((Derives.snd_iff.mp d).imp_right (ih hr h))
  | caseBit _ _ _ h₁ h₂ h₃ =>
    intro i ρ ρ' v hr h d
    simp only [needs, Bool.or_eq_false_iff] at hr
    exact Derives.caseBit_iff.mpr ((Derives.caseBit_iff.mp d).imp_right fun d =>
      d.imp (fun d => ⟨h₁ hr.1.1 h d.1, h₂ hr.1.2 h d.2⟩) fun d => ⟨h₁ hr.1.1 h d.1, h₃ hr.2 h d.2⟩)
  | succ _ ih =>
    intro i ρ ρ' v hr h d
    exact Derives.succ_iff.mpr ((Derives.succ_iff.mp d).imp_right fun ⟨w, e, d⟩ => ⟨w, e, ih hr h d⟩)
  | caseNat _ _ _ h₁ h₂ h₃ =>
    intro i ρ ρ' v hr h d
    simp only [needs, Bool.or_eq_false_iff] at hr
    exact Derives.caseNat_iff.mpr ((Derives.caseNat_iff.mp d).imp_right fun d =>
      d.imp (fun d => ⟨h₁ hr.1.1 h d.1, h₂ hr.1.2 h d.2⟩)
        fun ⟨u, d₁, d₂⟩ => ⟨u, h₁ hr.1.1 h d₁, h₃ hr.2 (h.cons u) d₂⟩)
  | eq _ _ h₁ h₂ =>
    intro i ρ ρ' v hr h d
    simp only [needs, Bool.or_eq_false_iff] at hr
    exact Derives.eq_iff.mpr ((Derives.eq_iff.mp d).imp_right
      fun ⟨e, w, t, d₁, d₂⟩ => ⟨e, w, t, h₁ hr.1 h d₁, h₂ hr.2 h d₂⟩)
  | guard _ _ h₁ h₂ =>
    intro i ρ ρ' v hr h d
    simp only [needs, Bool.or_eq_false_iff] at hr
    exact Derives.guard_iff.mpr ((Derives.guard_iff.mp d).imp_right fun d => ⟨h₁ hr.1 h d.1, h₂ hr.2 h d.2⟩)
  | atom rel ts k =>
    intro i ρ ρ' v hr h d
    have hl : ∀ ts : List (Int × Var _ .nat), ts.any (·.2.idx == i) = false →
        Cleap.Source.linVal ρ ts = Cleap.Source.linVal ρ' ts := by
      intro ts
      induction ts with
      | nil => intro _; rfl
      | cons p ts ih =>
        intro hr
        simp only [List.any_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hr
        simp only [Cleap.Source.linVal, h _ p.2 hr.1, ih hr.2]
    have e := hl ts hr
    rw [Derives.atom_iff] at d ⊢
    rw [← e]; exact d
  | recNat _ _ _ h₁ h₂ h₃ =>
    intro i ρ ρ' v hr h d
    simp only [needs, Bool.or_eq_false_iff] at hr
    obtain ⟨n, d₁, d₂⟩ := Derives.recNat_iff.mp d
    refine Derives.recNat_iff.mpr ⟨n, h₁ hr.1.1 h d₁, ?_⟩
    clear d d₁
    induction d₂ with
    | bot => exact .bot
    | zero d => exact .zero (h₂ hr.1.2 h d)
    | succ _ d ih => exact .succ ih (h₃ hr.2 ((h.cons _).cons _) d)
  | checked o x y =>
    intro i ρ ρ' v hr h d
    simp only [needs, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hr
    rw [Derives.checked_iff] at d ⊢
    rw [← h _ x hr.1, ← h _ y hr.2]; exact d

/-- A term that does not read a variable does not need it. -/
theorem needs_of_unread {Γ : Ctx} {a : Cleap.Source.Ty} (e : Tm Γ a) :
    ∀ {i : Nat}, e.readsIdx i = false → needs e i = false := by
  induction e <;> intro i h <;> first | exact h | (simp_all [Tm.readsIdx, needs]; done)

/-- **A term that does not read a variable derives the same without its value.** -/
theorem derives_unread {Γ : Ctx} {a : Cleap.Source.Ty} (e : Tm Γ a) {i : Nat} {ρ ρ' : Env Γ} {v : Val a}
    (h : e.readsIdx i = false) (ha : AgreeOff i ρ ρ') (d : Derives ρ e v) : Derives ρ' e v :=
  derives_unneeded e (needs_of_unread e h) ha d

/-- **A body that does not need its variable does not demand it** (Z1): the premise of `letDrop` and
of the skipping case, decided from the term. -/
theorem Demandless.of_unneeded {e : Tm (.nat :: Γ) .nat} (h : needs e 0 = false) : Demandless e :=
  fun ρ u _ d => derives_unneeded e h (ρ := .cons u ρ)
    (fun a x hx => match a, x, hx with
      | _, .here, hx => absurd rfl hx
      | _, .there _, _ => rfl) d

/-- The same for a body that does not read it. -/
theorem Demandless.of_unread {e : Tm (.nat :: Γ) .nat} (h : e.readsIdx 0 = false) : Demandless e :=
  Demandless.of_unneeded (needs_of_unread e h)

/-! ## H1: the branch that ignores its predecessor -/

/-- **H1, soundness.** The successor branch is paired once, its variable undefined. -/
theorem Snd.caseSkip {σ : Valuation} (hσ : Coherent σ) {ρ : Env Γ} {s z : Tm Γ .nat}
    {f : Tm (.nat :: Γ) .nat} {n : Nat} {ts tz tf : KicsLean.N.L} (hs : Snd σ ρ s ts)
    (hz : Snd σ ρ z tz) (hf : Snd σ (.cons (pval σ .cut) ρ) f tf) :
    Snd σ ρ (.caseNat s z f) (caseL n tz (fun _ => tf) ts) :=
  Snd.case hσ hs hz fun _ => Derives.env_mono hf (Env.Le.cons .bot fun _ _ => Le.refl _)

theorem cmp_skip {f : Tm (.nat :: Γ) .nat} {tf : KicsLean.N.L} (hd : Demandless f)
    (hf : Cmp S R (.cons .cut τ) f tf) (p : KicsLean.N.L) : Cmp S R (.cons p τ) f tf := by
  intro hτ r ρ v hr hρ h
  cases ρ with
  | cons u ρ =>
    exact hf ⟨.cut, hτ.2⟩ r _ v hr (Env.Le.cons .bot fun _ x => hρ _ (.there x)) (hd ρ u v h)

theorem cmpF_skip {f : Tm (.nat :: Γ) .nat} {TF : Nat → KicsLean.N.L} (hd : Demandless f)
    (hf : CmpF S R (.cons .cut τ) f TF) (p : KicsLean.N.L) : CmpF S R (.cons p τ) f TF := by
  intro hτ r ρ v hr hρ h
  cases ρ with
  | cons u ρ =>
    exact hf ⟨.cut, hτ.2⟩ r _ v hr (Env.Le.cons .bot fun _ x => hρ _ (.there x)) (hd ρ u v h)

/-- **H1, completeness at one fuel.** -/
theorem Cmp.caseSkip (X : List (List Nat)) {s z : Tm Γ .nat} {f : Tm (.nat :: Γ) .nat} {n : Nat}
    {ts tz tf : KicsLean.N.L} (hs : Cmp S R τ s ts) (hts : SuppEnv R τ → Supp (X ++ R) ts)
    (hz : Cmp S (X ++ R) τ z tz) (hd : Demandless f) (hf : Cmp S (X ++ R) (.cons .cut τ) f tf) :
    Cmp S R τ (.caseNat s z f) (caseL (n + 1) tz (fun _ => tf) ts) :=
  PairGenRules.Cmp.caseC X hs hts hz (cmp_skip hd hf)

/-- **H1, completeness with fuel.** -/
theorem CmpF.caseSkip (X : List (List Nat)) {s z : Tm Γ .nat} {f : Tm (.nat :: Γ) .nat}
    {TS TZ TF : Nat → KicsLean.N.L} (hs : CmpF S R τ s TS) (hsm : Refines TS)
    (hts : SuppEnv R τ → ∀ i, Supp (X ++ R) (TS i)) (hz : CmpF S (X ++ R) τ z TZ) (hzm : Refines TZ)
    (hd : Demandless f) (hf : CmpF S (X ++ R) (.cons .cut τ) f TF) (hfm : Refines TF) :
    CmpF S R τ (.caseNat s z f) fun k => caseL k (TZ k) (fun _ => TF k) (TS k) :=
  CmpF.caseRec (TF := fun j _ => TF j) X hs hsm hts hz hzm (cmpF_skip hd hf) fun h _ => hfm h

/-! ## Three alternatives -/

/-- **A term inspects a variable first**: with the variable undefined it has no result. The form the
source of three alternatives has at its successor branch (`Needs.case`, `Needs.let_`). -/
def Needs (x : Var Γ .nat) (e : Tm Γ .nat) : Prop :=
  ∀ (ρ : Env Γ) (v : Val .nat), ρ.get x = .bot → Derives ρ e v → v = .bot

theorem Needs.case (x : Var Γ .nat) (z : Tm Γ .nat) (f : Tm (.nat :: Γ) .nat) :
    Needs x (.caseNat (.var x) z f) := by
  intro ρ v hx h
  rcases Derives.caseNat_iff.mp h with h | ⟨h, -⟩ | ⟨u, h, -⟩
  · exact h
  · have := Derives.var_iff.mp h; rw [hx] at this; cases this
  · have := Derives.var_iff.mp h; rw [hx] at this; cases this

theorem Needs.let_ {x : Var Γ .nat} {e₁ : Tm Γ .nat} {e₂ : Tm (.nat :: Γ) .nat} (h : Needs (.there x) e₂) :
    Needs x (.let_ e₁ e₂) := by
  intro ρ v hx d
  obtain ⟨u, -, d⟩ := Derives.let_iff.mp d
  exact h _ v hx d

/-! ### A case on a known number -/

theorem Snd.knownZero {σ : Valuation} {ρ : Env Γ} {x : Var Γ .nat} {a : Tm Γ .nat}
    {b : Tm (.nat :: Γ) .nat} {t : KicsLean.N.L} (hx : ρ.get x = .nzero) (ha : Snd σ ρ a t) :
    Snd σ ρ (.caseNat (.var x) a b) t :=
  .caseNZero (Derives.var (hx ▸ Le.refl _)) ha

theorem Snd.knownSucc {σ : Valuation} {ρ : Env Γ} {x : Var Γ .nat} {a : Tm Γ .nat}
    {b : Tm (.nat :: Γ) .nat} {w t : KicsLean.N.L} (hx : ρ.get x = .succ (pval σ w))
    (hb : Snd σ (.cons (pval σ w) ρ) b t) : Snd σ ρ (.caseNat (.var x) a b) t :=
  .caseSucc (Derives.var (hx ▸ Le.refl _)) hb

/-- What a derivation of a case on a variable known to be zero or a successor is. -/
theorem case_known {σ : Valuation} {ρ : Env Γ} {x : Var Γ .nat} {a : Tm Γ .nat}
    {b : Tm (.nat :: Γ) .nat} {v : Val .nat} {t : KicsLean.N.L} (hρ : Env.Le ρ (envOf σ τ))
    (hx : τ.get x = t) (h : Derives ρ (.caseNat (.var x) a b) v) :
    v = .bot ∨ (pval σ t = .nzero ∧ Derives ρ a v) ∨
      ∃ u w, pval σ t = .succ w ∧ u ⊑ w ∧ Derives (.cons u ρ) b v := by
  have hle : ρ.get x ⊑ pval σ t := by have := hρ _ x; rwa [envOf_get, hx] at this
  rcases Derives.caseNat_iff.mp h with h | ⟨h, d⟩ | ⟨u, h, d⟩
  · exact .inl h
  · exact .inr (.inl ⟨le_nzero_eq ((Derives.var_iff.mp h).trans hle), d⟩)
  · obtain ⟨w, hw, hu⟩ := le_succ_eq ((Derives.var_iff.mp h).trans hle)
    exact .inr (.inr ⟨u, w, hw, hu, d⟩)

theorem Cmp.knownZero {x : Var Γ .nat} {a : Tm Γ .nat} {b : Tm (.nat :: Γ) .nat} {t : KicsLean.N.L}
    (hx : τ.get x = .zero) (ha : Cmp S R τ a t) : Cmp S R τ (.caseNat (.var x) a b) t := by
  intro hτ r ρ v hr hρ h
  rcases case_known hρ hx h with rfl | ⟨-, d⟩ | ⟨u, w, hw, -⟩
  · exact ⟨r, hr, AgreeOn.refl R r, .bot⟩
  · exact ha hτ r ρ v hr hρ d
  · cases hw

theorem Cmp.knownSucc {x : Var Γ .nat} {a : Tm Γ .nat} {b : Tm (.nat :: Γ) .nat} {w t : KicsLean.N.L}
    (hx : τ.get x = .succ w) (hb : Cmp S R (.cons w τ) b t) : Cmp S R τ (.caseNat (.var x) a b) t := by
  intro hτ r ρ v hr hρ h
  rcases case_known hρ hx h with rfl | ⟨hw, -⟩ | ⟨u, w', hw, hu, d⟩
  · exact ⟨r, hr, AgreeOn.refl R r, .bot⟩
  · cases hw
  · cases hw
    have hs : Supp R w := by have := suppEnv_get hτ x; rw [hx] at this; cases this with | succ h => exact h
    exact hb ⟨hs, hτ⟩ r _ v hr (Env.Le.cons hu hρ) d

theorem CmpF.knownZero {x : Var Γ .nat} {a : Tm Γ .nat} {b : Tm (.nat :: Γ) .nat}
    {T : Nat → KicsLean.N.L} (hx : τ.get x = .zero) (ha : CmpF S R τ a T) :
    CmpF S R τ (.caseNat (.var x) a b) T := by
  intro hτ r ρ v hr hρ h
  rcases case_known hρ hx h with rfl | ⟨-, d⟩ | ⟨u, w, hw, -⟩
  · exact ⟨0, r, hr, AgreeOn.refl R r, .bot⟩
  · exact ha hτ r ρ v hr hρ d
  · cases hw

theorem CmpF.knownSucc {x : Var Γ .nat} {a : Tm Γ .nat} {b : Tm (.nat :: Γ) .nat} {w : KicsLean.N.L}
    {T : Nat → KicsLean.N.L} (hx : τ.get x = .succ w) (hb : CmpF S R (.cons w τ) b T) :
    CmpF S R τ (.caseNat (.var x) a b) T := by
  intro hτ r ρ v hr hρ h
  rcases case_known hρ hx h with rfl | ⟨hw, -⟩ | ⟨u, w', hw, hu, d⟩
  · exact ⟨0, r, hr, AgreeOn.refl R r, .bot⟩
  · cases hw
  · cases hw
    have hs : Supp R w := by have := suppEnv_get hτ x; rw [hx] at this; cases this with | succ h => exact h
    exact hb ⟨hs, hτ⟩ r _ v hr (Env.Le.cons hu hρ) d

/-! ### A branch paired at the two known predecessors is paired at every one -/

theorem Snd.split {σ : Valuation} (hσ : Coherent σ) {ρ : Env Γ} {f : Tm (.nat :: Γ) .nat}
    {ta : KicsLean.N.L} {tb : KicsLean.N.L → KicsLean.N.L}
    (ha : Snd σ (.cons (pval σ .zero) ρ) f ta) (hb : ∀ w, Snd σ (.cons (pval σ (.succ w)) ρ) f (tb w))
    (n : Nat) (p : KicsLean.N.L) : Snd σ (.cons (pval σ p) ρ) f (caseL n ta tb p) := by
  unfold Snd at ha hb ⊢
  rcases pval_caseL hσ ta tb p n with h | ⟨h₁, h₂⟩ | ⟨w, h₁, h₂⟩
  · rw [h]; exact .bot
  · rw [h₂, h₁]; exact ha
  · rw [h₂, h₁]; exact hb w

/-- What a derivation of a branch that inspects the predecessor says of it. -/
theorem split_case {σ : Valuation} (hσ : Coherent σ) {ρ : Env Γ} {f : Tm (.nat :: Γ) .nat}
    {u v : Val .nat} {p : KicsLean.N.L} (hd : Needs .here f) (hu : u ⊑ pval σ p)
    (h : Derives (.cons u ρ) f v) :
    v = .bot ∨ (csel σ p = some none ∧ u ⊑ pval σ .zero) ∨
      ∃ w, csel σ p = some (some w) ∧ u ⊑ pval σ (.succ w) := by
  rcases hp : pval σ p with _ | _ | w
  · rw [hp] at hu; cases hu; exact .inl (hd _ v rfl h)
  · exact .inr (.inl ⟨csel_of_pval_zero σ hp, by rw [hp] at hu; exact hu⟩)
  · obtain ⟨q, hq, e⟩ := csel_of_pval_succ hσ hp
    refine .inr (.inr ⟨q, hq, ?_⟩)
    show u ⊑ .succ (pval σ q); rw [e, ← hp]; exact hu

theorem Cmp.split {f : Tm (.nat :: Γ) .nat} {n : Nat} {ta : KicsLean.N.L}
    {tb : KicsLean.N.L → KicsLean.N.L} (hd : Needs .here f) (ha : Cmp S R (.cons .zero τ) f ta)
    (hb : ∀ w, Cmp S R (.cons (.succ w) τ) f (tb w)) (p : KicsLean.N.L) :
    Cmp S R (.cons p τ) f (caseL (n + 1) ta tb p) := by
  intro hτ r ρ v hr hρ h
  cases ρ with
  | cons u ρ =>
    have hρ' : Env.Le ρ (envOf (val r) τ) := fun _ x => hρ _ (.there x)
    rcases split_case (AtomPaired.coherent_val r) hd (hρ _ .here) h with rfl | ⟨hsel, hu⟩ | ⟨w, hsel, hu⟩
    · exact ⟨r, hr, AgreeOn.refl R r, .bot⟩
    · obtain ⟨r', hr', hag, hle⟩ := ha ⟨.zero, hτ.2⟩ r _ v hr (Env.Le.cons hu hρ') h
      rw [csel_agree hag hτ.1] at hsel
      exact ⟨r', hr', hag, by rw [caseL_sel_zero _ n _ _ hsel]; exact hle⟩
    · obtain ⟨r', hr', hag, hle⟩ := hb w ⟨.succ (hτ.1.csel hsel), hτ.2⟩ r _ v hr (Env.Le.cons hu hρ') h
      rw [csel_agree hag hτ.1] at hsel
      exact ⟨r', hr', hag, by rw [caseL_sel_succ _ n _ _ hsel]; exact hle⟩

theorem CmpF.split {f : Tm (.nat :: Γ) .nat} {TA : Nat → KicsLean.N.L}
    {TB : Nat → KicsLean.N.L → KicsLean.N.L} (hd : Needs .here f) (ha : CmpF S R (.cons .zero τ) f TA)
    (ham : Refines TA) (hb : ∀ w, CmpF S R (.cons (.succ w) τ) f fun j => TB j w)
    (hbm : BodyMono TB) (p : KicsLean.N.L) :
    CmpF S R (.cons p τ) f fun j => caseL j (TA j) (TB j) p := by
  intro hτ r ρ v hr hρ h
  cases ρ with
  | cons u ρ =>
    have hρ' : Env.Le ρ (envOf (val r) τ) := fun _ x => hρ _ (.there x)
    rcases split_case (AtomPaired.coherent_val r) hd (hρ _ .here) h with rfl | ⟨hsel, hu⟩ | ⟨w, hsel, hu⟩
    · exact ⟨0, r, hr, AgreeOn.refl R r, .bot⟩
    · obtain ⟨j, r', hr', hag, hle⟩ := ha ⟨.zero, hτ.2⟩ r _ v hr (Env.Le.cons hu hρ') h
      rw [csel_agree hag hτ.1] at hsel
      refine ⟨j + 1, r', hr', hag, ?_⟩
      show v ⊑ pval (val r') (caseL (j + 1) (TA (j + 1)) (TB (j + 1)) p)
      rw [caseL_sel_zero _ j _ _ hsel]
      exact hle.trans (pval_mono _ (ham (Nat.le_succ j)))
    · obtain ⟨j, r', hr', hag, hle⟩ := hb w ⟨.succ (hτ.1.csel hsel), hτ.2⟩ r _ v hr (Env.Le.cons hu hρ') h
      rw [csel_agree hag hτ.1] at hsel
      refine ⟨j + 1, r', hr', hag, ?_⟩
      show v ⊑ pval (val r') (caseL (j + 1) (TA (j + 1)) (TB (j + 1)) p)
      rw [caseL_sel_succ _ j _ _ hsel]
      exact hle.trans (pval_mono _ (hbm (Nat.le_succ j) (Approx.refl _)))

/-! ### The reference form: selection, refinement, supports, atoms -/

/-- **`caseV` is jointly monotone** in its fuel, zero branch, successor branch and scrutinee. -/
theorem caseV_mono_all {z z' : KicsLean.N.L} {F F' : Nat → KicsLean.N.L → KicsLean.N.L}
    (hz : Approx z z')
    (hf : ∀ {j k : Nat} {p p' : KicsLean.N.L}, j ≤ k → Approx p p' → Approx (F j p) (F' k p')) :
    ∀ {n m : Nat}, n ≤ m → ∀ {x x' : KicsLean.N.L}, Approx x x' →
      Approx (caseV n z F x) (caseV m z' F' x')
  | 0, 0, h, _, _, hx => caseG_mono_all (fun _ => .cut _) hz (hf h) hx
  | 0, _ + 1, h, _, _, hx => caseG_mono_all (fun _ => .cut _) hz (hf h) hx
  | _ + 1, 0, h, _, _, _ => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, h, _, _, hx =>
    caseG_mono_all (fun hy => caseV_mono_all hz hf (Nat.le_of_succ_le_succ h) hy) hz (hf h) hx

theorem Supp.caseV {tz : KicsLean.N.L} {F : Nat → KicsLean.N.L → KicsLean.N.L}
    (hz : Supp R tz) (hf : ∀ m p, Supp R p → Supp R (F m p)) :
    ∀ (n : Nat) {t : KicsLean.N.L}, Supp R t → Supp R (caseV n tz F t)
  | 0, _, h => Supp.caseG (fun _ _ => .cut) hz (hf 0) h
  | n + 1, _, h => Supp.caseG (fun _ hx => Supp.caseV hz hf n hx) hz (hf (n + 1)) h

theorem caseV_noAtom {tz : KicsLean.N.L} {F : Nat → KicsLean.N.L → KicsLean.N.L}
    (hz : NoAtom tz) (hf : ∀ m p, NoAtom p → NoAtom (F m p)) :
    ∀ (n : Nat) {t : KicsLean.N.L}, NoAtom t → NoAtom (caseV n tz F t)
  | 0, _, h => NoAtomRules.caseG_noAtom (fun _ _ => .cut) hz (hf 0) h
  | n + 1, _, h => NoAtomRules.caseG_noAtom (fun _ hx => caseV_noAtom hz hf n hx) hz (hf (n + 1)) h

/-- **The value of the matcher of three at a valuation** (H2, the program's side): `⊥`, or the value
of the alternative its scrutinee's value selects (`select`). -/
theorem pval_caseThree {σ : Valuation} (hσ : Coherent σ) (z a : KicsLean.N.L)
    (b : KicsLean.N.L → KicsLean.N.L) (n : Nat) (t : KicsLean.N.L) :
    pval σ (caseV (n + 2) z (fun m => caseL m a b) t) = .bot ∨
    (select (pval σ t) = some .zero ∧ pval σ (caseV (n + 2) z (fun m => caseL m a b) t) = pval σ z) ∨
    (select (pval σ t) = some .one ∧ pval σ (caseV (n + 2) z (fun m => caseL m a b) t) = pval σ a) ∨
    ∃ w, select (pval σ t) = some (.more (pval σ w)) ∧
      pval σ (caseV (n + 2) z (fun m => caseL m a b) t) = pval σ (b w) := by
  rw [caseV_nested]
  rcases pval_caseL hσ z (caseL (n + 1) a b) t (n + 1) with h | ⟨h₁, h₂⟩ | ⟨p, h₁, h₂⟩
  · exact .inl h
  · exact .inr (.inl ⟨by rw [h₁]; rfl, h₂⟩)
  · rw [h₂, h₁]
    rcases pval_caseL hσ a b p (n + 1) with h | ⟨h₁, h₂⟩ | ⟨w, h₁, h₂⟩
    · exact .inl h
    · exact .inr (.inr (.inl ⟨by rw [h₁]; rfl, h₂⟩))
    · exact .inr (.inr (.inr ⟨w, by rw [h₁]; rfl, h₂⟩))

/-- **H2: the nested case has the compiled match's results at every number**, undefined and half-defined ones included:
it derives `v` exactly if `v` is `⊥` or the alternative selected by some value of the scrutinee
derives it. -/
theorem three_iff {ρ : Env Γ} {s z a : Tm Γ .nat} {b : Tm (.nat :: Γ) .nat} {v : Val .nat} :
    Derives ρ (.caseNat s z (.caseNat (.var .here) a.weaken (b.rename Cleap.Source.Ren.skip.lift))) v ↔
      v = .bot ∨ ∃ u, Derives ρ s u ∧ match select u with
        | none => False
        | some .zero => Derives ρ z v
        | some .one => Derives ρ a v
        | some (.more w) => Derives (.cons w ρ) b v := by
  have hb : ∀ (p w : Val .nat), Derives (.cons w (.cons p ρ)) (b.rename Cleap.Source.Ren.skip.lift) v ↔
      Derives (.cons w ρ) b v := fun p w =>
    Derives.rename_iff b ((Env.Agree.skip ρ p).lift w)
  rw [Derives.caseNat_iff]
  constructor
  · rintro (h | ⟨h, d⟩ | ⟨u, h, d⟩)
    · exact .inl h
    · exact .inr ⟨_, h, d⟩
    · rcases Derives.caseNat_iff.mp d with h' | ⟨h', d⟩ | ⟨w, h', d⟩
      · exact .inl h'
      · exact .inr ⟨.succ .nzero, h.mono (.succ (Derives.var_iff.mp h')), (Derives.weaken_iff u).mp d⟩
      · exact .inr ⟨.succ (.succ w), h.mono (.succ (Derives.var_iff.mp h')), (hb u w).mp d⟩
  · rintro (h | ⟨u, h, d⟩)
    · exact .inl h
    · match u, h, d with
      | .nzero, h, d => exact .inr (.inl ⟨h, d⟩)
      | .succ .nzero, h, d =>
        exact .inr (.inr ⟨.nzero, h, .caseNZero (.var (Le.refl _)) ((Derives.weaken_iff _).mpr d)⟩)
      | .succ (.succ w), h, d =>
        exact .inr (.inr ⟨.succ w, h, .caseSucc (.var (Le.refl _)) ((hb _ w).mpr d)⟩)

/-! ### H3: the rule -/

/-- The value of `caseV` at a coherent valuation, at any fuel. -/
theorem pval_caseV {σ : Valuation} (hσ : Coherent σ) (z : KicsLean.N.L)
    (F : Nat → KicsLean.N.L → KicsLean.N.L) :
    ∀ (n : Nat) (t : KicsLean.N.L), pval σ (caseV n z F t) = .bot ∨
      (pval σ t = .nzero ∧ pval σ (caseV n z F t) = pval σ z) ∨
      ∃ m p, pval σ t = .succ (pval σ p) ∧ pval σ (caseV n z F t) = pval σ (F m p)
  | n, .zero => .inr (.inl ⟨rfl, by cases n <;> rfl⟩)
  | n, .succ x => .inr (.inr ⟨n, x, rfl, by cases n <;> rfl⟩)
  | n, .choice i ars alts => by
    have e : caseV n z F (.choice i ars alts) =
        KicsLean.NonDet.choice i ars fun j => caseV n z F (alts j) := by cases n <;> rfl
    rw [e]
    rcases h : KicsLean.choose σ i ars with _ | q
    · exact .inl (pval_choice_none σ _ h)
    · have hs : pval σ (KicsLean.N.L.choice i ars alts) = pval σ (alts q) := pval_choice_some σ alts h
      rw [pval_choice_some σ _ h, hs]
      exact pval_caseV hσ z F n (alts q)
  | n, .fail => .inl (by cases n <;> rfl)
  | n, .cut => .inl (by cases n <;> rfl)
  | n, .guard g (.bind bs) x => by
    have e : caseV n z F (.guard g (.bind bs) x) =
        KicsLean.N.L.guard g (.bind bs) (caseV n z F x) := by cases n <;> rfl
    rw [e, pval.eq_6, pval.eq_6]
    by_cases hc : (KicsLean.Constraint.bind bs).holds σ = true
    · rw [ite_eq_left hc, ite_eq_left hc]; exact pval_caseV hσ z F n x
    · rw [ite_eq_right hc]; exact .inl rfl
  | n, .guard g (.atom a) x => by
    have e : caseV n z F (.guard g (.atom a) x) =
        KicsLean.N.L.guard g (.atom a) (caseV n z F x) := by cases n <;> rfl
    rw [e, pval.eq_7, pval.eq_7]
    by_cases hc : a.truth σ = true
    · rw [ite_eq_left hc, ite_eq_left hc]; exact pval_caseV hσ z F n x
    · rw [ite_eq_right hc]; exact .inl rfl
  | 0, .hole i => by
    refine .inl ?_
    show pval σ (KicsLean.NonDet.choice i [0, 1] _) = _
    rcases h : KicsLean.choose σ i [0, 1] with _ | _ | _ | q
    · exact pval_choice_none σ _ h
    · rw [pval_choice_some σ _ h]; rfl
    · rw [pval_choice_some σ _ h]; rfl
    · rw [pval_choice_some σ _ h]; rfl
  | n + 1, .hole i => by
    have e : caseV (n + 1) z F (.hole i) = KicsLean.NonDet.choice i [0, 1] fun
        | 0 => caseV n z F .zero
        | 1 => caseV n z F (.succ (.hole (.arg 0 i)))
        | _ => KicsLean.NonDet.fail := rfl
    rcases h : KicsLean.choose σ i [0, 1] with _ | q
    · exact .inl (by rw [e]; exact pval_choice_none σ _ h)
    · rcases choose_narrow hσ h with ⟨rfl, hz⟩ | ⟨rfl, hs⟩
      · exact .inr (.inl ⟨hz, by rw [e, pval_choice_some σ _ h]; cases n <;> rfl⟩)
      · exact .inr (.inr ⟨n, .hole (.arg 0 i), hs, by rw [e, pval_choice_some σ _ h]; cases n <;> rfl⟩)

/-- **H3, soundness.** -/
theorem Snd.caseThree {σ : Valuation} (hσ : Coherent σ) {ρ : Env Γ} {s z : Tm Γ .nat}
    {f : Tm (.nat :: Γ) .nat} {n : Nat} {ts tz ta : KicsLean.N.L} {tb : KicsLean.N.L → KicsLean.N.L}
    (hs : Snd σ ρ s ts) (hz : Snd σ ρ z tz) (ha : Snd σ (.cons (pval σ .zero) ρ) f ta)
    (hb : ∀ w, Snd σ (.cons (pval σ (.succ w)) ρ) f (tb w)) :
    Snd σ ρ (.caseNat s z f) (caseV n tz (fun m => caseL m ta tb) ts) := by
  unfold Snd at hs hz ⊢
  rcases pval_caseV hσ tz (fun m => caseL m ta tb) n ts with h | ⟨h₁, h₂⟩ | ⟨m, p, h₁, h₂⟩
  · rw [h]; exact .bot
  · rw [h₂]; rw [h₁] at hs; exact .caseNZero hs hz
  · rw [h₂]; rw [h₁] at hs; exact .caseSucc hs (Snd.split hσ ha hb m p)

/-- **H3, completeness at one fuel**: two levels, one for the number and one for its predecessor. -/
theorem Cmp.caseThree (X : List (List Nat)) {s z : Tm Γ .nat} {f : Tm (.nat :: Γ) .nat} {n : Nat}
    {ts tz ta : KicsLean.N.L} {tb : KicsLean.N.L → KicsLean.N.L} (hs : Cmp S R τ s ts)
    (hts : SuppEnv R τ → Supp (X ++ R) ts) (hz : Cmp S (X ++ R) τ z tz) (hd : Needs .here f)
    (ha : Cmp S (X ++ R) (.cons .zero τ) f ta) (hb : ∀ w, Cmp S (X ++ R) (.cons (.succ w) τ) f (tb w)) :
    Cmp S R τ (.caseNat s z f) (caseV (n + 2) tz (fun m => caseL m ta tb) ts) := by
  rw [caseV_nested]
  exact PairGenRules.Cmp.caseC X hs hts hz (Cmp.split hd ha hb)

/-- A family that a later member of another covers. -/
theorem CmpF.cover {e : Tm Γ .nat} {T T' : Nat → KicsLean.N.L} (h : CmpF S R τ e T)
    (hT : ∀ k, ∃ k', Approx (T k) (T' k')) : CmpF S R τ e T' := by
  intro hτ r ρ v hr hρ d
  obtain ⟨k, r', hr', ha, hle⟩ := h hτ r ρ v hr hρ d
  obtain ⟨k', hk⟩ := hT k
  exact ⟨k', r', hr', ha, hle.trans (pval_mono _ hk)⟩

/-- **H3, completeness with fuel.** -/
theorem CmpF.caseThree (X : List (List Nat)) {s z : Tm Γ .nat} {f : Tm (.nat :: Γ) .nat}
    {TS TZ TA : Nat → KicsLean.N.L} {TB : Nat → KicsLean.N.L → KicsLean.N.L} (hs : CmpF S R τ s TS)
    (hsm : Refines TS) (hts : SuppEnv R τ → ∀ i, Supp (X ++ R) (TS i)) (hz : CmpF S (X ++ R) τ z TZ)
    (hzm : Refines TZ) (hd : Needs .here f) (ha : CmpF S (X ++ R) (.cons .zero τ) f TA)
    (ham : Refines TA) (hb : ∀ w, CmpF S (X ++ R) (.cons (.succ w) τ) f fun j => TB j w)
    (hbm : BodyMono TB) :
    CmpF S R τ (.caseNat s z f) fun k => caseV k (TZ k) (fun m => caseL m (TA k) (TB k)) (TS k) := by
  refine CmpF.cover (CmpF.caseRec (TF := fun j p => caseL j (TA j) (TB j) p) X hs hsm hts hz hzm
    (CmpF.split hd ha ham hb hbm) fun h hx => caseL_mono_all (ham h) (hbm h) h hx) fun k => ⟨k + 2, ?_⟩
  have h₂ : k ≤ k + 2 := Nat.le_add_right k 2
  have h₁ : k ≤ k + 1 := Nat.le_succ k
  show Approx (caseL k (TZ k) (fun p => caseL k (TA k) (TB k) p) (TS k)) (caseV (k + 2) (TZ (k + 2)) _ _)
  rw [caseV_nested]
  exact caseL_mono_all (hzm h₂) (fun hp => caseL_mono_all (ham h₂) (hbm h₂) h₁ hp) h₁ (hsm h₂)

end Cleap.Bridge.A7Rules
