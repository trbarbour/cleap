import Cleap.Bridge.PairComplete
library_module bridge

/-!
# Cleap.Bridge.PairCompleteF: completeness with fuel chosen per derivation (step V2.1)

doc/TASK-V2.md, F1–F3. `Cmp` (step N4b) relates a source term to one target term, so
`paired_of` needs completeness at one fuel. A recursive definition's target is a family indexed
by fuel, and the fuel a derivation needs grows with its scrutinee's value (D38). This module
adds, beside `Cmp` and `paired_of` and without changing them:

* **F2, `pval_mono`.** `pval` is monotone in the approximation order of terms, so a family that
  refines with fuel (`Refines T`) has monotone `pval`, and two premises at different fuels
  combine at the larger.
* **F1, `CmpF`.** For every source derivation, a fuel `n` and a well-typed root assignment under
  which the derived value is below `pval` of `T n`; the fuel is chosen after the derivation.
* **V1, `Cmp.toF`.** `Cmp` at one fuel gives `CmpF` (for any family through that fuel);
  `CmpF.mono` moves a `CmpF` result to every larger fuel of a refining family.
* **F3, V2, `paired_ofF`.** Soundness at every fuel and `CmpF` give `SourceLevelA`; the eight
  pairings of step N4 follow from it unchanged (`AtomPairedGen`, re-derived in
  `Cleap.Bridge.AtomPairedGenF`).

F4: `pval` reads cut and failure alike as `⊥`; nothing here is about exhaustion.
-/

namespace Cleap.Bridge

namespace PairCompleteF

open Cleap.Source (Val Total Tm Derives Env Var Ctx Obs Le)
open KicsLean (Valuation Coherent GTerm)
open Cleap.Std (val)
open KicsLean (num)
open PVal PairSound PairComplete

/-! ## F2: `pval` is monotone in the term order -/

/-- **F2.** A refinement of a term has a larger approximate value, under every valuation. -/
theorem pval_mono (σ : Valuation) {t t' : KicsLean.N.L} (h : KicsLean.N.L.Approx t t') :
    pval σ t ⊑ pval σ t' := by
  induction h with
  | cut => exact .bot
  | zero => exact .nzero
  | succ _ ih => exact .succ ih
  | @choice i ars alts alts' _ ih =>
    simp only [pval]
    cases KicsLean.choose σ i ars with
    | none => exact .bot
    | some k => exact ih k
  | fail => exact .bot
  | hole => exact Le.refl _
  | @guard g c x x' _ ih =>
    cases c with
    | bind bs =>
      simp only [pval]
      by_cases hb : (KicsLean.Constraint.bind bs).holds σ
      · rw [ite_eq_left hb, ite_eq_left hb]; exact ih
      · rw [ite_eq_right hb, ite_eq_right hb]; exact .bot
    | atom a =>
      simp only [pval]
      by_cases hb : a.truth σ
      · rw [ite_eq_left hb, ite_eq_left hb]; exact ih
      · rw [ite_eq_right hb, ite_eq_right hb]; exact .bot

/-- A family of terms that refines with fuel. -/
def Refines (T : Nat → KicsLean.N.L) : Prop := ∀ {n m : Nat}, n ≤ m → KicsLean.N.L.Approx (T n) (T m)

/-- The family of an iterating program's runs at the root supply refines. -/
theorem Refines.of_iterates {P : KicsLean.Program KicsLean.N.L}
    (h : KicsLean.Capability.Iterates P) : Refines fun n => P n KicsLean.Supply.root :=
  fun hnm => h _ hnm

/-! ## F1: completeness with fuel chosen after the derivation -/

/-- **F1, `CmpF`.** If the bound terms read only `R`, then from every well-typed root assignment `r`
whose environment covers the source environment, every value `e` derives is covered by `T n`,
for some fuel `n` chosen after the derivation, under some well-typed `r'` that agrees with `r` on
`R`. -/
def CmpF {Γ : Ctx} (S : KicsLean.TypingCtx) (R : List (List Nat)) (τ : TEnv Γ) (e : Tm Γ .nat)
    (T : Nat → KicsLean.N.L) : Prop :=
  SuppEnv R τ → ∀ (r : List Nat → GTerm) (ρ : Env Γ) (v : Val .nat), RootsOK S r →
    Env.Le ρ (envOf (val r) τ) → Derives ρ e v →
      ∃ n r', RootsOK S r' ∧ AgreeOn R r r' ∧ v ⊑ pval (val r') (T n)

variable {Γ : Ctx} {S : KicsLean.TypingCtx} {R : List (List Nat)} {τ : TEnv Γ}

/-- **V1.** `Cmp` at one fuel gives `CmpF`. -/
theorem Cmp.toF {e : Tm Γ .nat} {T : Nat → KicsLean.N.L} {n : Nat} (h : Cmp S R τ e (T n)) :
    CmpF S R τ e T := fun hτ r ρ v hr hρ hd => by
  obtain ⟨r', hr', ha, hle⟩ := h hτ r ρ v hr hρ hd
  exact ⟨n, r', hr', ha, hle⟩

/-- **V1, with refinement.** A `CmpF` result holds at every larger fuel of a refining family:
the form two premises at different fuels combine in (F2). -/
theorem CmpF.mono {e : Tm Γ .nat} {T : Nat → KicsLean.N.L} (hT : Refines T) (h : CmpF S R τ e T) :
    SuppEnv R τ → ∀ (r : List Nat → GTerm) (ρ : Env Γ) (v : Val .nat), RootsOK S r →
      Env.Le ρ (envOf (val r) τ) → Derives ρ e v →
        ∃ n r', RootsOK S r' ∧ AgreeOn R r r' ∧ ∀ m, n ≤ m → v ⊑ pval (val r') (T m) :=
  fun hτ r ρ v hr hρ hd => by
    obtain ⟨n, r', hr', ha, hle⟩ := h hτ r ρ v hr hρ hd
    exact ⟨n, r', hr', ha, fun _ hm => Le.trans hle (pval_mono _ (hT hm))⟩

/-! ## F3: the top theorem -/

/-- **`answersA_completeF`.** If the program's runs are `CmpF`-related to `e` from the empty
environment, every observation is a joint answer. -/
theorem answersA_completeF {S : KicsLean.TypingCtx} {e : Tm [] .nat}
    {P : KicsLean.Program KicsLean.N.L} (hc : CmpF S [] .nil e fun n => P n KicsLean.Supply.root)
    (hS : NatOnly S) {b : Nat} (h : Obs e (Val.ofNat b)) : KicsLean.answersA S P b := by
  obtain ⟨n, r', hr', -, hle⟩ := hc trivial (fun _ => num 0) .nil _ (rootsOK_zero hS)
    (fun _ x => nomatch x) h.2
  exact ⟨n, val r', AtomPaired.coherent_val r', wellTyped_val hr',
    (pval_iff _ _ b).mpr ((Total.ofNat b).le_eq hle).symm⟩

/-- **F3, `paired_ofF`.** Soundness at every fuel and `CmpF` give the pairing. -/
theorem paired_ofF {S : KicsLean.TypingCtx} {e : Tm [] .nat} {P : KicsLean.Program KicsLean.N.L}
    (hs : ∀ n σ, Coherent σ → Snd σ .nil e (P n KicsLean.Supply.root))
    (hc : CmpF S [] .nil e fun n => P n KicsLean.Supply.root) (hS : NatOnly S) :
    AtomPaired.SourceLevelA S e AtomPaired.encNat P := fun b => by
  rw [encNat_eq]
  exact ⟨answersA_completeF hc hS, answersA_sound hs S⟩

/-- **V2.** `paired_of` is the special case of one fuel. -/
theorem paired_of_eq {S : KicsLean.TypingCtx} {e : Tm [] .nat} {P : KicsLean.Program KicsLean.N.L}
    (hs : ∀ n σ, Coherent σ → Snd σ .nil e (P n KicsLean.Supply.root)) {n : Nat}
    (hc : Cmp S [] .nil e (P n KicsLean.Supply.root)) (hS : NatOnly S) :
    AtomPaired.SourceLevelA S e AtomPaired.encNat P :=
  paired_ofF hs (Cmp.toF (T := fun n => P n KicsLean.Supply.root) hc) hS

/-! ## Pins -/

/-- info: 'Cleap.Bridge.PairCompleteF.pval_mono' does not depend on any axioms -/
#guard_msgs in #print axioms pval_mono
/-- info: 'Cleap.Bridge.PairCompleteF.paired_ofF' depends on axioms: [propext] -/
#guard_msgs in #print axioms paired_ofF

end PairCompleteF

end Cleap.Bridge
