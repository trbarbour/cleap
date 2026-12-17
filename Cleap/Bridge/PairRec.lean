import Cleap.Bridge.PairCompleteF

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
    · exact .inr (.inl ⟨hz, by rw [e, pval_choice_some σ _ h]⟩)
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
        · rw [if_pos hb, if_pos hb]; exact ih
        · rw [if_neg hb, if_neg hb]; exact .bot
      | atom a =>
        show Iter ρ z f (pval σ (.guard g (.atom a) x)) (pval σ (.guard g (.atom a) _))
        simp only [pval]
        by_cases hb : a.truth σ
        · rw [if_pos hb, if_pos hb]; exact ih
        · rw [if_neg hb, if_neg hb]; exact .bot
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
        · rw [if_pos hb, if_pos hb]; exact ih
        · rw [if_neg hb, if_neg hb]; exact .bot
      | atom a =>
        show Iter ρ z f (pval σ (.guard g (.atom a) x)) (pval σ (.guard g (.atom a) _))
        simp only [pval]
        by_cases hb : a.truth σ
        · rw [if_pos hb, if_pos hb]; exact ih
        · rw [if_neg hb, if_neg hb]; exact .bot
    | cut => exact .bot

/-- **V3, soundness of recursion.** -/
theorem Snd.recNat {σ : Valuation} (hσ : Coherent σ) {ρ : Env Γ} {s z : Tm Γ .nat}
    {f : Tm (.nat :: .nat :: Γ) .nat} {ts : KicsLean.N.L} {tz : Nat → KicsLean.N.L}
    {st : Nat → KicsLean.N.L → KicsLean.N.L → KicsLean.N.L} (n : Nat)
    (hs : Snd σ ρ s ts) (hz : ∀ n, Snd σ ρ z (tz n))
    (hf : ∀ n p r, Snd σ (.cons (pval σ r) (.cons (pval σ p) ρ)) f (st n p r)) :
    Snd σ ρ (.recNat s z f) (recL tz st n ts) :=
  Derives.recNat_iff.mpr ⟨_, hs, iter_recL hσ hz hf n ts⟩

/-- info: 'Cleap.Bridge.PairRec.Snd.recNat' depends on axioms: [propext] -/
#guard_msgs in #print axioms Snd.recNat

end PairRec

end Cleap.Bridge
