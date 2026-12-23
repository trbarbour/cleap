import Cleap.Bridge.PVal
import Cleap.Bridge.Faithful
import Cleap.Category
library_module bridge

/-!
# Cleap.Bridge.PairSound: soundness of atom pairings, one lemma per former (step N4a)

doc/reports/REPORT-N4.md, Fable's design. `Snd σ ρ e t` says that the source term `e` derives,
under `ρ`, the approximate value of the reference term `t` under `σ` (`PVal.pval`). Each lemma below
is one rule, for one former of the fragment, so the soundness of a concrete program is assembled
from the rules, with no computation of its meaning:

| Source former | Target term | Rule |
| --- | --- | --- |
| a variable | the term it is bound to | `Snd.var` |
| `free` | anything | `Snd.free` |
| `nzero`, `succ`, `failed` | `zero`, `succ`, `fail` | `Snd.nzero`, `Snd.succ`, `Snd.failed` |
| `let_` | the bound term, inlined | `Snd.let_` |
| `choice` | `choice2` | `Snd.choice` |
| `guard c e` | `ensure.L n b t`, `b` hole-free | `Snd.guard` (with `SndB`) |
| `atom` over variables | `linAtom` over their terms | `SndB.atom` |
| `caseNat` | `caseL` (the generated matcher, by its `toRef` lemma) | `Snd.case` |

Sharing needs no hypothesis: an environment entry is `pval σ t` for the one `σ`, so every
inlined copy of `t` reads the same value (call-time choice). Repeated operands are a
pairwise relation (`OpsRel`) over the two operand lists, which sum in the same order.

`answersA_sound`: a program whose every run is `Snd`-related to `e` under every coherent `σ`
has only source observations as joint answers.
-/

namespace Cleap.Bridge

namespace PairSound

open Cleap.Source (Val Total Tm Derives Env Var Ctx Rel linVal Obs Le)
open KicsLean (Valuation Coherent ID)
open PVal

variable {Γ : Ctx}

/-- **The soundness relation.** -/
def Snd (σ : Valuation) (ρ : Env Γ) (e : Tm Γ .nat) (t : KicsLean.N.L) : Prop :=
  Derives ρ e (pval σ t)

/-- The source relation of a runtime relation. -/
def relOf : Rel → KicsLean.LinRel
  | .le => .le
  | .eq => .eq

theorem test_relOf : ∀ (r : Rel) (s : Int), r.test s = KicsLean.LinAtom.relHolds (relOf r) s
  | .le, _ => rfl
  | .eq, _ => rfl

theorem Snd.bot {σ : Valuation} {ρ : Env Γ} {e : Tm Γ .nat} {t : KicsLean.N.L}
    (h : pval σ t = .bot) : Snd σ ρ e t := by
  unfold Snd; rw [h]; exact Derives.bot

theorem Snd.var {σ : Valuation} {ρ : Env Γ} {x : Var Γ .nat} {t : KicsLean.N.L}
    (h : ρ.get x = pval σ t) : Snd σ ρ (.var x) t :=
  Derives.var (by rw [h]; exact Le.refl _)

theorem Snd.free {σ : Valuation} {ρ : Env Γ} {t : KicsLean.N.L} : Snd σ ρ .free t := Derives.free

theorem Snd.nzero {σ : Valuation} {ρ : Env Γ} : Snd σ ρ .nzero .zero := Derives.nzero

theorem Snd.succ {σ : Valuation} {ρ : Env Γ} {e : Tm Γ .nat} {t : KicsLean.N.L}
    (h : Snd σ ρ e t) : Snd σ ρ (.succ e) (.succ t) := Derives.succ h

theorem Snd.failed {σ : Valuation} {ρ : Env Γ} : Snd σ ρ .failed .fail := Derives.bot

theorem Snd.let_ {σ : Valuation} {ρ : Env Γ} {e₁ : Tm Γ .nat} {e₂ : Tm (.nat :: Γ) .nat}
    {t₁ t₂ : KicsLean.N.L} (h₁ : Snd σ ρ e₁ t₁) (h₂ : Snd σ (.cons (pval σ t₁) ρ) e₂ t₂) :
    Snd σ ρ (.let_ e₁ e₂) t₂ :=
  Derives.let_ h₁ h₂

theorem Snd.choice {σ : Valuation} {ρ : Env Γ} {e₁ e₂ : Tm Γ .nat} {i : ID}
    {a b : Unit → KicsLean.N.L} (h₁ : Snd σ ρ e₁ (a ())) (h₂ : Snd σ ρ e₂ (b ())) :
    Snd σ ρ (.choice e₁ e₂) (Cleap.choice2 i a b) := by
  unfold Snd
  rcases pval_choice2 σ i a b with h | h | h <;> rw [h]
  · exact .choiceL h₁
  · exact .choiceR h₂
  · exact .bot

theorem Snd.guard {σ : Valuation} {ρ : Env Γ} {c : Tm Γ .bit} {e : Tm Γ .nat} {n : Nat}
    {b : KicsLean.Bool.L} {t : KicsLean.N.L} (hb : KicsLean.Bool.L.HoleFree b)
    (hc : btrue σ b = true → Derives ρ c .one) (he : Snd σ ρ e t) :
    Snd σ ρ (.guard c e) (KicsLean.ensure.L n b t) := by
  unfold Snd
  rw [pval_ensureL σ n t hb]
  by_cases h : btrue σ b = true
  · rw [ite_eq_left h]; exact .guard (hc h) he
  · rw [ite_eq_right h]; exact .bot

/-! ## Atoms -/

theorem num?_ofNat : ∀ n : Nat, (Val.ofNat n).num? = some n
  | 0 => rfl
  | n + 1 => by show Option.map (· + 1) _ = _; rw [num?_ofNat n]; rfl

/-- A number that reads as `n` is the numeral of `n`. -/
-- By induction on the number, not by recursion on the value: recursion on `Val .nat` compiles
-- through well-founded recursion, which the audit of generated proofs rejects (step E3, C7).
theorem eq_ofNat_of_num? : ∀ {u : Val .nat} {n : Nat}, u.num? = some n → u = Val.ofNat n := by
  intro u n h
  induction n generalizing u with
  | zero =>
    cases u with
    | bot => cases h
    | nzero => rfl
    | succ v =>
      have h' : Option.map (· + 1) v.num? = some 0 := h
      cases hv : v.num? <;> rw [hv] at h' <;> cases h'
  | succ m ih =>
    cases u with
    | bot => cases h
    | nzero => cases h
    | succ v =>
      have h' : Option.map (· + 1) v.num? = some (m + 1) := h
      cases hv : v.num? with
      | none => rw [hv] at h'; cases h'
      | some k =>
        rw [hv] at h'; cases h'
        rw [ih hv]; rfl

/-- The source reading of a approximate value is the joint semantics of its term. -/
theorem num?_pval (σ : Valuation) (t : KicsLean.N.L) :
    (pval σ t).num? = match KicsLean.N.L.semA σ t with
      | .value n => some n
      | _ => none := by
  cases h : KicsLean.N.L.semA σ t with
  | value n => rw [(pval_iff σ t n).mp h]; exact num?_ofNat n
  | fail =>
    cases hn : (pval σ t).num? with
    | none => rfl
    | some m => have := (pval_iff σ t m).mpr (eq_ofNat_of_num? hn); rw [h] at this; cases this
  | cut =>
    cases hn : (pval σ t).num? with
    | none => rfl
    | some m => have := (pval_iff σ t m).mpr (eq_ofNat_of_num? hn); rw [h] at this; cases this

/-- An operand of the source atom and one of the runtime's: the same coefficient, and the
variable bound to the operand's approximate value. -/
def OpRel (σ : Valuation) (ρ : Env Γ) (p : Int × Var Γ .nat) (q : Int × KicsLean.N.L) : Prop :=
  p.1 = q.1 ∧ ρ.get p.2 = pval σ q.2

/-- The two operand lists, pairwise related. -/
inductive OpsRel (σ : Valuation) (ρ : Env Γ) :
    List (Int × Var Γ .nat) → List (Int × KicsLean.N.L) → Prop
  | nil : OpsRel σ ρ [] []
  | cons {p : Int × Var Γ .nat} {q : Int × KicsLean.N.L} {ts ops} :
      OpRel σ ρ p q → OpsRel σ ρ ts ops → OpsRel σ ρ (p :: ts) (q :: ops)

/-- The two operand lists sum to the same value. -/
theorem linVal_opsVal {σ : Valuation} {ρ : Env Γ} :
    ∀ {ts : List (Int × Var Γ .nat)} {ops : List (Int × KicsLean.N.L)},
      OpsRel σ ρ ts ops → linVal ρ ts = KicsLean.opsVal σ ops
  | [], [], .nil => rfl
  | (c, x) :: ts, (c', a) :: ops, .cons ⟨hc, hx⟩ h => by
    have ih := linVal_opsVal h
    have hn := num?_pval σ a
    simp only at hc hx
    subst hc
    show (match (ρ.get x).num?, linVal ρ ts with
      | some n, some s => some (c * n + s)
      | _, _ => none) = (match KicsLean.N.L.semA σ a, KicsLean.opsVal σ ops with
      | .value n, some v => some (c * n + v)
      | _, _ => none)
    rw [hx, hn, ih]
    cases KicsLean.N.L.semA σ a <;> cases KicsLean.opsVal σ ops <;> rfl

/-- **The atom rule.** A true runtime atom over operands related to the source variables
makes the source atom succeed. -/
theorem SndB.atom {σ : Valuation} {ρ : Env Γ} {rel : Rel} {ts : List (Int × Var Γ .nat)}
    {k : Int} {s : KicsLean.Supply} {ops : List (Int × KicsLean.N.L)}
    (h : OpsRel σ ρ ts ops) :
    btrue σ (KicsLean.linAtom s (relOf rel) ops k) = true → Derives ρ (.atom rel ts k) .one := by
  intro hb
  obtain ⟨-, v, hv, hr⟩ := (KicsLean.linAtom_semA σ s (relOf rel) ops k true).mp
    ((btrue_iff σ _).mp hb)
  rw [← linVal_opsVal h] at hv
  exact .atom hv (by rw [test_relOf]; exact hr)

/-- `Snd.guard` with an atom. -/
theorem Snd.atom {σ : Valuation} {ρ : Env Γ} {rel : Rel} {ts : List (Int × Var Γ .nat)}
    {k : Int} {s : KicsLean.Supply} {ops : List (Int × KicsLean.N.L)} {e : Tm Γ .nat} {n : Nat}
    {t : KicsLean.N.L} (h : OpsRel σ ρ ts ops) (he : Snd σ ρ e t) :
    Snd σ ρ (.guard (.atom rel ts k) e) (KicsLean.ensure.L n (KicsLean.linAtom s (relOf rel) ops k) t) :=
  Snd.guard (KicsLean.linAtom_holeFree _ _ _ _) (SndB.atom h) he

/-! ## Case -/

/-- **The case rule**, over the reference case function. -/
theorem Snd.case {σ : Valuation} (hσ : Coherent σ) {ρ : Env Γ} {s : Tm Γ .nat}
    {z : Tm Γ .nat} {f : Tm (.nat :: Γ) .nat} {n : Nat} {ts tz : KicsLean.N.L}
    {tf : KicsLean.N.L → KicsLean.N.L} (hs : Snd σ ρ s ts) (hz : Snd σ ρ z tz)
    (hf : ∀ p, Snd σ (.cons (pval σ p) ρ) f (tf p)) :
    Snd σ ρ (.caseNat s z f) (caseL n tz tf ts) := by
  unfold Snd at hs hz hf ⊢
  rcases pval_caseL hσ tz tf ts n with h | ⟨h₁, h₂⟩ | ⟨p, h₁, h₂⟩
  · rw [h]; exact .bot
  · rw [h₂]; rw [h₁] at hs; exact .caseNZero hs hz
  · rw [h₂]; rw [h₁] at hs; exact .caseSucc hs (hf p)

/-! ## The soundness half of a pairing -/

/-- **`answersA_sound`.** If every run is `Snd`-related to `e` under every coherent `σ`, every
joint answer is an observation. -/
theorem answersA_sound {e : Tm [] .nat} {P : KicsLean.Program KicsLean.N.L}
    (hs : ∀ n σ, Coherent σ → Snd σ .nil e (P n KicsLean.Supply.root)) (S : KicsLean.TypingCtx)
    {b : Nat} (h : KicsLean.answersA S P b) : Obs e (Val.ofNat b) := by
  obtain ⟨n, σ, hσ, -, hv⟩ := h
  have hp := (pval_iff σ _ b).mp hv
  have hd := hs n σ hσ
  unfold Snd at hd
  rw [hp] at hd
  exact ⟨Total.ofNat b, hd⟩

/-! ## Pins -/

/-- info: 'Cleap.Bridge.PVal.pval_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms pval_iff

/-- info: 'Cleap.Bridge.PVal.pval_caseL' depends on axioms: [propext] -/
#guard_msgs in #print axioms pval_caseL

/-- info: 'Cleap.Bridge.PVal.pval_ensureL' does not depend on any axioms -/
#guard_msgs in #print axioms pval_ensureL

/-- info: 'Cleap.Bridge.PairSound.SndB.atom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SndB.atom

/-- info: 'Cleap.Bridge.PairSound.Snd.case' depends on axioms: [propext] -/
#guard_msgs in #print axioms Snd.case

/-- info: 'Cleap.Bridge.PairSound.answersA_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms answersA_sound

end PairSound

end Cleap.Bridge
