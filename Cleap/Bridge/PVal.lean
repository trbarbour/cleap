import KicsLean.AtomGuard
import Cleap.Source.Semantics
import Cleap.Prelude
import Cleap.Category
library_module bridge

/-!
# Cleap.Bridge.PVal: the approximate value of a reference term (step N4)

doc/reports/REPORT-N4.md, Fable's design. The joint semantics `N.L.semA σ t` gives a value
only when the whole term has one: `succ failed` has none. The source needs the approximate value
`succ ⊥`, since a source variable bound to it still matches a successor pattern. `pval σ t` is
that reading: the source value (`Cleap.Source.Val .nat`) of the reference term `t` under `σ`,
with `⊥` where `semA` fails or cuts. It is a second reading of the runtime, anchored to the
first by `pval_iff`: `semA` gives `b` exactly when `pval` gives the numeral of `b`.

* `gval g`: the approximate number of a ground term (`app 0 []` zero, `app 1 [g]` a successor).
* `pval σ t`, structural on `t`; `pval_iff`.
* `pval` of the runtime's formers the generated code uses: `choice2`, `ensure.L` over a
  hole-free condition, and the reference case function `caseL`, which mirrors the generated
  matchers (`q.M1.L`, `q.M1.G`).
-/

namespace Cleap.Bridge

namespace PVal

open Cleap.Source (Val Total)
open KicsLean (Valuation Coherent GTerm ID choose)

/-- The approximate number of a ground term: anything that is not zero or a successor is `⊥`. -/
def gval : GTerm → Val .nat
  | .app 0 [] => .nzero
  | .app 1 [g] => .succ (gval g)
  | _ => .bot

/-- **The approximate value of a reference number term** under `σ`. -/
def pval (σ : Valuation) : KicsLean.N.L → Val .nat
  | .zero => .nzero
  | .succ x => .succ (pval σ x)
  | .choice i ars alts => match choose σ i ars with
    | some k => pval σ (alts k)
    | none => .bot
  | .fail => .bot
  | .hole i => gval (σ i)
  | .guard _ (.bind bs) x => if (KicsLean.Constraint.bind bs).holds σ then pval σ x else .bot
  | .guard _ (.atom a) x => if a.truth σ then pval σ x else .bot
  | .cut => .bot

theorem bot_ne_ofNat (b : Nat) : (Val.bot : Val .nat) ≠ Val.ofNat b := by
  cases b <;> exact fun h => nomatch h

theorem map_succ_iff (o : Option Nat) (b : Nat) :
    o.map (· + 1) = some (b + 1) ↔ o = some b := by
  cases o with
  | none => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | some m =>
    constructor
    · intro h; cases h; rfl
    · intro h; cases h; rfl

theorem map_succ_ne_zero (o : Option Nat) : o.map (· + 1) ≠ some 0 := by
  cases o with
  | none => exact fun h => nomatch h
  | some m => exact fun h => nomatch h

theorem gval_iff : ∀ (g : GTerm) (b : Nat), gval g = Val.ofNat b ↔ KicsLean.N.L.decode g = some b
  | .app 0 [], 0 => ⟨fun _ => rfl, fun _ => rfl⟩
  | .app 0 [], _ + 1 => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | .app 1 [g], 0 => ⟨fun h => (nomatch h), fun h => absurd h (map_succ_ne_zero _)⟩
  | .app 1 [g], b + 1 => by
    show Val.succ (gval g) = Val.succ (Val.ofNat b) ↔ (KicsLean.N.L.decode g).map (· + 1) = _
    rw [map_succ_iff, ← gval_iff g b]
    exact ⟨Val.succ.inj, congrArg Val.succ⟩
  | .app 0 (_ :: _), b => ⟨fun h => absurd h (bot_ne_ofNat b), fun h => (nomatch h)⟩
  | .app 1 [], b => ⟨fun h => absurd h (bot_ne_ofNat b), fun h => (nomatch h)⟩
  | .app 1 (_ :: _ :: _), b => ⟨fun h => absurd h (bot_ne_ofNat b), fun h => (nomatch h)⟩
  | .app (_ + 2) _, b => ⟨fun h => absurd h (bot_ne_ofNat b), fun h => (nomatch h)⟩

/-- A successor value is the numeral of `b` exactly when `b` is a successor of the numeral of
its predecessor. -/
theorem succ_ofNat_iff (u : Val .nat) (b : Nat) :
    Val.succ u = Val.ofNat b ↔ ∃ m, b = m + 1 ∧ u = Val.ofNat m := by
  cases b with
  | zero => exact ⟨fun h => (nomatch h), fun ⟨_, h, _⟩ => (nomatch h)⟩
  | succ b =>
    constructor
    · intro h; exact ⟨b, rfl, Val.succ.inj h⟩
    · rintro ⟨m, hm, rfl⟩; cases hm; rfl

/-- **`pval_iff`.** `semA` gives `b` exactly when `pval` gives the numeral of `b`. -/
theorem pval_iff (σ : Valuation) :
    ∀ (t : KicsLean.N.L) (b : Nat), KicsLean.N.L.semA σ t = .value b ↔ pval σ t = Val.ofNat b
  | .zero, 0 => ⟨fun _ => rfl, fun _ => rfl⟩
  | .zero, _ + 1 => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | .succ x, b => by
    have ih := pval_iff σ x
    simp only [KicsLean.N.L.semA, pval, succ_ofNat_iff]
    cases hx : KicsLean.N.L.semA σ x with
    | value n =>
      constructor
      · intro h; cases h; exact ⟨n, rfl, (ih n).mp hx⟩
      · rintro ⟨m, rfl, hm⟩
        have := (ih m).mpr hm
        rw [hx] at this; cases this; rfl
    | fail =>
      constructor
      · intro h; cases h
      · rintro ⟨m, _, hm⟩
        have := (ih m).mpr hm
        rw [hx] at this; cases this
    | cut =>
      constructor
      · intro h; cases h
      · rintro ⟨m, _, hm⟩
        have := (ih m).mpr hm
        rw [hx] at this; cases this
  | .choice i ars alts, b => by
    simp only [KicsLean.N.L.semA, pval]
    cases choose σ i ars with
    | some k => exact pval_iff σ (alts k) b
    | none => exact ⟨fun h => (nomatch h), fun h => absurd h (bot_ne_ofNat b)⟩
  | .fail, b => ⟨fun h => (nomatch h), fun h => absurd h (bot_ne_ofNat b)⟩
  | .hole i, b => by
    show KicsLean.Sem.ofOption (KicsLean.N.L.decode (σ i)) = _ ↔ gval (σ i) = _
    rw [gval_iff]
    cases KicsLean.N.L.decode (σ i) with
    | none => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
    | some m =>
      constructor
      · intro h; cases h; rfl
      · intro h; cases h; rfl
  | .guard _ (.bind bs) x, b => by
    simp only [KicsLean.N.L.semA, pval]
    split
    · exact pval_iff σ x b
    · exact ⟨fun h => (nomatch h), fun h => absurd h (bot_ne_ofNat b)⟩
  | .guard _ (.atom a) x, b => by
    simp only [KicsLean.N.L.semA, pval]
    split
    · exact pval_iff σ x b
    · exact ⟨fun h => (nomatch h), fun h => absurd h (bot_ne_ofNat b)⟩
  | .cut, b => ⟨fun h => (nomatch h), fun h => absurd h (bot_ne_ofNat b)⟩

/-! ## The formers the generated code uses -/

/-- The truth of a condition under the joint semantics. -/
def btrue (σ : Valuation) (b : KicsLean.Bool.L) : Bool :=
  match KicsLean.Bool.L.semA σ b with
  | .value true => true
  | _ => false

theorem btrue_iff (σ : Valuation) (b : KicsLean.Bool.L) :
    btrue σ b = true ↔ KicsLean.Bool.L.semA σ b = .value true := by
  unfold btrue
  cases KicsLean.Bool.L.semA σ b with
  | value v =>
    cases v
    · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
  | fail => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | cut => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩

theorem pval_choice_some (σ : Valuation) {i : ID} {ars : List Nat} (alts : Nat → KicsLean.N.L)
    {k : Nat} (h : choose σ i ars = some k) :
    pval σ (KicsLean.NonDet.choice i ars alts) = pval σ (alts k) := by
  show pval σ (KicsLean.N.L.choice i ars alts) = _
  rw [pval.eq_3, h]

theorem pval_choice_none (σ : Valuation) {i : ID} {ars : List Nat} (alts : Nat → KicsLean.N.L)
    (h : choose σ i ars = none) : pval σ (KicsLean.NonDet.choice i ars alts) = .bot := by
  show pval σ (KicsLean.N.L.choice i ars alts) = _
  rw [pval.eq_3, h]

/-- A binary program choice reads one of its branches, or nothing. -/
theorem pval_choice2 (σ : Valuation) (i : ID) (a b : Unit → KicsLean.N.L) :
    pval σ (Cleap.choice2 i a b) = pval σ (a ()) ∨ pval σ (Cleap.choice2 i a b) = pval σ (b ()) ∨
      pval σ (Cleap.choice2 i a b) = .bot := by
  unfold Cleap.choice2
  rcases h : choose σ i [0, 0] with _ | _ | _ | k
  · exact .inr (.inr (pval_choice_none σ _ h))
  · exact .inl (pval_choice_some σ _ h)
  · exact .inr (.inl (pval_choice_some σ _ h))
  · rw [pval_choice_some σ _ h]; exact .inr (.inr rfl)

theorem btrue_choice (σ : Valuation) {i : ID} {ars : List Nat} (alts : Nat → KicsLean.Bool.L) :
    btrue σ (KicsLean.Bool.L.choice i ars alts) =
      match choose σ i ars with
      | some k => btrue σ (alts k)
      | none => false := by
  unfold btrue
  rw [KicsLean.Bool.L.semA.eq_3]
  cases choose σ i ars <;> rfl

theorem pval_ensureG (σ : Valuation) (x : KicsLean.N.L) (k : KicsLean.Bool.L → KicsLean.N.L)
    {b : KicsLean.Bool.L} (hb : KicsLean.Bool.L.HoleFree b) :
    pval σ (KicsLean.ensure.G x k b) = if btrue σ b then pval σ x else .bot := by
  induction hb with
  | false => rfl
  | true => rfl
  | @choice i ars alts _ ih =>
    show pval σ (KicsLean.NonDet.choice i ars _) = _
    rw [btrue_choice]
    rcases h : choose σ i ars with _ | q
    · rw [pval_choice_none σ _ h]; rfl
    · rw [pval_choice_some σ _ h]; exact ih q
  | fail => rfl
  | @guard g c x' _ ih =>
    cases c with
    | bind bs =>
      show pval σ (KicsLean.N.L.guard g (.bind bs) _) = _
      have e : btrue σ (KicsLean.Bool.L.guard g (.bind bs) x') =
          if (KicsLean.Constraint.bind bs).holds σ then btrue σ x' else false := by
        unfold btrue; rw [KicsLean.Bool.L.semA.eq_6]
        by_cases hc : (KicsLean.Constraint.bind bs).holds σ = true
        · rw [ite_eq_left hc, ite_eq_left hc]
        · rw [ite_eq_right hc, ite_eq_right hc]
      rw [e, pval.eq_6]
      by_cases hc : (KicsLean.Constraint.bind bs).holds σ = true
      · rw [ite_eq_left hc, ite_eq_left hc, ih]
      · rw [ite_eq_right hc, ite_eq_right hc]; rfl
    | atom a =>
      show pval σ (KicsLean.N.L.guard g (.atom a) _) = _
      have e : btrue σ (KicsLean.Bool.L.guard g (.atom a) x') =
          if a.truth σ then btrue σ x' else false := by
        unfold btrue; rw [KicsLean.Bool.L.semA.eq_7]
        by_cases hc : a.truth σ = true
        · rw [ite_eq_left hc, ite_eq_left hc]
        · rw [ite_eq_right hc, ite_eq_right hc]
      rw [e, pval.eq_7]
      by_cases hc : a.truth σ = true
      · rw [ite_eq_left hc, ite_eq_left hc, ih]
      · rw [ite_eq_right hc, ite_eq_right hc]; rfl
  | cut => rfl

/-- **A guard over a hole-free condition** reads its body when the condition is true, and
nothing otherwise, at every fuel. -/
theorem pval_ensureL (σ : Valuation) (n : Nat) (x : KicsLean.N.L) {b : KicsLean.Bool.L}
    (hb : KicsLean.Bool.L.HoleFree b) :
    pval σ (KicsLean.ensure.L n b x) = if btrue σ b then pval σ x else .bot := by
  cases n with
  | zero => exact pval_ensureG σ x _ hb
  | succ n => exact pval_ensureG σ x _ hb

/-! ## The case function -/

/-- The reference case on a number, one fuel level: `k` continues after narrowing a hole. It
mirrors the generated matchers (`q.M1.G`). -/
def caseG (k : KicsLean.N.L → KicsLean.N.L) (z : KicsLean.N.L) (f : KicsLean.N.L → KicsLean.N.L) :
    KicsLean.N.L → KicsLean.N.L
  | .zero => z
  | .succ x => f x
  | .choice i ars alts => .choice i ars fun j => caseG k z f (alts j)
  | .fail => .fail
  | .hole i => KicsLean.N.L.narrow i k
  | .guard g c x => .guard g c (caseG k z f x)
  | .cut => .cut

/-- The reference case on a number at fuel `n` (mirrors `q.M1.L`): a hole is narrowed once
per fuel level, and cut at fuel 0. -/
def caseL : Nat → KicsLean.N.L → (KicsLean.N.L → KicsLean.N.L) → KicsLean.N.L → KicsLean.N.L
  | 0, z, f => caseG (fun _ => .cut) z f
  | n + 1, z, f => caseG (caseL n z f) z f

/-- Which branch `σ` gives a narrowed number hole: zero, or a successor whose predecessor is
the hole's first child (coherence). -/
theorem choose_narrow {σ : Valuation} (hσ : Coherent σ) {i : ID} {q : Nat}
    (h : choose σ i [0, 1] = some q) :
    (q = 0 ∧ gval (σ i) = .nzero) ∨ (q = 1 ∧ gval (σ i) = .succ (gval (σ (.arg 0 i)))) := by
  unfold choose at h
  cases hi : σ i with
  | app k args =>
    rw [hi] at h
    change (if KicsLean.nth [0, 1] k = some (GTerm.app k args).arity then some k else none) = some q at h
    by_cases hc : KicsLean.nth [0, 1] k = some (GTerm.app k args).arity
    · rw [ite_eq_left hc] at h
      cases h
      match q, args, hc with
      | 0, [], _ => exact .inl ⟨rfl, rfl⟩
      | 1, [g], _ =>
        refine .inr ⟨rfl, ?_⟩
        have e : (σ i).args[0]'(by rw [hi]; exact Nat.zero_lt_one) = σ (.arg 0 i) :=
          hσ i 0 (by rw [hi]; exact Nat.zero_lt_one)
        simp only [hi] at e
        show Val.succ (gval g) = _
        rw [← e]; rfl
      | 0, _ :: _, hc => exact absurd hc (fun h => nomatch h)
      | 1, [], hc => exact absurd hc (fun h => nomatch h)
      | 1, _ :: _ :: _, hc => exact absurd hc (fun h => nomatch h)
      | _ + 2, _, hc => exact absurd hc (fun h => nomatch h)
    · rw [ite_eq_right hc] at h; cases h

/-- **The case function reads a branch**: nothing; or the scrutinee is zero and the result
the zero branch's; or the scrutinee is the successor of the approximate value of some `p`, and the
result `f p`'s. -/
theorem pval_caseL {σ : Valuation} (hσ : Coherent σ) (z : KicsLean.N.L)
    (f : KicsLean.N.L → KicsLean.N.L) :
    ∀ (t : KicsLean.N.L) (n : Nat),
      pval σ (caseL n z f t) = .bot ∨
      (pval σ t = .nzero ∧ pval σ (caseL n z f t) = pval σ z) ∨
      (∃ p, pval σ t = .succ (pval σ p) ∧ pval σ (caseL n z f t) = pval σ (f p))
  | .zero, n => .inr (.inl ⟨rfl, by cases n <;> rfl⟩)
  | .succ x, n => .inr (.inr ⟨x, rfl, by cases n <;> rfl⟩)
  | .choice i ars alts, n => by
    have e : caseL n z f (.choice i ars alts) =
        KicsLean.NonDet.choice i ars fun j => caseL n z f (alts j) := by cases n <;> rfl
    rw [e]
    rcases h : choose σ i ars with _ | q
    · exact .inl (pval_choice_none σ _ h)
    · have hs : pval σ (KicsLean.N.L.choice i ars alts) = pval σ (alts q) :=
        pval_choice_some σ alts h
      rw [pval_choice_some σ _ h, hs]
      exact pval_caseL hσ z f (alts q) n
  | .fail, n => .inl (by cases n <;> rfl)
  | .cut, n => .inl (by cases n <;> rfl)
  | .guard g (.bind bs) x, n => by
    have e : caseL n z f (.guard g (.bind bs) x) =
        KicsLean.N.L.guard g (.bind bs) (caseL n z f x) := by cases n <;> rfl
    rw [e, pval.eq_6, pval.eq_6]
    by_cases hc : (KicsLean.Constraint.bind bs).holds σ = true
    · rw [ite_eq_left hc, ite_eq_left hc]; exact pval_caseL hσ z f x n
    · rw [ite_eq_right hc]; exact .inl rfl
  | .guard g (.atom a) x, n => by
    have e : caseL n z f (.guard g (.atom a) x) =
        KicsLean.N.L.guard g (.atom a) (caseL n z f x) := by cases n <;> rfl
    rw [e, pval.eq_7, pval.eq_7]
    by_cases hc : a.truth σ = true
    · rw [ite_eq_left hc, ite_eq_left hc]; exact pval_caseL hσ z f x n
    · rw [ite_eq_right hc]; exact .inl rfl
  | .hole i, 0 => by
    refine .inl ?_
    show pval σ (KicsLean.NonDet.choice i [0, 1] _) = _
    rcases h : choose σ i [0, 1] with _ | _ | _ | q
    · exact pval_choice_none σ _ h
    · rw [pval_choice_some σ _ h]; rfl
    · rw [pval_choice_some σ _ h]; rfl
    · rw [pval_choice_some σ _ h]; rfl
  | .hole i, n + 1 => by
    have e : caseL (n + 1) z f (.hole i) = KicsLean.NonDet.choice i [0, 1] fun
        | 0 => caseL n z f .zero
        | 1 => caseL n z f (.succ (.hole (.arg 0 i)))
        | _ => KicsLean.NonDet.fail := rfl
    rcases h : choose σ i [0, 1] with _ | q
    · exact .inl (by rw [e]; exact pval_choice_none σ _ h)
    · rcases choose_narrow hσ h with ⟨rfl, hz⟩ | ⟨rfl, hs⟩
      · have r : pval σ (caseL (n + 1) z f (.hole i)) = pval σ z := by
          rw [e, pval_choice_some σ _ h]; cases n <;> rfl
        exact .inr (.inl ⟨hz, r⟩)
      · have r : pval σ (caseL (n + 1) z f (.hole i)) = pval σ (f (.hole (.arg 0 i))) := by
          rw [e, pval_choice_some σ _ h]; cases n <;> rfl
        exact .inr (.inr ⟨.hole (.arg 0 i), hs, r⟩)

end PVal

end Cleap.Bridge
