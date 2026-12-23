import Cleap.Bridge.PairSound
import Cleap.Bridge.Encoding
import Cleap.Std.Ground
library_module bridge

/-!
# Cleap.Bridge.PairComplete: completeness of atom pairings, one lemma per former (step N4b)

doc/reports/REPORT-N4.md, Fable's design. The converse of `Cleap.Bridge.PairSound`: every source
observation is a joint answer. A source derivation chooses a value for each unknown and a side
for each choice; the target must be given a valuation that makes the same choices. The
valuation is built from root assignments `r : List Nat → GTerm` (`AtomSurface.val r`, coherent
by construction), changed one root at a time:

* `free` at root `p` sets `p` to a numeral covering the source value;
* `choice` at root `c` sets `c` to the side taken.

`Cmp S F τ e t`: from any well-typed root assignment `r` whose environment covers the source
environment, every value `e` derives is covered by `t` under some well-typed `r'` that differs from
`r` only on the footprint `F`. Footprints are lists of root paths; the rules ask for the
disjointness of the footprints with the supports (`Supp`) of the bound terms they must not
disturb, each decidable on concrete lists.

* `csel σ t`: the branch a case on `t` takes under `σ` (zero, a successor with its predecessor
  term, or none), and `pval` of `caseL` in terms of it.
* `Supp R t`: `t` reads only the roots in `R` (an inductive predicate, so the predecessor terms
  a case selects inherit it).
* `Cmp` and its rules; `answersA_complete`; `paired_of`.
-/

namespace Cleap.Bridge

namespace PairComplete

open Cleap.Source (Val Total Tm Derives Env Var Ctx Rel linVal Obs Le)
open KicsLean (Valuation Coherent ID GTerm choose)
open Cleap.Std (val)
open KicsLean (num)
open PVal PairSound

/-! ## The branch of a case -/

/-- The branch a case on `t` takes under `σ`: `some none` for zero, `some (some p)` for a
successor whose predecessor is the term `p`, `none` when there is none. -/
def csel (σ : Valuation) : KicsLean.N.L → Option (Option KicsLean.N.L)
  | .zero => some none
  | .succ x => some (some x)
  | .choice i ars alts => match choose σ i ars with
    | some k => csel σ (alts k)
    | none => none
  | .fail => none
  | .hole i => match σ i with
    | .app 0 [] => some none
    | .app 1 [_] => some (some (.hole (.arg 0 i)))
    | _ => none
  | .guard _ (.bind bs) x => if (KicsLean.Constraint.bind bs).holds σ then csel σ x else none
  | .guard _ (.atom a) x => if a.truth σ then csel σ x else none
  | .cut => none

theorem gval_nzero : ∀ {g : GTerm}, gval g = .nzero → g = .app 0 []
  | .app 0 [], _ => rfl
  | .app 1 [_], h => nomatch h
  | .app 0 (_ :: _), h => nomatch h
  | .app 1 [], h => nomatch h
  | .app 1 (_ :: _ :: _), h => nomatch h
  | .app (_ + 2) _, h => nomatch h

theorem gval_succ : ∀ {g : GTerm} {u : Val .nat}, gval g = .succ u → ∃ g', g = .app 1 [g'] ∧ u = gval g'
  | .app 0 [], _, h => nomatch h
  | .app 1 [g'], _, h => ⟨g', rfl, (Val.succ.inj h).symm⟩
  | .app 0 (_ :: _), _, h => nomatch h
  | .app 1 [], _, h => nomatch h
  | .app 1 (_ :: _ :: _), _, h => nomatch h
  | .app (_ + 2) _, _, h => nomatch h

/-- The first child of a successor root, by coherence. -/
theorem child_of_succ {σ : Valuation} (hσ : Coherent σ) {i : ID} {g : GTerm}
    (h : σ i = .app 1 [g]) : σ (.arg 0 i) = g := by
  have e := hσ i 0 (by rw [h]; exact Nat.zero_lt_one)
  simp only [h] at e
  exact e.symm

/-- A zero scrutinee selects the zero branch. -/
theorem csel_of_pval_zero (σ : Valuation) :
    ∀ {t : KicsLean.N.L}, pval σ t = .nzero → csel σ t = some none
  | .zero, _ => rfl
  | .succ _, h => nomatch h
  | .choice i ars alts, h => by
    rcases hc : choose σ i ars with _ | k
    · rw [pval.eq_3, hc] at h; cases h
    · rw [pval.eq_3, hc] at h
      rw [csel.eq_3, hc]; exact csel_of_pval_zero σ h
  | .fail, h => nomatch h
  | .hole i, h => by
    have e := gval_nzero h
    rw [csel.eq_5, e] <;> rfl
  | .guard _ (.bind bs) x, h => by
    rw [pval.eq_6] at h
    rw [csel.eq_6]
    by_cases hc : (KicsLean.Constraint.bind bs).holds σ = true
    · rw [ite_eq_left hc] at h ⊢; exact csel_of_pval_zero σ h
    · rw [ite_eq_right hc] at h; cases h
  | .guard _ (.atom a) x, h => by
    rw [pval.eq_7] at h
    rw [csel.eq_7]
    by_cases hc : a.truth σ = true
    · rw [ite_eq_left hc] at h ⊢; exact csel_of_pval_zero σ h
    · rw [ite_eq_right hc] at h; cases h
  | .cut, h => nomatch h

/-- A successor scrutinee selects the successor branch, with a predecessor term of the same
approximate value. -/
theorem csel_of_pval_succ {σ : Valuation} (hσ : Coherent σ) :
    ∀ {t : KicsLean.N.L} {u : Val .nat}, pval σ t = .succ u →
      ∃ p, csel σ t = some (some p) ∧ pval σ p = u
  | .zero, _, h => nomatch h
  | .succ x, _, h => ⟨x, rfl, Val.succ.inj h⟩
  | .choice i ars alts, _, h => by
    rcases hc : choose σ i ars with _ | k
    · rw [pval.eq_3, hc] at h; cases h
    · rw [pval.eq_3, hc] at h
      obtain ⟨p, hp, hu⟩ := csel_of_pval_succ hσ h
      refine ⟨p, ?_, hu⟩
      rw [csel.eq_3, hc]; exact hp
  | .fail, _, h => nomatch h
  | .hole i, _, h => by
    obtain ⟨g, e, rfl⟩ := gval_succ h
    refine ⟨.hole (.arg 0 i), ?_, ?_⟩
    · rw [csel.eq_5, e] <;> rfl
    · show gval (σ (.arg 0 i)) = _
      rw [child_of_succ hσ e]
  | .guard _ (.bind bs) x, _, h => by
    rw [pval.eq_6] at h
    by_cases hc : (KicsLean.Constraint.bind bs).holds σ = true
    · rw [ite_eq_left hc] at h
      obtain ⟨p, hp, hu⟩ := csel_of_pval_succ hσ h
      refine ⟨p, ?_, hu⟩
      rw [csel.eq_6, ite_eq_left hc]; exact hp
    · rw [ite_eq_right hc] at h; cases h
  | .guard _ (.atom a) x, _, h => by
    rw [pval.eq_7] at h
    by_cases hc : a.truth σ = true
    · rw [ite_eq_left hc] at h
      obtain ⟨p, hp, hu⟩ := csel_of_pval_succ hσ h
      refine ⟨p, ?_, hu⟩
      rw [csel.eq_7, ite_eq_left hc]; exact hp
    · rw [ite_eq_right hc] at h; cases h
  | .cut, _, h => nomatch h

/-! ## The case function by its selected branch -/

theorem csel_hole_zero {σ : Valuation} {i : ID} (h : csel σ (.hole i) = some none) :
    σ i = .app 0 [] := by
  rw [csel.eq_5] at h
  revert h
  generalize σ i = g
  intro h
  match g, h with
  | .app 0 [], _ => rfl
  | .app 1 [_], h => nomatch h
  | .app 0 (_ :: _), h => nomatch h
  | .app 1 [], h => nomatch h
  | .app 1 (_ :: _ :: _), h => nomatch h
  | .app (_ + 2) _, h => nomatch h

theorem csel_hole_succ {σ : Valuation} {i : ID} {p : KicsLean.N.L}
    (h : csel σ (.hole i) = some (some p)) :
    ∃ g, σ i = .app 1 [g] ∧ p = .hole (.arg 0 i) := by
  rw [csel.eq_5] at h
  revert h
  generalize σ i = g
  intro h
  match g, h with
  | .app 1 [g], h => exact ⟨g, rfl, (Option.some.inj (Option.some.inj h)).symm⟩
  | .app 0 [], h => nomatch h
  | .app 0 (_ :: _), h => nomatch h
  | .app 1 [], h => nomatch h
  | .app 1 (_ :: _ :: _), h => nomatch h
  | .app (_ + 2) _, h => nomatch h

theorem choose_zero {σ : Valuation} {i : ID} (h : σ i = .app 0 []) : choose σ i [0, 1] = some 0 := by
  unfold choose; rw [h]; rfl

theorem choose_one {σ : Valuation} {i : ID} {g : GTerm} (h : σ i = .app 1 [g]) :
    choose σ i [0, 1] = some 1 := by
  unfold choose; rw [h]; rfl

/-- The case at a hole, one fuel level up: the narrowing choice. -/
theorem caseL_hole (n : Nat) (tz : KicsLean.N.L) (tf : KicsLean.N.L → KicsLean.N.L) (i : ID) :
    caseL (n + 1) tz tf (.hole i) = KicsLean.NonDet.choice i [0, 1] fun
      | 0 => caseL n tz tf .zero
      | 1 => caseL n tz tf (.succ (.hole (.arg 0 i)))
      | _ => KicsLean.NonDet.fail := rfl

theorem caseL_zero (n : Nat) (tz : KicsLean.N.L) (tf : KicsLean.N.L → KicsLean.N.L) :
    caseL n tz tf .zero = tz := by cases n <;> rfl

theorem caseL_succ (n : Nat) (tz : KicsLean.N.L) (tf : KicsLean.N.L → KicsLean.N.L) (x : KicsLean.N.L) :
    caseL n tz tf (.succ x) = tf x := by cases n <;> rfl

theorem caseL_choice (n : Nat) (tz : KicsLean.N.L) (tf : KicsLean.N.L → KicsLean.N.L) (i : ID)
    (ars : List Nat) (alts : Nat → KicsLean.N.L) :
    caseL n tz tf (.choice i ars alts) = KicsLean.NonDet.choice i ars fun j => caseL n tz tf (alts j) := by
  cases n <;> rfl

theorem caseL_guard (n : Nat) (tz : KicsLean.N.L) (tf : KicsLean.N.L → KicsLean.N.L) (g : ID)
    (c : KicsLean.Constraint) (x : KicsLean.N.L) :
    caseL n tz tf (.guard g c x) = .guard g c (caseL n tz tf x) := by
  cases n <;> rfl

/-- **The case reads its selected branch** (at fuel at least 1): the zero branch. -/
theorem caseL_sel_zero (σ : Valuation) (n : Nat) (tz : KicsLean.N.L) (tf : KicsLean.N.L → KicsLean.N.L) :
    ∀ {t : KicsLean.N.L}, csel σ t = some none → pval σ (caseL (n + 1) tz tf t) = pval σ tz
  | .zero, _ => by rw [caseL_zero]
  | .succ _, h => nomatch h
  | .choice i ars alts, h => by
    rw [csel.eq_3] at h
    rcases hc : choose σ i ars with _ | k
    · rw [hc] at h; cases h
    · rw [hc] at h
      rw [caseL_choice, pval_choice_some σ _ hc]
      exact caseL_sel_zero σ n tz tf h
  | .fail, h => nomatch h
  | .hole i, h => by
    rw [caseL_hole, pval_choice_some σ _ (choose_zero (csel_hole_zero h))]
    show pval σ (caseL n tz tf .zero) = _
    rw [caseL_zero]
  | .guard g (.bind bs) x, h => by
    rw [csel.eq_6] at h
    rw [caseL_guard, pval.eq_6]
    by_cases hc : (KicsLean.Constraint.bind bs).holds σ = true
    · rw [ite_eq_left hc] at h ⊢; exact caseL_sel_zero σ n tz tf h
    · rw [ite_eq_right hc] at h; cases h
  | .guard g (.atom a) x, h => by
    rw [csel.eq_7] at h
    rw [caseL_guard, pval.eq_7]
    by_cases hc : a.truth σ = true
    · rw [ite_eq_left hc] at h ⊢; exact caseL_sel_zero σ n tz tf h
    · rw [ite_eq_right hc] at h; cases h
  | .cut, h => nomatch h

/-- **The case reads its selected branch**: the successor branch, at the selected predecessor. -/
theorem caseL_sel_succ (σ : Valuation) (n : Nat) (tz : KicsLean.N.L) (tf : KicsLean.N.L → KicsLean.N.L) :
    ∀ {t p : KicsLean.N.L}, csel σ t = some (some p) → pval σ (caseL (n + 1) tz tf t) = pval σ (tf p)
  | .zero, _, h => nomatch h
  | .succ x, p, h => by cases h; rw [caseL_succ]
  | .choice i ars alts, _, h => by
    rw [csel.eq_3] at h
    rcases hc : choose σ i ars with _ | k
    · rw [hc] at h; cases h
    · rw [hc] at h
      rw [caseL_choice, pval_choice_some σ _ hc]
      exact caseL_sel_succ σ n tz tf h
  | .fail, _, h => nomatch h
  | .hole i, _, h => by
    obtain ⟨g, hg, rfl⟩ := csel_hole_succ h
    rw [caseL_hole, pval_choice_some σ _ (choose_one hg)]
    show pval σ (caseL n tz tf (.succ _)) = _
    rw [caseL_succ]
  | .guard g (.bind bs) x, _, h => by
    rw [csel.eq_6] at h
    rw [caseL_guard, pval.eq_6]
    by_cases hc : (KicsLean.Constraint.bind bs).holds σ = true
    · rw [ite_eq_left hc] at h ⊢; exact caseL_sel_succ σ n tz tf h
    · rw [ite_eq_right hc] at h; cases h
  | .guard g (.atom a) x, _, h => by
    rw [csel.eq_7] at h
    rw [caseL_guard, pval.eq_7]
    by_cases hc : a.truth σ = true
    · rw [ite_eq_left hc] at h ⊢; exact caseL_sel_succ σ n tz tf h
    · rw [ite_eq_right hc] at h; cases h
  | .cut, _, h => nomatch h

/-! ## Supports: the roots a term reads -/

/-- The root path of an ID. -/
def rootOf : ID → List Nat
  | .prog p => p
  | .arg _ i => rootOf i

/-- `val r` at an ID reads only `r` at the ID's root. -/
theorem val_agree {r r' : List Nat → GTerm} :
    ∀ (i : ID), r (rootOf i) = r' (rootOf i) → val r i = val r' i
  | .prog _, h => h
  | .arg t i, h => by
    show KicsLean.nthD (val r i).args t (num 0) = KicsLean.nthD (val r' i).args t (num 0)
    rw [val_agree i h]

/-- `r` and `r'` agree on the roots `R`. -/
def AgreeOn (R : List (List Nat)) (r r' : List Nat → GTerm) : Prop := ∀ p, p ∈ R → r p = r' p

theorem AgreeOn.refl (R : List (List Nat)) (r : List Nat → GTerm) : AgreeOn R r r := fun _ _ => rfl

theorem AgreeOn.trans {R : List (List Nat)} {r₁ r₂ r₃ : List Nat → GTerm}
    (h₁ : AgreeOn R r₁ r₂) (h₂ : AgreeOn R r₂ r₃) : AgreeOn R r₁ r₃ :=
  fun p hp => (h₁ p hp).trans (h₂ p hp)

theorem AgreeOn.append_right {X R : List (List Nat)} {r r' : List Nat → GTerm}
    (h : AgreeOn (X ++ R) r r') : AgreeOn R r r' :=
  fun p hp => h p (List.mem_append_right X hp)

theorem AgreeOn.cons_right {c : List Nat} {R : List (List Nat)} {r r' : List Nat → GTerm}
    (h : AgreeOn (c :: R) r r') : AgreeOn R r r' :=
  fun p hp => h p (List.mem_cons_of_mem c hp)

/-- The roots a decision reads besides its own ID lie in `R`: an alias's target (W12). -/
def dsupp (R : List (List Nat)) : KicsLean.Decision → Prop
  | .ctor _ _ => True
  | .alias j => rootOf j ∈ R

/-- The roots of a list of bindings, alias targets included, lie in `R`. -/
def bsupp (R : List (List Nat)) : KicsLean.Binds → Prop
  | [] => True
  | (i, d) :: bs => rootOf i ∈ R ∧ dsupp R d ∧ bsupp R bs

/-- The roots of an atom's terms lie in `R`. -/
def tsupp (R : List (List Nat)) : List (ID × Int) → Prop
  | [] => True
  | (x, _) :: ts => rootOf x ∈ R ∧ tsupp R ts

/-- **The roots a constraint reads lie in `R`** (W12 of doc/TASK-K2.md): a binding reads its ID
and, for an alias, the alias's target; an atom reads the IDs of its terms. Decidable, so that it
is decided on concrete lists (`by decide`). -/
def csupp (R : List (List Nat)) : KicsLean.Constraint → Prop
  | .bind bs => bsupp R bs
  | .atom a => tsupp R a.terms

instance dsupp.dec (R : List (List Nat)) : (d : KicsLean.Decision) → Decidable (dsupp R d)
  | .ctor _ _ => instDecidableTrue
  | .alias j => inferInstanceAs (Decidable (rootOf j ∈ R))

instance bsupp.dec (R : List (List Nat)) : (bs : KicsLean.Binds) → Decidable (bsupp R bs)
  | [] => instDecidableTrue
  | (i, d) :: bs =>
    have := dsupp.dec R d; have := bsupp.dec R bs
    inferInstanceAs (Decidable (rootOf i ∈ R ∧ dsupp R d ∧ bsupp R bs))

instance tsupp.dec (R : List (List Nat)) : (ts : List (ID × Int)) → Decidable (tsupp R ts)
  | [] => instDecidableTrue
  | (x, _) :: ts =>
    have := tsupp.dec R ts
    inferInstanceAs (Decidable (rootOf x ∈ R ∧ tsupp R ts))

instance csupp.dec (R : List (List Nat)) : (c : KicsLean.Constraint) → Decidable (csupp R c)
  | .bind bs => bsupp.dec R bs
  | .atom a => tsupp.dec R a.terms

theorem dsupp_mono {R : List (List Nat)} (X : List (List Nat)) :
    ∀ {d : KicsLean.Decision}, dsupp R d → dsupp (X ++ R) d
  | .ctor _ _, _ => trivial
  | .alias _, h => List.mem_append_right X h

theorem bsupp_mono {R : List (List Nat)} (X : List (List Nat)) :
    ∀ {bs : KicsLean.Binds}, bsupp R bs → bsupp (X ++ R) bs
  | [], _ => trivial
  | (_, _) :: _, ⟨h1, h2, h3⟩ => ⟨List.mem_append_right X h1, dsupp_mono X h2, bsupp_mono X h3⟩

theorem tsupp_mono {R : List (List Nat)} (X : List (List Nat)) :
    ∀ {ts : List (ID × Int)}, tsupp R ts → tsupp (X ++ R) ts
  | [], _ => trivial
  | (_, _) :: _, ⟨h1, h2⟩ => ⟨List.mem_append_right X h1, tsupp_mono X h2⟩

theorem csupp_mono {R : List (List Nat)} (X : List (List Nat)) :
    ∀ {c : KicsLean.Constraint}, csupp R c → csupp (X ++ R) c
  | .bind _, h => bsupp_mono X h
  | .atom _, h => tsupp_mono X h

/-- **`Supp R t`**: `t` reads only the roots in `R`: numerals, holes, choices and, from step K2
(H11), guards, whose constraint reads only `R` (`csupp`) and whose continuation is supported.
The operands of a unifier are `NoAtom` terms and need no more (W12). -/
inductive Supp (R : List (List Nat)) : KicsLean.N.L → Prop
  | zero : Supp R .zero
  | succ {x : KicsLean.N.L} : Supp R x → Supp R (.succ x)
  | choice {i : ID} {ars : List Nat} {alts : Nat → KicsLean.N.L} :
      rootOf i ∈ R → (∀ k, Supp R (alts k)) → Supp R (.choice i ars alts)
  | fail : Supp R .fail
  | hole {i : ID} : rootOf i ∈ R → Supp R (.hole i)
  | guard {g : ID} {c : KicsLean.Constraint} {x : KicsLean.N.L} :
      csupp R c → Supp R x → Supp R (.guard g c x)
  | cut : Supp R .cut

theorem Supp.mono_append {R : List (List Nat)} (X : List (List Nat)) :
    ∀ {t : KicsLean.N.L}, Supp R t → Supp (X ++ R) t
  | _, .zero => .zero
  | _, .succ h => .succ (h.mono_append X)
  | _, .choice hi ha => .choice (List.mem_append_right X hi) fun k => (ha k).mono_append X
  | _, .fail => .fail
  | _, .hole hi => .hole (List.mem_append_right X hi)
  | _, .guard hc hx => .guard (csupp_mono X hc) (hx.mono_append X)
  | _, .cut => .cut

theorem Supp.mono_cons {R : List (List Nat)} (c : List Nat) {t : KicsLean.N.L} (h : Supp R t) :
    Supp (c :: R) t :=
  h.mono_append [c]

theorem choose_agree {r r' : List Nat → GTerm} {i : ID} (h : r (rootOf i) = r' (rootOf i))
    (ars : List Nat) : choose (val r) i ars = choose (val r') i ars := by
  unfold choose; rw [val_agree i h]

theorem sumRead_agree {R : List (List Nat)} {r r' : List Nat → GTerm} (hR : AgreeOn R r r') :
    ∀ (ts : List (ID × Int)), tsupp R ts →
      KicsLean.LinAtom.sumRead (fun x => KicsLean.N.L.decode (val r x)) ts =
        KicsLean.LinAtom.sumRead (fun x => KicsLean.N.L.decode (val r' x)) ts
  | [], _ => rfl
  | (x, _) :: ts, ⟨h1, h2⟩ => by
    unfold KicsLean.LinAtom.sumRead
    rw [val_agree x (hR _ h1), sumRead_agree hR ts h2]

/-- An atom whose IDs' roots lie in `R` has the same truth under agreeing root assignments. -/
theorem truth_agree {R : List (List Nat)} {r r' : List Nat → GTerm} (hR : AgreeOn R r r')
    {a : KicsLean.LinAtom} (h : csupp R (.atom a)) : a.truth (val r) = a.truth (val r') := by
  show KicsLean.LinAtom.truthR _ a = KicsLean.LinAtom.truthR _ a
  unfold KicsLean.LinAtom.truthR
  rw [sumRead_agree hR a.terms h]

/-- Bindings whose roots and alias targets lie in `R` hold alike under agreeing root
assignments. -/
theorem satB_agree {R : List (List Nat)} {r r' : List Nat → GTerm} (hR : AgreeOn R r r') :
    ∀ (bs : KicsLean.Binds), bsupp R bs →
      KicsLean.satB (val r) bs = KicsLean.satB (val r') bs
  | [], _ => rfl
  | (i, d) :: bs, ⟨hi, hd, h3⟩ => by
    have hd' : d.holds (val r) i = d.holds (val r') i := by
      cases d with
      | ctor k a =>
        show (val r i).ctorIs k a = (val r' i).ctorIs k a
        rw [val_agree i (hR _ hi)]
      | alias j =>
        show decide (val r i = val r j) = decide (val r' i = val r' j)
        rw [val_agree i (hR _ hi), val_agree j (hR _ hd)]
    show (d.holds (val r) i && KicsLean.satB (val r) bs) = (d.holds (val r') i && KicsLean.satB (val r') bs)
    rw [hd', satB_agree hR bs h3]

/-- A supported constraint holds alike under agreeing root assignments. -/
theorem holds_agree {R : List (List Nat)} {r r' : List Nat → GTerm} (hR : AgreeOn R r r')
    {bs : KicsLean.Binds} (h : csupp R (.bind bs)) :
    (KicsLean.Constraint.bind bs).holds (val r) = (KicsLean.Constraint.bind bs).holds (val r') :=
  satB_agree hR bs h

/-- A supported term reads the same approximate value under agreeing root assignments. -/
theorem pval_agree {R : List (List Nat)} {r r' : List Nat → GTerm} (hR : AgreeOn R r r') :
    ∀ {t : KicsLean.N.L}, Supp R t → pval (val r) t = pval (val r') t
  | _, .zero => rfl
  | _, .succ h => by show Val.succ _ = Val.succ _; rw [pval_agree hR h]
  | .choice i ars alts, .choice hi ha => by
    rw [pval.eq_3, pval.eq_3, choose_agree (hR _ hi) ars]
    cases choose (val r') i ars with
    | none => rfl
    | some k => exact pval_agree hR (ha k)
  | _, .fail => rfl
  | .hole i, .hole hi => by show gval _ = gval _; rw [val_agree i (hR _ hi)]
  | .guard _ (.bind bs) _, .guard hc hx => by
    rw [pval.eq_6, pval.eq_6, holds_agree hR hc, pval_agree hR hx]
  | .guard _ (.atom a) _, .guard hc hx => by
    rw [pval.eq_7, pval.eq_7, truth_agree hR hc, pval_agree hR hx]
  | _, .cut => rfl

/-- A supported term selects the same branch under agreeing root assignments. -/
theorem csel_agree {R : List (List Nat)} {r r' : List Nat → GTerm} (hR : AgreeOn R r r') :
    ∀ {t : KicsLean.N.L}, Supp R t → csel (val r) t = csel (val r') t
  | _, .zero => rfl
  | _, .succ _ => rfl
  | .choice i ars alts, .choice hi ha => by
    rw [csel.eq_3, csel.eq_3, choose_agree (hR _ hi) ars]
    cases choose (val r') i ars with
    | none => rfl
    | some k => exact csel_agree hR (ha k)
  | _, .fail => rfl
  | .hole i, .hole hi => by rw [csel.eq_5, csel.eq_5, val_agree i (hR _ hi)]
  | .guard _ (.bind bs) _, .guard hc hx => by
    rw [csel.eq_6, csel.eq_6, holds_agree hR hc, csel_agree hR hx]
  | .guard _ (.atom a) _, .guard hc hx => by
    rw [csel.eq_7, csel.eq_7, truth_agree hR hc, csel_agree hR hx]
  | _, .cut => rfl

/-- The predecessor a supported term selects is supported. -/
theorem Supp.csel {R : List (List Nat)} {σ : Valuation} :
    ∀ {t p : KicsLean.N.L}, Supp R t → csel σ t = some (some p) → Supp R p
  | _, _, .zero, h => nomatch h
  | _, _, .succ hx, h => by cases h; exact hx
  | .choice i ars alts, _, .choice _ ha, h => by
    rw [csel.eq_3] at h
    cases hc : choose σ i ars with
    | none => rw [hc] at h; cases h
    | some k => rw [hc] at h; exact Supp.csel (ha k) h
  | _, _, .fail, h => nomatch h
  | .hole i, _, .hole hi, h => by
    obtain ⟨_, _, rfl⟩ := csel_hole_succ h
    exact .hole hi
  | .guard _ (.bind bs) _, _, .guard _ hx, h => by
    rw [csel.eq_6] at h
    cases hb : (KicsLean.Constraint.bind bs).holds σ
    · rw [hb] at h; cases h
    · rw [hb, ite_eq_left rfl] at h; exact Supp.csel hx h
  | .guard _ (.atom a) _, _, .guard _ hx, h => by
    rw [csel.eq_7] at h
    cases hb : a.truth σ
    · rw [hb] at h; cases h
    · rw [hb, ite_eq_left rfl] at h; exact Supp.csel hx h
  | _, _, .cut, h => nomatch h

/-- One level of the case function keeps supports. -/
theorem Supp.caseG {R : List (List Nat)} {k : KicsLean.N.L → KicsLean.N.L} {tz : KicsLean.N.L}
    {tf : KicsLean.N.L → KicsLean.N.L} (hk : ∀ x, Supp R x → Supp R (k x)) (hz : Supp R tz)
    (hf : ∀ p, Supp R p → Supp R (tf p)) :
    ∀ {t : KicsLean.N.L}, Supp R t → Supp R (PVal.caseG k tz tf t)
  | _, .zero => hz
  | _, .succ hx => hf _ hx
  | _, .choice hi ha => .choice hi fun j => Supp.caseG hk hz hf (ha j)
  | _, .fail => .fail
  | _, .hole hi => .choice hi fun
      | 0 => hk _ .zero
      | 1 => hk _ (.succ (.hole hi))
      | _ + 2 => .fail
  | _, .guard hc hx => .guard hc (Supp.caseG hk hz hf hx)
  | _, .cut => .cut

/-- The case function keeps supports. -/
theorem Supp.caseL {R : List (List Nat)} {tz : KicsLean.N.L} {tf : KicsLean.N.L → KicsLean.N.L}
    (hz : Supp R tz) (hf : ∀ p, Supp R p → Supp R (tf p)) :
    ∀ (n : Nat) {t : KicsLean.N.L}, Supp R t → Supp R (PVal.caseL n tz tf t)
  | 0, _, h => Supp.caseG (fun _ _ => .cut) hz hf h
  | n + 1, _, h => Supp.caseG (fun _ hx => Supp.caseL hz hf n hx) hz hf h

/-! ## Target environments -/

/-- The target terms bound to the source variables (all numbers in the fragment). -/
inductive TEnv : Ctx → Type where
  | nil : TEnv []
  | cons {Γ : Ctx} : KicsLean.N.L → TEnv Γ → TEnv (.nat :: Γ)

/-- The term bound to a variable. -/
def TEnv.get : {Γ : Ctx} → TEnv Γ → Var Γ .nat → KicsLean.N.L
  | _, .cons t _, .here => t
  | _, .cons _ τ, .there x => τ.get x

/-- The source environment the target terms denote under `σ`. -/
def envOf (σ : Valuation) : {Γ : Ctx} → TEnv Γ → Env Γ
  | _, .nil => .nil
  | _, .cons t τ => .cons (pval σ t) (envOf σ τ)

theorem envOf_get (σ : Valuation) : ∀ {Γ : Ctx} (τ : TEnv Γ) (x : Var Γ .nat),
    (envOf σ τ).get x = pval σ (τ.get x)
  | _, .cons _ _, .here => rfl
  | _, .cons _ τ, .there x => envOf_get σ τ x

/-- Every bound term reads only the roots in `R`. -/
def SuppEnv (R : List (List Nat)) : {Γ : Ctx} → TEnv Γ → Prop
  | _, .nil => True
  | _, .cons t τ => Supp R t ∧ SuppEnv R τ

theorem SuppEnv.mono_append {R : List (List Nat)} (X : List (List Nat)) :
    ∀ {Γ : Ctx} {τ : TEnv Γ}, SuppEnv R τ → SuppEnv (X ++ R) τ
  | _, .nil, _ => trivial
  | _, .cons _ _, h => ⟨h.1.mono_append X, SuppEnv.mono_append X h.2⟩

theorem SuppEnv.mono_cons {R : List (List Nat)} (c : List Nat) {Γ : Ctx} {τ : TEnv Γ}
    (h : SuppEnv R τ) : SuppEnv (c :: R) τ :=
  h.mono_append [c]

theorem envOf_agree {R : List (List Nat)} {r r' : List Nat → GTerm} (hR : AgreeOn R r r') :
    ∀ {Γ : Ctx} {τ : TEnv Γ}, SuppEnv R τ → envOf (val r) τ = envOf (val r') τ
  | _, .nil, _ => rfl
  | _, .cons _ _, h => by
    show Env.cons _ _ = Env.cons _ _
    rw [pval_agree hR h.1, envOf_agree hR h.2]

/-! ## Well-typed root assignments -/

/-- Every data root of `S` is a number, and `r` gives it a numeral. -/
def RootsOK (S : KicsLean.TypingCtx) (r : List Nat → GTerm) : Prop :=
  ∀ p s, S p = some (.data s) → s = .nat ∧ ∃ m, r p = num m

/-- Every data root of `S` is a number. -/
def NatOnly (S : KicsLean.TypingCtx) : Prop := ∀ p s, S p = some (.data s) → s = .nat

/-- Root assignments that are well-typed give well-typed valuations (generalises
`AtomPaired.typeCodeOf_two`). -/
theorem typeCodeOf_val {S : KicsLean.TypingCtx} {r : List Nat → GTerm} (hr : RootsOK S r) :
    ∀ (i : ID) (s : KicsLean.TypeCode), KicsLean.typeCodeOf S i = some s → s = .nat ∧ ∃ m, val r i = num m
  | .prog p, s, h => by
    have hd : S p = some (.data s) := by
      revert h; simp only [KicsLean.typeCodeOf]; split
      · intro h; cases h; assumption
      · intro h; cases h
    exact hr p s hd
  | .arg t i, s, h => by
    rw [KicsLean.typeCodeOf_arg] at h
    cases hi : KicsLean.typeCodeOf S i with
    | none => rw [hi] at h; cases h
    | some s0 =>
      rw [hi] at h
      obtain ⟨rfl, m, hm⟩ := typeCodeOf_val hr i s0 hi
      cases t with
      | zero =>
        cases h
        refine ⟨rfl, ?_⟩
        show ∃ m', KicsLean.nthD (val r i).args 0 (num 0) = num m'
        rw [hm]
        cases m with
        | zero => exact ⟨0, rfl⟩
        | succ m => exact ⟨m, rfl⟩
      | succ t => cases h

theorem wellTyped_val {S : KicsLean.TypingCtx} {r : List Nat → GTerm} (hr : RootsOK S r) :
    KicsLean.WellTypedValuation S (val r) := by
  intro i s h
  obtain ⟨rfl, m, hm⟩ := typeCodeOf_val hr i s h
  rw [hm]; exact AtomPaired.matchesTypeCode_num m

/-- `r` with root `c` set to `g`. -/
def upd (r : List Nat → GTerm) (c : List Nat) (g : GTerm) : List Nat → GTerm :=
  fun q => if q = c then g else r q

theorem upd_self (r : List Nat → GTerm) (c : List Nat) (g : GTerm) : upd r c g c = g := ite_eq_left rfl

theorem upd_agree {R : List (List Nat)} {c : List Nat} (hc : c ∉ R) (r : List Nat → GTerm)
    (g : GTerm) : AgreeOn R r (upd r c g) := by
  intro q hq
  have hne : q ≠ c := fun e => hc (e ▸ hq)
  show r q = if q = c then g else r q
  rw [ite_eq_right hne]

theorem RootsOK.upd_data {S : KicsLean.TypingCtx} {r : List Nat → GTerm} (hr : RootsOK S r)
    {c : List Nat} (hc : S c = some (.data .nat)) (m : Nat) : RootsOK S (upd r c (num m)) := by
  intro q s hq
  by_cases e : q = c
  · subst e
    rw [hc] at hq; cases hq
    exact ⟨rfl, m, upd_self r q (num m)⟩
  · obtain ⟨hs, m', hm⟩ := hr q s hq
    refine ⟨hs, m', ?_⟩
    show (if q = c then num m else r q) = num m'
    rw [ite_eq_right e]; exact hm

theorem RootsOK.upd_branch {S : KicsLean.TypingCtx} {r : List Nat → GTerm} (hr : RootsOK S r)
    {c : List Nat} (hc : S c = some .branch) (g : GTerm) : RootsOK S (upd r c g) := by
  intro q s hq
  by_cases e : q = c
  · subst e; rw [hc] at hq; cases hq
  · obtain ⟨hs, m', hm⟩ := hr q s hq
    refine ⟨hs, m', ?_⟩
    show (if q = c then g else r q) = num m'
    rw [ite_eq_right e]; exact hm

/-! ## Completeness -/

/-- **The completeness relation.** If the bound terms read only `R`, then from every well-typed root
assignment `r` whose environment covers the source environment, every value `e` derives is
covered by `t` under some well-typed `r'` that agrees with `r` on `R`. -/
def Cmp {Γ : Ctx} (S : KicsLean.TypingCtx) (R : List (List Nat)) (τ : TEnv Γ) (e : Tm Γ .nat)
    (t : KicsLean.N.L) : Prop :=
  SuppEnv R τ → ∀ (r : List Nat → GTerm) (ρ : Env Γ) (v : Val .nat), RootsOK S r →
    Env.Le ρ (envOf (val r) τ) → Derives ρ e v →
      ∃ r', RootsOK S r' ∧ AgreeOn R r r' ∧ v ⊑ pval (val r') t

variable {Γ : Ctx} {S : KicsLean.TypingCtx} {R : List (List Nat)} {τ : TEnv Γ}

theorem Cmp.var (x : Var Γ .nat) : Cmp S R τ (.var x) (τ.get x) := by
  intro _ r ρ v hr hρ h
  refine ⟨r, hr, AgreeOn.refl R r, ?_⟩
  have hv := Derives.var_iff.mp h
  rw [← envOf_get]
  exact hv.trans (hρ _ x)

theorem Cmp.nzero : Cmp S R τ .nzero .zero := by
  intro _ r ρ v hr _ h
  refine ⟨r, hr, AgreeOn.refl R r, ?_⟩
  exact Derives.nzero_iff.mp h

theorem Cmp.failed {t : KicsLean.N.L} : Cmp S R τ .failed t := by
  intro _ r ρ v hr _ h
  refine ⟨r, hr, AgreeOn.refl R r, ?_⟩
  rw [Derives.failed_iff.mp h]; exact .bot

theorem Cmp.succ {e : Tm Γ .nat} {t : KicsLean.N.L} (he : Cmp S R τ e t) :
    Cmp S R τ (.succ e) (.succ t) := by
  intro hτ r ρ v hr hρ h
  rcases Derives.succ_iff.mp h with rfl | ⟨u, rfl, hu⟩
  · exact ⟨r, hr, AgreeOn.refl R r, .bot⟩
  · obtain ⟨r', hr', ha, hle⟩ := he hτ r ρ u hr hρ hu
    exact ⟨r', hr', ha, .succ hle⟩

/-- The numeral above a approximate number (`⊥` read as zero). -/
def totN : {a : Cleap.Source.Ty} → Val a → Nat
  | _, .succ u => totN u + 1
  | _, _ => 0

-- By induction on `totN v`: recursion on `Val .nat` compiles through well-founded recursion,
-- which the audit of generated proofs rejects (step E3, C7).
theorem le_totN : ∀ (v : Val .nat), v ⊑ gval (num (totN v)) := by
  suffices ∀ k (v : Val .nat), totN v = k → v ⊑ gval (num k) from fun v => this _ v rfl
  intro k
  induction k with
  | zero => intro v hv; cases v with
    | bot => exact .bot
    | nzero => exact .nzero
    | succ u => exact absurd hv (Nat.succ_ne_zero _)
  | succ k ih => intro v hv; cases v with
    | bot => exact .bot
    | nzero => exact absurd hv.symm (Nat.succ_ne_zero _)
    | succ u => exact .succ (ih u (Nat.succ.inj hv))

/-- **Free**: the unknown's root takes a numeral above the derived value. -/
theorem Cmp.free {p : List Nat} (hS : S p = some (.data .nat)) (hp : p ∉ R) :
    Cmp S R τ .free (.hole (.prog p)) := by
  intro _ r ρ v hr _ _
  refine ⟨upd r p (num (totN v)), hr.upd_data hS _, upd_agree hp r _, ?_⟩
  show v ⊑ gval (upd r p (num (totN v)) p)
  rw [upd_self]; exact le_totN v

theorem le_nzero_eq : ∀ {w : Val .nat}, Val.nzero ⊑ w → w = .nzero
  | _, .nzero => rfl

theorem le_succ_eq : ∀ {u w : Val .nat}, Val.succ u ⊑ w → ∃ w', w = .succ w' ∧ u ⊑ w'
  | _, _, .succ h => ⟨_, rfl, h⟩

/-- **Let**: the body's bound terms add the bound term, which reads only `X ++ R`. -/
theorem Cmp.let_ (X : List (List Nat)) {e₁ : Tm Γ .nat} {e₂ : Tm (.nat :: Γ) .nat}
    {t₁ t₂ : KicsLean.N.L} (h₁ : Cmp S R τ e₁ t₁) (hs : Supp (X ++ R) t₁)
    (h₂ : Cmp S (X ++ R) (.cons t₁ τ) e₂ t₂) : Cmp S R τ (.let_ e₁ e₂) t₂ := by
  intro hτ r ρ v hr hρ h
  obtain ⟨u, hu, hv⟩ := Derives.let_iff.mp h
  obtain ⟨r₁, hr₁, ha₁, hle₁⟩ := h₁ hτ r ρ u hr hρ hu
  have hρ₁ : Env.Le (.cons u ρ) (envOf (val r₁) (.cons t₁ τ)) :=
    Env.Le.cons hle₁ (by rw [← envOf_agree ha₁ hτ]; exact hρ)
  obtain ⟨r₂, hr₂, ha₂, hle₂⟩ := h₂ ⟨hs, hτ.mono_append X⟩ r₁ _ v hr₁ hρ₁ hv
  exact ⟨r₂, hr₂, ha₁.trans ha₂.append_right, hle₂⟩

theorem choose_app {σ : Valuation} {i : ID} :
    ∀ {k : Nat}, k < 2 → σ i = .app k [] → choose σ i [0, 0] = some k
  | 0, _, h => by unfold choose; rw [h]; rfl
  | 1, _, h => by unfold choose; rw [h]; rfl

/-- **Choice**: the choice's root is set to the side the source takes, before the side runs. -/
theorem Cmp.choice {c : List Nat} (hS : S c = some .branch) (hc : c ∉ R) {e₁ e₂ : Tm Γ .nat}
    {a b : Unit → KicsLean.N.L} (h₁ : Cmp S (c :: R) τ e₁ (a ())) (h₂ : Cmp S (c :: R) τ e₂ (b ())) :
    Cmp S R τ (.choice e₁ e₂) (Cleap.choice2 (.prog c) a b) := by
  intro hτ r ρ v hr hρ h
  have side : ∀ (k : Nat), k < 2 → ∀ (e' : Tm Γ .nat) (t' : KicsLean.N.L),
      (∀ σ, choose σ (.prog c) [0, 0] = some k →
        pval σ (Cleap.choice2 (.prog c) a b) = pval σ t') →
      Cmp S (c :: R) τ e' t' → Derives ρ e' v →
      ∃ r', RootsOK S r' ∧ AgreeOn R r r' ∧ v ⊑ pval (val r') (Cleap.choice2 (.prog c) a b) := by
    intro k hk2 e' t' hsel hk hd
    let r₀ := upd r c (.app k [])
    have ha₀ : AgreeOn R r r₀ := upd_agree hc r _
    have hρ₀ : Env.Le ρ (envOf (val r₀) τ) := by rw [← envOf_agree ha₀ hτ]; exact hρ
    obtain ⟨r₁, hr₁, ha₁, hle⟩ := hk (hτ.mono_cons c) r₀ ρ v (hr.upd_branch hS _) hρ₀ hd
    refine ⟨r₁, hr₁, ha₀.trans ha₁.cons_right, ?_⟩
    have hcr : val r₁ (.prog c) = .app k [] :=
      (ha₁ c (List.mem_cons_self ..)).symm.trans (upd_self r c _)
    rw [hsel _ (choose_app hk2 hcr)]; exact hle
  rcases Derives.choice_iff.mp h with h | h
  · exact side 0 (by decide) e₁ (a ()) (fun σ hch => pval_choice_some σ _ hch) h₁ h
  · exact side 1 (by decide) e₂ (b ()) (fun σ hch => pval_choice_some σ _ hch) h₂ h

/-- The runtime operands of a source atom: each variable's bound term. -/
def opsOf (τ : TEnv Γ) : List (Int × Var Γ .nat) → List (Int × KicsLean.N.L)
  | [] => []
  | (c, x) :: ts => (c, τ.get x) :: opsOf τ ts

theorem opsRel_opsOf (σ : Valuation) (τ : TEnv Γ) :
    ∀ ts : List (Int × Var Γ .nat), OpsRel σ (envOf σ τ) ts (opsOf τ ts)
  | [] => .nil
  | (_, x) :: ts => .cons ⟨rfl, envOf_get σ τ x⟩ (opsRel_opsOf σ τ ts)

/-- **Atom guard**: the atom's operands are the bound terms of its variables, which the body
does not change. -/
theorem Cmp.atom {rel : Rel} {ts : List (Int × Var Γ .nat)} {k : Int} {e : Tm Γ .nat} {n : Nat}
    {s : KicsLean.Supply} {t : KicsLean.N.L} (he : Cmp S R τ e t) :
    Cmp S R τ (.guard (.atom rel ts k) e)
      (KicsLean.ensure.L n (KicsLean.linAtom s (relOf rel) (opsOf τ ts) k) t) := by
  intro hτ r ρ v hr hρ h
  rcases Derives.guard_iff.mp h with rfl | ⟨hc, hv⟩
  · exact ⟨r, hr, AgreeOn.refl R r, .bot⟩
  rcases Derives.atom_iff.mp hc with hb | ⟨-, s', hs, ht⟩
  · exact nomatch hb
  obtain ⟨r', hr', ha, hle⟩ := he hτ r ρ v hr hρ hv
  refine ⟨r', hr', ha, ?_⟩
  have hl : linVal (envOf (val r') τ) ts = some s' := by
    rw [← envOf_agree ha hτ]; exact Cleap.Source.linVal_le hρ hs
  rw [linVal_opsVal (opsRel_opsOf (val r') τ ts)] at hl
  have hb : btrue (val r') (KicsLean.linAtom s (relOf rel) (opsOf τ ts) k) = true :=
    (btrue_iff _ _).mpr ((KicsLean.linAtom_semA _ s _ _ k true).mpr
      ⟨rfl, s', hl, by rw [← test_relOf]; exact ht⟩)
  rw [pval_ensureL _ n t (KicsLean.linAtom_holeFree _ _ _ _), ite_eq_left hb]
  exact hle

/-- **Case** at fuel at least 1: the scrutinee's term reads only `X ++ R`, the branches' roots. -/
theorem Cmp.case (X : List (List Nat)) {s z : Tm Γ .nat} {f : Tm (.nat :: Γ) .nat} {n : Nat}
    {ts tz : KicsLean.N.L} {tf : KicsLean.N.L → KicsLean.N.L} (hs : Cmp S R τ s ts)
    (hts : Supp (X ++ R) ts) (hz : Cmp S (X ++ R) τ z tz)
    (hf : ∀ p, Cmp S (X ++ R) (.cons p τ) f (tf p)) :
    Cmp S R τ (.caseNat s z f) (PVal.caseL (n + 1) tz tf ts) := by
  intro hτ r ρ v hr hρ h
  rcases Derives.caseNat_iff.mp h with rfl | ⟨h₀, hv⟩ | ⟨u, h₀, hv⟩
  · exact ⟨r, hr, AgreeOn.refl R r, .bot⟩
  · obtain ⟨r₁, hr₁, ha₁, hle₁⟩ := hs hτ r ρ _ hr hρ h₀
    have hsel : csel (val r₁) ts = some none := csel_of_pval_zero _ (le_nzero_eq hle₁)
    have hρ₁ : Env.Le ρ (envOf (val r₁) τ) := by rw [← envOf_agree ha₁ hτ]; exact hρ
    obtain ⟨r₂, hr₂, ha₂, hle₂⟩ := hz (hτ.mono_append X) r₁ ρ v hr₁ hρ₁ hv
    refine ⟨r₂, hr₂, ha₁.trans ha₂.append_right, ?_⟩
    rw [csel_agree ha₂ hts] at hsel
    rw [caseL_sel_zero _ n tz tf hsel]; exact hle₂
  · obtain ⟨r₁, hr₁, ha₁, hle₁⟩ := hs hτ r ρ _ hr hρ h₀
    obtain ⟨w, hw, hu⟩ := le_succ_eq hle₁
    obtain ⟨p, hsel, hp⟩ := csel_of_pval_succ (AtomPaired.coherent_val r₁) hw
    have hsp : Supp (X ++ R) p := hts.csel hsel
    have hρ₁ : Env.Le (.cons u ρ) (envOf (val r₁) (.cons p τ)) :=
      Env.Le.cons (by rw [hp]; exact hu) (by rw [← envOf_agree ha₁ hτ]; exact hρ)
    obtain ⟨r₂, hr₂, ha₂, hle₂⟩ := hf p ⟨hsp, hτ.mono_append X⟩ r₁ _ v hr₁ hρ₁ hv
    refine ⟨r₂, hr₂, ha₁.trans ha₂.append_right, ?_⟩
    rw [csel_agree ha₂ hts] at hsel
    rw [caseL_sel_succ _ n tz tf hsel]; exact hle₂

/-! ## The completeness half of a pairing -/

theorem encNat_eq : ∀ b, AtomPaired.encNat b = Val.ofNat b
  | 0 => rfl
  | b + 1 => by show Val.succ _ = Val.succ _; rw [encNat_eq b]

theorem rootsOK_zero {S : KicsLean.TypingCtx} (hS : NatOnly S) : RootsOK S fun _ => num 0 :=
  fun p s hp => ⟨hS p s hp, 0, rfl⟩

/-- **`answersA_complete`.** If the program's run at some fuel is `Cmp`-related to `e` from the
empty environment, every observation is a joint answer. -/
theorem answersA_complete {S : KicsLean.TypingCtx} {e : Tm [] .nat}
    {P : KicsLean.Program KicsLean.N.L} {n : Nat} (hc : Cmp S [] .nil e (P n KicsLean.Supply.root))
    (hS : NatOnly S) {b : Nat} (h : Obs e (Val.ofNat b)) : KicsLean.answersA S P b := by
  obtain ⟨r', hr', -, hle⟩ := hc trivial (fun _ => num 0) .nil _ (rootsOK_zero hS)
    (fun _ x => nomatch x) h.2
  exact ⟨n, val r', AtomPaired.coherent_val r', wellTyped_val hr',
    (pval_iff _ _ b).mpr ((Total.ofNat b).le_eq hle).symm⟩

/-- **`paired_of`.** Soundness at every fuel and completeness at one give the pairing. -/
theorem paired_of {S : KicsLean.TypingCtx} {e : Tm [] .nat} {P : KicsLean.Program KicsLean.N.L}
    (hs : ∀ n σ, Coherent σ → Snd σ .nil e (P n KicsLean.Supply.root)) {n : Nat}
    (hc : Cmp S [] .nil e (P n KicsLean.Supply.root)) (hS : NatOnly S) :
    AtomPaired.SourceLevelA S e AtomPaired.encNat P := fun b => by
  rw [encNat_eq]
  exact ⟨answersA_complete hc hS, answersA_sound hs S⟩

/-! ## Pins -/

/-- info: 'Cleap.Bridge.PairComplete.Cmp.case' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cmp.case

/-- info: 'Cleap.Bridge.PairComplete.Cmp.atom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cmp.atom

/-- info: 'Cleap.Bridge.PairComplete.paired_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms paired_of

end PairComplete

end Cleap.Bridge
