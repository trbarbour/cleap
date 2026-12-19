import Cleap.Bridge.RecSupply

/-!
# Cleap.Bridge.ReachSupp: support over reachable alternatives, beside `Supp` (step V10.3)

doc/TASK-V10.md H6, L5, L6. `PairComplete.Supp`'s choice case asks every alternative index to be
supported, `∀ k, Supp R (alts k)`, including the indices past `ars.length` that no decision
selects (`choose` returns an index below `ars.length`, `choose_lt`). This module adds
`SuppR`, whose choice case ranges over `k < ars.length` only. `Supp` is unchanged.

* **L5**: `Supp` implies `SuppR` (`Supp.toR`); on a term whose choices have no out-of-range
  alternative other than `fail` (`TailFail`), they agree (`SuppR.toSupp`).
* **L6**, each consumer selects an in-range alternative before the others are discarded:
  1. the selection under a valuation (`pval_agreeR`, `csel_agreeR`, from `choose_lt`);
  2. the case rule's two uses of the scrutinee's support (`sel_moveR`, `SuppR.csel`, the
     reachable forms of `CaseRecIndexed.sel_move` and `sel_pred_supp`);
  3. the recursion rule: the recursion over a choice is the recursion over the selected, in-range
     alternative (`pval_recLS_choice`), and keeps reachable support alternative by alternative
     (`SuppR.recLS_choice`).

No rule moves to `SuppR` in this step (H6: a rule moves only with these proofs, in the step after).
-/

namespace Cleap.Bridge

namespace ReachSupp

open Cleap.Source (Val)
open KicsLean (Valuation ID GTerm choose Supply)
open Cleap.Tests.AtomSurface (val)
open PVal PairComplete PairRec AllocRec

/-- **Reachable support**: `Supp` with the choice case over in-range alternatives only. -/
inductive SuppR (R : List (List Nat)) : KicsLean.N.L → Prop
  | zero : SuppR R .zero
  | succ {x : KicsLean.N.L} : SuppR R x → SuppR R (.succ x)
  | choice {i : ID} {ars : List Nat} {alts : Nat → KicsLean.N.L} :
      rootOf i ∈ R → (∀ k, k < ars.length → SuppR R (alts k)) → SuppR R (.choice i ars alts)
  | fail : SuppR R .fail
  | hole {i : ID} : rootOf i ∈ R → SuppR R (.hole i)
  | guard {g : ID} {c : KicsLean.Constraint} {x : KicsLean.N.L} :
      csupp R c → SuppR R x → SuppR R (.guard g c x)
  | cut : SuppR R .cut

/-! ## Monotonicity in the read set -/

theorem dsupp_sub {R L : List (List Nat)} (h : ∀ c ∈ R, c ∈ L) :
    ∀ {d : KicsLean.Decision}, dsupp R d → dsupp L d
  | .ctor _ _, _ => trivial
  | .alias _, hd => h _ hd

theorem bsupp_sub {R L : List (List Nat)} (h : ∀ c ∈ R, c ∈ L) :
    ∀ {bs : KicsLean.Binds}, bsupp R bs → bsupp L bs
  | [], _ => trivial
  | (_, _) :: _, ⟨h1, h2, h3⟩ => ⟨h _ h1, dsupp_sub h h2, bsupp_sub h h3⟩

theorem tsupp_sub {R L : List (List Nat)} (h : ∀ c ∈ R, c ∈ L) :
    ∀ {ts : List (ID × Int)}, tsupp R ts → tsupp L ts
  | [], _ => trivial
  | (_, _) :: _, ⟨h1, h2⟩ => ⟨h _ h1, tsupp_sub h h2⟩

theorem csupp_sub {R L : List (List Nat)} (h : ∀ c ∈ R, c ∈ L) :
    ∀ {c : KicsLean.Constraint}, csupp R c → csupp L c
  | .bind _, hc => bsupp_sub h hc
  | .atom _, hc => tsupp_sub h hc

/-- `Supp` is monotone in its list, by membership. -/
theorem Supp.sub {R L : List (List Nat)} (h : ∀ c ∈ R, c ∈ L) :
    ∀ {t : KicsLean.N.L}, Supp R t → Supp L t
  | _, .zero => .zero
  | _, .succ hx => .succ (Supp.sub h hx)
  | _, .choice hi ha => .choice (h _ hi) fun k => Supp.sub h (ha k)
  | _, .fail => .fail
  | _, .hole hi => .hole (h _ hi)
  | _, .guard hc hx => .guard (csupp_sub h hc) (Supp.sub h hx)
  | _, .cut => .cut

theorem SuppR.sub {R L : List (List Nat)} (h : ∀ c ∈ R, c ∈ L) :
    ∀ {t : KicsLean.N.L}, SuppR R t → SuppR L t
  | _, .zero => .zero
  | _, .succ hx => .succ (SuppR.sub h hx)
  | _, .choice hi ha => .choice (h _ hi) fun k hk => SuppR.sub h (ha k hk)
  | _, .fail => .fail
  | _, .hole hi => .hole (h _ hi)
  | _, .guard hc hx => .guard (csupp_sub h hc) (SuppR.sub h hx)
  | _, .cut => .cut

/-! ## L5: `Supp` implies `SuppR`; they agree without out-of-range alternatives -/

/-- **L5 (1).** Every supported term has reachable support. -/
theorem Supp.toR {R : List (List Nat)} : ∀ {t : KicsLean.N.L}, Supp R t → SuppR R t
  | _, .zero => .zero
  | _, .succ hx => .succ (Supp.toR hx)
  | _, .choice hi ha => .choice hi fun k _ => Supp.toR (ha k)
  | _, .fail => .fail
  | _, .hole hi => .hole hi
  | _, .guard hc hx => .guard hc (Supp.toR hx)
  | _, .cut => .cut

/-- A term whose choices have no out-of-range alternative but `fail`. -/
inductive TailFail : KicsLean.N.L → Prop
  | zero : TailFail .zero
  | succ {x : KicsLean.N.L} : TailFail x → TailFail (.succ x)
  | choice {i : ID} {ars : List Nat} {alts : Nat → KicsLean.N.L} :
      (∀ k, k < ars.length → TailFail (alts k)) → (∀ k, ars.length ≤ k → alts k = .fail) →
        TailFail (.choice i ars alts)
  | fail : TailFail .fail
  | hole {i : ID} : TailFail (.hole i)
  | guard {g : ID} {c : KicsLean.Constraint} {x : KicsLean.N.L} : TailFail x →
      TailFail (.guard g c x)
  | cut : TailFail .cut

/-- **L5 (2).** On a term with no out-of-range alternative but `fail`, reachable support is
support. -/
theorem SuppR.toSupp {R : List (List Nat)} :
    ∀ {t : KicsLean.N.L}, TailFail t → SuppR R t → Supp R t
  | _, .zero, _ => .zero
  | _, .succ ht, .succ hx => .succ (SuppR.toSupp ht hx)
  | _, .choice (ars := ars) ht hf, .choice hi ha => .choice hi fun k => by
      by_cases hk : k < ars.length
      · exact SuppR.toSupp (ht k hk) (ha k hk)
      · rw [hf k (Nat.le_of_not_lt hk)]; exact .fail
  | _, .fail, _ => .fail
  | _, .hole, .hole hi => .hole hi
  | _, .guard ht, .guard hc hx => .guard hc (SuppR.toSupp ht hx)
  | _, .cut, _ => .cut

theorem supp_iff_suppR {R : List (List Nat)} {t : KicsLean.N.L} (ht : TailFail t) :
    Supp R t ↔ SuppR R t :=
  ⟨Supp.toR, SuppR.toSupp ht⟩

/-! ## L6 (1): the selection under a valuation is in range -/

/-- A decision selects an index below the arity list's length. -/
theorem choose_lt {σ : Valuation} {i : ID} {ars : List Nat} {k : Nat}
    (h : choose σ i ars = some k) : k < ars.length := by
  unfold choose at h
  split at h
  · cases h; rename_i h; exact (List.getElem?_eq_some_iff.mp h).1
  · cases h

/-- **L6 (1).** A term with reachable support has the same value under agreeing root
assignments: the selection reads only an in-range alternative. -/
theorem pval_agreeR {R : List (List Nat)} {r r' : List Nat → GTerm} (hR : AgreeOn R r r') :
    ∀ {t : KicsLean.N.L}, SuppR R t → pval (val r) t = pval (val r') t
  | _, .zero => rfl
  | _, .succ h => by show Val.succ _ = Val.succ _; rw [pval_agreeR hR h]
  | .choice i ars alts, .choice hi ha => by
    rw [pval.eq_3, pval.eq_3, choose_agree (hR _ hi) ars]
    cases hc : choose (val r') i ars with
    | none => rfl
    | some k => exact pval_agreeR hR (ha k (choose_lt hc))
  | _, .fail => rfl
  | .hole i, .hole hi => by show gval _ = gval _; rw [val_agree i (hR _ hi)]
  | .guard _ (.bind bs) _, .guard hc hx => by
    rw [pval.eq_6, pval.eq_6, holds_agree hR hc, pval_agreeR hR hx]
  | .guard _ (.atom a) _, .guard hc hx => by
    rw [pval.eq_7, pval.eq_7, truth_agree hR hc, pval_agreeR hR hx]
  | _, .cut => rfl

/-- **L6 (1), the selection.** A term with reachable support selects the same branch under
agreeing root assignments. -/
theorem csel_agreeR {R : List (List Nat)} {r r' : List Nat → GTerm} (hR : AgreeOn R r r') :
    ∀ {t : KicsLean.N.L}, SuppR R t → csel (val r) t = csel (val r') t
  | _, .zero => rfl
  | _, .succ _ => rfl
  | .choice i ars alts, .choice hi ha => by
    rw [csel.eq_3, csel.eq_3, choose_agree (hR _ hi) ars]
    cases hc : choose (val r') i ars with
    | none => rfl
    | some k => exact csel_agreeR hR (ha k (choose_lt hc))
  | _, .fail => rfl
  | .hole i, .hole hi => by rw [csel.eq_5, csel.eq_5, val_agree i (hR _ hi)]
  | .guard _ (.bind bs) _, .guard hc hx => by
    rw [csel.eq_6, csel.eq_6, holds_agree hR hc, csel_agreeR hR hx]
  | .guard _ (.atom a) _, .guard hc hx => by
    rw [csel.eq_7, csel.eq_7, truth_agree hR hc, csel_agreeR hR hx]
  | _, .cut => rfl

/-! ## L6 (2): the case rule -/

/-- **L6 (2a).** The case rule's move of the selection (`CaseRecIndexed.sel_move`) from reachable
support. -/
theorem sel_moveR {P : List (List Nat)} {r₁ r₂ : List Nat → GTerm} (ha : AgreeOn P r₁ r₂)
    {t : KicsLean.N.L} (ht : SuppR P t) {o : Option KicsLean.N.L} (h : csel (val r₁) t = some o) :
    csel (val r₂) t = some o := by
  rw [← csel_agreeR ha ht]; exact h

/-- **L6 (2b).** The predecessor that a term with reachable support selects has reachable
support (`CaseRecIndexed.sel_pred_supp`): the selection takes an in-range alternative. -/
theorem SuppR.csel {R : List (List Nat)} {σ : Valuation} :
    ∀ {t p : KicsLean.N.L}, SuppR R t → csel σ t = some (some p) → SuppR R p
  | _, _, .zero, h => nomatch h
  | _, _, .succ hx, h => by cases h; exact hx
  | .choice i ars alts, _, .choice _ ha, h => by
    rw [csel.eq_3] at h
    cases hc : choose σ i ars with
    | none => rw [hc] at h; cases h
    | some k => rw [hc] at h; exact SuppR.csel (ha k (choose_lt hc)) h
  | _, _, .fail, h => nomatch h
  | .hole i, _, .hole hi, h => by
    obtain ⟨_, _, rfl⟩ := csel_hole_succ h
    exact .hole hi
  | .guard _ (.bind bs) _, _, .guard _ hx, h => by
    rw [csel.eq_6] at h
    cases hb : (KicsLean.Constraint.bind bs).holds σ
    · rw [hb] at h; cases h
    · rw [hb, if_pos rfl] at h; exact SuppR.csel hx h
  | .guard _ (.atom a) _, _, .guard _ hx, h => by
    rw [csel.eq_7] at h
    cases hb : a.truth σ
    · rw [hb] at h; cases h
    · rw [hb, if_pos rfl] at h; exact SuppR.csel hx h
  | _, _, .cut, h => nomatch h

/-! ## L6 (3): the recursion rule -/

/-- **L6 (3a).** The recursion over a choice, under a valuation, is the recursion over the
selected alternative, whose index is in range. -/
theorem pval_recLS_choice (σ : Valuation) (tz : Nat → KicsLean.N.L) (st : StepS) (n : Nat)
    (s : Supply) {i : ID} {ars : List Nat} {alts : Nat → KicsLean.N.L} {k : Nat}
    (hc : choose σ i ars = some k) :
    k < ars.length ∧ pval σ (recLS tz st n s (.choice i ars alts)) =
      pval σ (recLS tz st n s (alts k)) := by
  refine ⟨choose_lt hc, ?_⟩
  rw [recLS_choice, pval_choice_some σ _ hc]

/-- **L6 (3b).** The recursion over a choice keeps reachable support from its in-range
alternatives alone: unreachable alternatives of the scrutinee are never read. -/
theorem SuppR.recLS_choice {L : List (List Nat)} (tz : Nat → KicsLean.N.L) (st : StepS) (n : Nat)
    (s : Supply) {i : ID} {ars : List Nat} {alts : Nat → KicsLean.N.L} (hi : rootOf i ∈ L)
    (ha : ∀ k, k < ars.length → SuppR L (recLS tz st n s (alts k))) :
    SuppR L (recLS tz st n s (.choice i ars alts)) := by
  rw [AllocRec.recLS_choice]
  exact .choice hi ha

end ReachSupp

end Cleap.Bridge
