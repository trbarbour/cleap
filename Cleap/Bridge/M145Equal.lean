import Cleap.Bridge.M113Look

/-!
# Cleap.Bridge.M145Equal: longer sums for the finder of `#logic_neg_find`, and when they can lose an answer (step M145, an experiment)

doc/TASK-LEAN-AFTER-1147.md M145; doc/reports/REPORT-M145.md. The command allows 1,024 bits for each table, 128 for each sum of the rounds and 256 for the last sum of a derivation. Here both sums may have more bits.

A sum of the rounds that is too long is left out, and the search goes on without its fact. **With a larger limit the fact is there**, and it may push out another one. So an answer could be lost, and no theorem excludes it. What is proved:

* `rounds_wider`: as long as no sum of the rounds was refused, a larger limit gives the same rounds: the same end, facts, steps, divisors and notes.
* `wider_keeps`, `run_keeps`: **an answer that was found without a refused sum of the rounds is still an answer** with larger limits for both sums. So only the requests with such a refusal have to be compared one by one.
-/

namespace Cleap.Bridge.M145Equal

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound (Tab start)
open Cleap.Bridge.M41Pair (Direction)
open Cleap.Bridge.M63Joined (Left walk)
open Cleap.Bridge.M83Sums (Engine Closed Held Met Place finish gated)
open Cleap.Bridge.M92Joint

variable {σ ν μ : Type} {E : Engine σ} {n : Nat} {gs : List Con} {c : Inner} {w : Notes ν μ} {r : Nat}

/-- No sum of the rounds was refused so far. -/
def Clear (a : Kept σ ν μ) : Prop := a.held.wide = none

section Stages

variable (hr : c.rounds ≤ r)
include hr

theorem add_wider {a : Kept σ ν μ} {p : Place} {ps : List (Int × Src)} {d : Row → Nat} (h : Clear (a.add E n gs c w p ps d)) :
    Clear a ∧ a.add E n gs { c with rounds := r } w p ps d = a.add E n gs c w p ps d := by
  unfold Clear at h ⊢
  rw [add_held] at h
  unfold Kept.add gated at *
  dsimp only at h ⊢
  by_cases k : M83Sums.estimate n gs (E.lines a.held.st) p ps ≤ c.rounds
  · rw [ite_eq_left k] at h
    rw [ite_eq_left k, ite_eq_left (Nat.le_trans k hr)]
    exact ⟨h, rfl⟩
  · rw [ite_eq_right k] at h
    dsimp only at h
    cases e : a.held.wide <;> rw [e] at h <;> cases h

theorem bounds_wider : ∀ (js : List Nat) (fuel : Nat) (t : Tab) (a : Kept σ ν μ), Clear (bounds E n gs c w js fuel t a).2.2 →
    Clear a ∧ bounds E n gs { c with rounds := r } w js fuel t a = bounds E n gs c w js fuel t a
  | [], _, _, _, h => ⟨h, rfl⟩
  | j :: js, fuel, t, a, h => by
    have step : ∀ (t : Tab) (a : Kept σ ν μ) (fuel : Nat),
        Clear (match visit n gs w t a with | (some r, a) => (some (.reply r), fuel, a) | (none, a) => bounds E n gs c w js fuel t a : Option (Out n gs) × Nat × Kept σ ν μ).2.2 →
        Clear a ∧ (match visit n gs w t a with | (some r, a) => (some (.reply r), fuel, a) | (none, a) => bounds E n gs { c with rounds := r } w js fuel t a : Option (Out n gs) × Nat × Kept σ ν μ) =
          (match visit n gs w t a with | (some r, a) => (some (.reply r), fuel, a) | (none, a) => bounds E n gs c w js fuel t a) := by
      intro t a fuel h
      have hv := (visit_plain (n := n) (gs := gs) (w := w) t a).2
      unfold Clear at h ⊢
      generalize visit n gs w t a = v at h hv ⊢
      obtain ⟨o, b⟩ := v
      cases o with
      | some => exact ⟨hv ▸ h, rfl⟩
      | none => have := bounds_wider js fuel t b h; exact ⟨hv ▸ this.1, this.2⟩
    unfold bounds at h ⊢
    dsimp only at h ⊢
    rw [show w.meter { c with rounds := r } = w.meter c from rfl]
    generalize (w.meter c).bound j fuel t a.tables = b at h ⊢
    match b, h with
    | .error (_, _), h => exact ⟨h, rfl⟩
    | .ok ((.spent, _), _), h => exact ⟨h, rfl⟩
    | .ok ((.unbounded t, fuel), s), h => exact step t { a with tables := s } fuel h
    | .ok ((.bounded t r', fuel), s), h =>
      have h1 := step _ _ _ h
      have h2 := add_wider hr h1.1
      refine ⟨h2.1, ?_⟩
      dsimp only
      rw [h2.2]; exact h1.2

theorem sums_wider : ∀ (ds : List Direction) (fuel : Nat) (t : Tab) (a : Kept σ ν μ), Clear (sums E n gs c w ds fuel t a).2.2 →
    Clear a ∧ sums E n gs { c with rounds := r } w ds fuel t a = sums E n gs c w ds fuel t a
  | [], _, _, _, h => ⟨h, rfl⟩
  | dir :: ds, fuel, t, a, h => by
    have step : ∀ (t : Tab) (a : Kept σ ν μ) (fuel : Nat),
        Clear (match visit n gs w t a with | (some r, a) => (some (.reply r), fuel, a) | (none, a) => sums E n gs c w ds fuel t a : Option (Out n gs) × Nat × Kept σ ν μ).2.2 →
        Clear a ∧ (match visit n gs w t a with | (some r, a) => (some (.reply r), fuel, a) | (none, a) => sums E n gs { c with rounds := r } w ds fuel t a : Option (Out n gs) × Nat × Kept σ ν μ) =
          (match visit n gs w t a with | (some r, a) => (some (.reply r), fuel, a) | (none, a) => sums E n gs c w ds fuel t a) := by
      intro t a fuel h
      have hv := (visit_plain (n := n) (gs := gs) (w := w) t a).2
      unfold Clear at h ⊢
      generalize visit n gs w t a = v at h hv ⊢
      obtain ⟨o, b⟩ := v
      cases o with
      | some => exact ⟨hv ▸ h, rfl⟩
      | none => have := sums_wider ds fuel t b h; exact ⟨hv ▸ this.1, this.2⟩
    unfold sums at h ⊢
    dsimp only at h ⊢
    rw [show w.meter { c with rounds := r } = w.meter c from rfl]
    split at h
    · rename_i k
      rw [ite_eq_left k, ite_eq_left k]
      generalize (w.meter c).bound n fuel _ _ = b at h ⊢
      match b, h with
      | .error (_, _), h => exact ⟨h, rfl⟩
      | .ok ((.spent, _), _), h => exact ⟨h, rfl⟩
      | .ok ((.unbounded t', fuel), s), h => exact step _ { note w (.objective t dir) a with tables := s } fuel h
      | .ok ((.bounded t' r', fuel), s), h =>
        have h1 := step _ _ _ h
        have h2 := add_wider hr h1.1
        refine ⟨h2.1, ?_⟩
        dsimp only
        rw [h2.2]; exact h1.2
    · rename_i k
      rw [ite_eq_right k, ite_eq_right k]; exact ⟨h, rfl⟩

theorem divisors_wider (s : Src) (row : Row) : ∀ (allow todo d : Nat) (a : Kept σ ν μ),
    Clear (M63Joined.divisors (fun a : Kept σ ν μ => E.idle a.held.st) (Kept.cut E n gs c w) s row allow todo d a).1 →
    Clear a ∧ M63Joined.divisors (fun a : Kept σ ν μ => E.idle a.held.st) (Kept.cut E n gs { c with rounds := r } w) s row allow todo d a =
      M63Joined.divisors (fun a : Kept σ ν μ => E.idle a.held.st) (Kept.cut E n gs c w) s row allow todo d a
  | _, 0, _, _, h => by unfold M63Joined.divisors at h ⊢; exact ⟨h, rfl⟩
  | 0, _ + 1, _, _, h => ⟨h, rfl⟩
  | allow + 1, todo + 1, d, a, h => by
    unfold M63Joined.divisors at h ⊢
    by_cases hs : E.idle a.held.st = true
    · rw [ite_eq_left hs] at h
      rw [ite_eq_left hs, ite_eq_left hs]; exact ⟨h, rfl⟩
    · rw [ite_eq_right hs] at h
      rw [ite_eq_right hs, ite_eq_right hs]
      have h1 := divisors_wider s row allow todo (d + 1) _ h
      have h2 := add_wider hr h1.1
      exact ⟨h2.1, by rw [show Kept.cut E n gs { c with rounds := r } w a _ = Kept.cut E n gs c w a _ from h2.2]; exact h1.2⟩

theorem walk_wider : ∀ (facts : List (Src × Row)) (allow : Nat) (a : Kept σ ν μ),
    Clear (walk (fun a : Kept σ ν μ => E.idle a.held.st) (Kept.cut E n gs c w) facts allow a).1 →
    Clear a ∧ walk (fun a : Kept σ ν μ => E.idle a.held.st) (Kept.cut E n gs { c with rounds := r } w) facts allow a =
      walk (fun a : Kept σ ν μ => E.idle a.held.st) (Kept.cut E n gs c w) facts allow a
  | [], _, _, h => ⟨h, rfl⟩
  | (s, row) :: facts, allow, a, h => by
    unfold walk at h ⊢
    have h1 := divisors_wider (E := E) (n := n) (gs := gs) (w := w) hr s row allow (M46Allow.largest row - 1) 2 a
    generalize M63Joined.divisors (fun a : Kept σ ν μ => E.idle a.held.st) (Kept.cut E n gs c w) s row allow (M46Allow.largest row - 1) 2 a = e at h h1 ⊢
    obtain ⟨b, l, m⟩ := e
    cases m with
    | some => have := h1 h; rw [this.2]; exact ⟨this.1, rfl⟩
    | none =>
      have h2 := walk_wider facts l b h
      have := h1 h2.1
      rw [this.2]; exact ⟨this.1, h2.2⟩

/-- **As long as no sum of the rounds was refused, a larger limit for them changes nothing**: not the end, the facts, the work or the notes. A refused table is no exception. -/
theorem rounds_wider : ∀ (k fuel allow : Nat) (left : Option Left) (a : Kept σ ν μ), Clear (rounds E n gs c w k fuel allow left a).last →
    Clear a ∧ rounds E n gs { c with rounds := r } w k fuel allow left a = rounds E n gs c w k fuel allow left a
  | 0, _, _, _, _, h => ⟨h, rfl⟩
  | k + 1, fuel, allow, left, a, h => by
    unfold rounds at h ⊢
    rw [show w.meter { c with rounds := r } = w.meter c from rfl]
    generalize (w.meter c).solve fuel (start n (E.facts a.held.st)) a.tables = b at h ⊢
    match b, h with
    | .error (_, _), h => exact ⟨h, rfl⟩
    | .ok ((.spent, _), _), h => exact ⟨h, rfl⟩
    | .ok ((.clash _ _, _), _), h => exact ⟨h, rfl⟩
    | .ok ((.reached t, fuel), s), h =>
      dsimp only at h ⊢
      have hv : (visit n gs w t { a with tables := s }).2.held = a.held := (visit_plain t _).2
      generalize visit n gs w t { a with tables := s } = v at h hv ⊢
      obtain ⟨o, b⟩ := v
      have hv : b.held = a.held := hv
      have back : Clear b → Clear a := fun h => by unfold Clear at h ⊢; rw [← hv]; exact h
      cases o with
      | some => exact ⟨back h, rfl⟩
      | none =>
        dsimp only at h ⊢
        have hb := bounds_wider (E := E) (n := n) (gs := gs) (w := w) hr (List.range n) fuel t b
        generalize bounds E n gs c w (List.range n) fuel t b = x at h hb ⊢
        obtain ⟨o, f, b⟩ := x
        cases o with
        | some => have := hb h; rw [this.2]; exact ⟨back this.1, rfl⟩
        | none =>
          dsimp only at h hb ⊢
          have hs := sums_wider (E := E) (n := n) (gs := gs) (w := w) hr E.dirs f t b
          generalize sums E n gs c w E.dirs f t b = x at h hs ⊢
          obtain ⟨o, f, d⟩ := x
          cases o with
          | some =>
            have h1 := hs h
            have h2 := hb h1.1
            rw [h2.2]; dsimp only; rw [h1.2]; exact ⟨back h2.1, rfl⟩
          | none =>
            dsimp only at h hs ⊢
            have hw := walk_wider (E := E) (n := n) (gs := gs) (w := w) hr (E.facts a.held.st) allow d
            generalize walk (fun a : Kept σ ν μ => E.idle a.held.st) (Kept.cut E n gs c w) (E.facts a.held.st) allow d = x at h hw ⊢
            have ho : Clear x.1 := by
              split at h
              · exact h
              · exact (rounds_wider k f _ _ _ h).1
            have h1 := hw ho
            have h2 := hs h1.1
            have h3 := hb h2.1
            refine ⟨back h3.1, ?_⟩
            rw [h3.2]; dsimp only
            rw [h2.2]; dsimp only
            rw [h1.2]
            by_cases hn : E.same x.1.held.st a.held.st = true
            · rw [ite_eq_left hn, ite_eq_left hn]
            · rw [ite_eq_right hn] at h
              rw [ite_eq_right hn, ite_eq_right hn]
              exact (rounds_wider k f _ _ _ h).2

end Stages

/-! ## The last sum and its replay -/

theorem finish_wider {b f b' f' : Nat} (hb : b ≤ b') (hf : f ≤ f') {lines : List Line} {m : Met n gs} {x : M51Retire.Found n gs}
    (h : finish (some b) (some f) lines m = .said x) : finish (some b') (some f') lines m = .said x := by
  cases m with
  | reply | archive => exact h
  | clash parts =>
    unfold finish at h ⊢
    dsimp only at h ⊢
    split at h
    · rename_i hw
      rw [ite_eq_left (Nat.le_trans hw hf)]
      split at h
      · exact M83Sums.replay_more (a := some (max b f)) (b := some (max b' f')) (show max b f ≤ max b' f' by omega) h
      · exact h
    · cases h

/-! ## The finder -/

/-- The limits with more bits for both sums. The tables keep theirs. -/
def wider (lim : Limits) (r f : Nat) : Limits := { lim with caps := { lim.caps with rounds := r, final := f } }

variable {lim : Limits} {s : ν} {e : μ} {f : Nat}

theorem told_wider (hr : lim.caps.rounds ≤ r) (hf : lim.caps.final ≤ f) {x : End n gs σ ν μ} (h : (x.told E lim.caps).answers = true) :
    (x.told E (wider lim r f).caps).answers = true := by
  unfold End.told at h ⊢
  generalize x.way = o at h ⊢
  cases o with
  | table => exact h
  | met m =>
    dsimp only at h ⊢
    cases k : finish (some lim.caps.rounds) (some lim.caps.final) (E.lines x.enter.held.st) m with
    | wide => rw [k] at h; cases h
    | said g => rw [show finish (some (wider lim r f).caps.rounds) (some (wider lim r f).caps.final) _ m = _ from finish_wider hr hf k]; rw [k] at h; exact h

/-- No sum of the rounds was refused, in either half that ran. -/
def clear (x : Result n gs ν μ) : Bool := x.first.ending.last.held.wide.isNone && match x.second with | some b => b.ending.last.held.wide.isNone | none => true

/-- **An answer that was found without a refused sum of the rounds is still an answer** with larger limits for the sums. -/
theorem wider_keeps (hr : lim.caps.rounds ≤ r) (hf : lim.caps.final ≤ f) (hc : clear (M92Joint.find n gs lim w s e) = true) (h : (M92Joint.find n gs lim w s e).found.answers = true) :
    (M92Joint.find n gs (wider lim r f) w s e).found.answers = true := by
  have hc1 : (firstPart n gs lim w s e).ending.last.held.wide = none := by
    unfold M92Joint.find at hc
    dsimp only at hc
    split at hc <;> exact Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp hc).1
  have e1 : (firstPart n gs (wider lim r f) w s e).ending = (firstPart n gs lim w s e).ending := (rounds_wider hr _ _ _ _ _ hc1).2
  have t1 : (firstPart n gs lim w s e).told.answers = true → (firstPart n gs (wider lim r f) w s e).told.answers = true := fun h => by
    show ((firstPart n gs (wider lim r f) w s e).ending.told _ _).answers = true
    rw [e1]; exact told_wider hr hf h
  unfold M92Joint.find at h hc ⊢
  dsimp only at h hc ⊢
  by_cases hb : (firstPart n gs (wider lim r f) w s e).told.answers = true
  · rw [ite_eq_left hb]; exact (one_answers _).trans hb
  · have ha : ¬ (firstPart n gs lim w s e).told.answers = true := fun ha => hb (t1 ha)
    rw [ite_eq_right ha] at h hc
    rw [ite_eq_right hb]
    refine (two_answers ..).trans ?_
    have h := (two_answers ..).symm.trans h
    have hc2 := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp hc).2
    have e2 : (laterPart n gs (wider lim r f) w (firstPart n gs (wider lim r f) w s e)).ending = (laterPart n gs lim w (firstPart n gs lim w s e)).ending := by
      unfold laterPart
      dsimp only
      rw [e1]
      exact (rounds_wider hr _ _ _ _ _ hc2).2
    show ((laterPart n gs (wider lim r f) w (firstPart n gs (wider lim r f) w s e)).ending.told _ _).answers = true
    rw [e2]; exact told_wider hr hf h

/-- The same for step M113's finder, which `#logic_neg_find` runs. Its reply says itself whether the premise holds. -/
theorem run_keeps (hr : lim.caps.rounds ≤ r) (hf : lim.caps.final ≤ f) (hc : clear (M113Look.run n gs lim) = true) (h : (M113Look.run n gs lim).found.answers = true) :
    (M113Look.run n gs (wider lim r f)).found.answers = true := by
  rw [M113Look.run_same] at hc h ⊢
  exact wider_keeps hr hf hc h

end Cleap.Bridge.M145Equal
