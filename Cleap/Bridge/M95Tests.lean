import Cleap.Bridge.M95Reach

/-!
# Cleap.Bridge.M95Tests: tables at the bound, below it, and outside its hypotheses (step M95)

doc/TASK-LEAN-AFTER-867.md M95; doc/reports/REPORT-M95.md. The kernel runs the pivots here.
-/

open Cleap.Bridge.M30Bound (Eqn Tab start)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M57Bits (numbers)
open Cleap.Bridge.M87Exact
open Cleap.Bridge.M95Minors Cleap.Bridge.M95Bound Cleap.Bridge.M95Reach

namespace Cleap.Bridge.M95Tests

/-- The largest absolute number of a table. -/
def most (t : Tab) : Nat := (M57Bits.Tab.all t).foldl (fun m z => max m z.natAbs) 0

/-- The table after pivots, each at the equation with this place and at this column. `none` if there is no such equation or its entry is 0. -/
def run (t : Tab) : List (Nat × Nat) → Option Tab
  | [] => some t
  | (i, q) :: ps => match t.eqns[i]? with
    | none => none
    | some p => if p.entries.getD q 0 = 0 then none else run (t.pivot p q) ps

/-- **Every such run is one that the theorems speak of.** -/
theorem run_reach {place w : Nat} {first : Tab} : ∀ (ps : List (Nat × Nat)) {k : Nat} {t u : Tab}, Reach place w first k t → run t ps = some u →
    Reach place w first (k + ps.length) u
  | [], _, _, _, h, e => by cases e; exact h
  | (i, q) :: ps, k, t, u, h, e => by
    unfold run at e
    split at e
    · cases e
    · next p hp =>
      split at e
      · cases e
      · next ha =>
        have := run_reach ps (h.pivot (List.mem_of_getElem? hp) ha) e
        rw [List.length_cons, Nat.add_comm ps.length, ← Nat.add_assoc]; exact this

/-! ## Reached exactly -/

/-- Two unknowns. Each fact has numbers with the sum 7. -/
def tight : List (Src × Row) := [(.row 0, ([7, 0], 0)), (.row 1, ([0, 7], 0)), (.row 2, ([0, 0], 7))]

/-- **`L ^ (j + 1)` can't be made smaller.** No pivot: 7. One pivot: 49. Two: 343. -/
theorem tight_reached :
    most (start 2 tight) = 7 ^ 1 ∧ (run (start 2 tight) [(0, 0)]).map most = some (7 ^ 2) ∧ (run (start 2 tight) [(0, 0), (1, 1)]).map most = some (7 ^ 3) := by
  decide +kernel

theorem tight_honest : Honest 2 tight := by
  intro f hf
  cases hf with
  | head => exact ⟨rfl, fun _ _ e => nomatch e⟩
  | tail _ hf => cases hf with
    | head => exact ⟨rfl, fun _ _ e => nomatch e⟩
    | tail _ hf => cases hf with
      | head => exact ⟨rfl, fun _ _ e => nomatch e⟩
      | tail _ hf => cases hf

/-- **For a client**: whatever pivots are taken from these facts, and however many, no number is above 343. -/
theorem client {ps : List (Nat × Nat)} {u : Tab} (e : run (start 2 tight) ps = some u) : ∀ z ∈ M57Bits.Tab.all u, z.natAbs ≤ 343 := by
  intro z hz
  obtain ⟨h1, h2⟩ := start_sparse (L := 7) (place := 2) (w := 2) (run_reach ps .refl e) tight_honest (Nat.le_refl _) (by decide) (by decide)
  exact Nat.le_trans (h2 z hz) (pow_mono (Nat.succ_le_succ (Nat.le_trans h1 (Nat.min_le_right ..))) (by decide))

/-! ## The cases of the brief -/

/-- No pivot: `1! · B ^ 1`. -/
theorem none_yet {n w B : Nat} {facts : List (Src × Row)} (hf : Honest n facts) (hw : max w 1 ≤ B) (hB : ∀ f ∈ facts, f.2.2.natAbs ≤ B ∧ ∀ c ∈ f.2.1, c.natAbs ≤ B) :
    ∀ z ∈ M57Bits.Tab.all (start n facts), z.natAbs ≤ B := by
  intro z hz
  obtain ⟨h1, h2⟩ := start_dense (place := n) (.refl (w := w)) hf (Nat.le_refl _) hw hB
  have := h2 z hz
  rw [Nat.le_zero.mp (Nat.le_trans h1 (Nat.min_le_left ..))] at this
  rw [show factorial (0 + 1) * B ^ (0 + 1) = B by rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; exact Nat.one_mul B] at this
  exact this

/-- Two facts with the same numbers and a third one, which has a negative constant. -/
def copied : List (Src × Row) := [(.row 0, ([-2, 3], 1)), (.row 1, ([-2, 3], 1)), (.row 2, ([3, 5], -4))]

/-- **A negative entry, a copy, a denominator other than 1, and the way back.** The third pivot undoes the first two in part, and the numbers get smaller again:
the bound follows, because one unknown is solved for then, and not three. -/
theorem back :
    let at_ := fun ps => (run (start 2 copied) ps).map fun u => (u.den, most u, solved (start 2 copied) u)
    at_ [(0, 0)] = some (2, 19, 1) ∧ at_ [(0, 0), (2, 1)] = some (19, 19, 2) ∧ at_ [(0, 0), (2, 1), (2, 1)] = some (2, 19, 1) ∧
    at_ [(0, 0), (0, 0)] = some (1, 5, 0) ∧ at_ [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] = some (1, 5, 0) := by decide +kernel

/-- A first table with the denominator 3. The equation is `3 · slack + 4 a + 5 b = 6`. -/
def thirds : Tab := ⟨3, [.unknown 0, .unknown 1], [⟨.row 0, [4, 5], 6⟩]⟩

theorem thirds_first : First 3 thirds := by
  have one : ∀ {us : List (List Int)}, (∀ u ∈ us, u ∈ thirds.eqns.map numbers) → us ≠ [] → ∃ vs, us = [6, 4, 5] :: vs := fun {us} h ne => by
    cases us with
    | nil => exact absurd rfl ne
    | cons u us => cases h u (.head _) with
      | head => exact ⟨us, rfl⟩
      | tail _ h => cases h
  refine ⟨⟨by decide, fun r hr => ?_, fun n C S hS m => ?_⟩, rfl, by decide, fun r hr h => ?_⟩
  · cases hr with
    | head => rfl
    | tail _ h => cases h
  · -- All rows are the same one, so a product of two is 0.
    cases S with
    | nil => rw [show ([] : List (List Int)).length - 1 = 0 from rfl, Int.pow_zero]; exact Int.one_dvd _
    | cons u S => cases S with
      | nil => rw [show [u].length - 1 = 0 from rfl, Int.pow_zero]; exact Int.one_dvd _
      | cons v S =>
        obtain ⟨_, e⟩ := one hS (List.cons_ne_nil _ _)
        obtain ⟨_, e'⟩ := one (fun u h => hS u (.tail _ h)) (List.cons_ne_nil v S)
        cases (List.cons.inj e).1; cases (List.cons.inj e').1
        rw [show wedges n (([6, 4, 5] :: [6, 4, 5] :: S).map (view C)) m = 0 from twice n (view C [6, 4, 5]) (wedges n (S.map (view C))) m]
        exact Int.dvd_zero _
  · cases hr with
    | head => exact absurd h (by decide)
    | tail _ h => cases h

/-- **With a denominator `D` the bound is `D ^ j · |z| ≤ (j + 1)! · B ^ (j + 1)`.** Here `D = 3`, `B = 6` and `j ≤ 1` after one pivot. -/
theorem thirds_bound {q : Nat} (ha : ([4, 5] : List Int).getD q 0 ≠ 0) :
    ∀ r ∈ (thirds.pivot ⟨.row 0, [4, 5], 6⟩ q).eqns, ∀ z ∈ numbers r, 3 ^ solved thirds (thirds.pivot ⟨.row 0, [4, 5], 6⟩ q) * z.natAbs ≤
      factorial (solved thirds (thirds.pivot ⟨.row 0, [4, 5], 6⟩ q) + 1) * 6 ^ (solved thirds (thirds.pivot ⟨.row 0, [4, 5], 6⟩ q) + 1) :=
  (Reach.bound (place := 2) (w := 0) (.pivot .refl (List.mem_of_getElem? (i := 0) rfl) ha) thirds_first (by decide) (Size.dense _ 3 6 (by decide)) (by decide)
    (fun r hr i hi => by
      cases hr with
      | head => match i, hi with
        | 0, _ | 1, _ | 2, _ => decide
        | i + 3, h => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 3 i))
      | tail _ h => cases h) (by decide)).2.2

/-- A sum of step M41 on the way: `a + b` after one pivot. -/
theorem with_sum {u : Tab} (e : run (start 2 tight) [(0, 0)] = some u) :
    ∀ z ∈ M57Bits.Tab.all { u with eqns := u.eqns ++ [M41Pair.objective 2 u [(1, 0), (1, 1)]] }, z.natAbs ≤ 49 := by
  intro z hz
  have h := (run_reach (place := 2) (w := 2) [(0, 0)] .refl e).objective [(1, 0), (1, 1)] (by decide) (by decide)
  obtain ⟨h1, h2⟩ := start_sparse (L := 7) h tight_honest (Nat.le_refl _) (by decide) (by decide)
  exact Nat.le_trans (h2 z hz) (pow_mono (Nat.succ_le_succ (Nat.le_trans h1 (Nat.min_le_left ..))) (by decide))

/-! ## What the hypotheses are for -/

/-- **A name that lies.** These facts have the names of unknowns, but don't say `0 ≤ y`. After two pivots nothing counts as solved for, and the denominator is 25,
where the bound would be 5. So `Honest` can't be left out. -/
theorem lying :
    let facts : List (Src × Row) := [(.unknown 0, ([5, 0], 0)), (.unknown 1, ([0, 5], 0))]
    (run (start 2 facts) [(0, 0), (1, 1)]).map (fun u => (u.den, solved (start 2 facts) u)) = some (25, 0) := by decide +kernel

/-- **A heavy sum.** Without facts all is 1, and the sum `5 a` puts a 5 into the table. So the weight has to be in the bound. -/
theorem heavy : numbers (M41Pair.objective 1 (start 1 []) [(5, 0)]) = [0, -5] := by decide +kernel

/-- **A table from nowhere**, with the denominator 3 and rows of the sum 3. A pivot loses a remainder. The next one goes back, so nothing is solved for, and leaves a 4
where the bound is 3. So `Good` can't be left out either. -/
theorem nowhere :
    let t : Tab := ⟨3, [.unknown 0], [⟨.row 0, [-1], -2⟩, ⟨.row 1, [1], -2⟩]⟩
    (run t [(1, 0), (1, 0)]).map (fun u => (u.den, most u, solved t u)) = some (3, 4, 0) := by decide +kernel

end Cleap.Bridge.M95Tests

/-- info: 'Cleap.Bridge.M95Reach.start_dense' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M95Reach.start_dense

/-- info: 'Cleap.Bridge.M95Reach.start_sparse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M95Reach.start_sparse

/-- info: 'Cleap.Bridge.M95Reach.bound_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M95Reach.bound_reach
