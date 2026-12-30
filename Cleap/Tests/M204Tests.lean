import Cleap.Bridge.M204Bound

/-!
# Cleap.Tests.M204Tests: the search for a bound ends, and what that depends on (step M204)

doc/TASK-LEAN-AFTER-1508.md M204; doc/reports/REPORT-M204.md. Three tables here come back to themselves: one where a constant is negative, and two with another order. The kernel checks every table on the way.
-/

namespace Cleap.Tests.M204Tests

open Cleap.Bridge.M23Round (Src)
open Cleap.Bridge.M25Box (Row)
open Cleap.Bridge.M29Range (consOf)
open Cleap.Bridge.M30Bound (Tab Eqn State Src.before start)
open Cleap.Bridge.M160Replay (Wide)
open Cleap.Bridge.M187Enough (opening opening_told opening_length)
open Cleap.Bridge.M204Bound

deriving instance DecidableEq for Eqn, Tab

/-- The first table for some rows. -/
def table (n : Nat) (rows : List Row) : Tab := start n (opening rows).facts

/-! ## A client

`x + y ≤ 4`, `x ≤ 3 + y`: how large is `x`? -/

def rows : List Row := [([1, 1], -4), ([1, -1], -3)]

theorem rows_wide : Wide 2 rows := by decide

/-- What a reply says, without its table: the constant and the denominator. -/
def reply (x : Cleap.Bridge.M30Bound.Best × Nat) : Option (Int × Int) × Nat := match x with
  | (.bounded t r, k) => (some (r.const, t.den), k)
  | (.unbounded _, k) => (none, k)
  | (.spent, _) => (none, 0)

/-- At most 7 / 2, in 2 of 10 steps. -/
theorem most : reply ((table 2 rows).bound 0 10) = (some (7, 2), 8) := by decide +kernel

/-- The first corner of the round. All constants are 0 or more, so it is the first table itself. -/
theorem stand : Stand 2 (consOf rows) (opening rows) (table 2 rows) :=
  .settle (opening_told rows_wide) (fuel := 0) (left := 0) (by rw [Cleap.Bridge.M187Enough.settle_eq]; rfl)

/-- **Nothing of the search was run for this**: with 5 steps it isn't stopped, for either unknown, because there are 6 ways to choose 2 of 4 names. -/
theorem ends (j left : Nat) : (table 2 rows).bound j 5 ≠ (.spent, left) := stand.bound_ends (by decide) left

/-- **The same for a sum**, here `x - y`. -/
theorem sum_ends (left : Nat) : (withSum 2 (table 2 rows) [(1, 0), (-1, 1)]).bound 2 9 ≠ (.spent, left) := stand.sum_ends _ (by decide) (by decide) left

/-- What suffices, for some numbers of unknowns and facts. Step M187's number for the first is 1,024. -/
example : [(3, 7), (4, 9), (5, 8), (6, 10)].map (fun (n, facts) => choose (n + facts) n) = [120, 715, 1287, 8008] := by decide +kernel

/-! ## Unusual tables -/

/-- **Equal ratios**: `x ≤ 2` twice, and `x + y ≤ 2`. The first row leaves. -/
example : (stops (table 2 [([1, 0], -2), ([1, 0], -2), ([1, 1], -2)]) 0).map (·.owner) = some (.row 0) := by decide +kernel

/-- **No progress**: `x ≤ y`, `y ≤ x` and `x ≤ 3`. The first step changes no number, and the search goes on to the bound. -/
example : reply ((table 2 [([1, -1], 0), ([-1, 1], 0), ([1, 0], -3)]).bound 0 10) = (some (3, 1), 8) := by decide +kernel

/-- **A bound of 0**, where every step has the constant 0. -/
example : reply ((table 2 [([1, 1], 0), ([1, -1], 0)]).bound 0 10) = (some (0, 1), 9) := by decide +kernel

/-- **No row that can leave**: `x ≤ y` alone, so there is no bound. -/
example : reply ((table 2 [([1, -1], 0)]).bound 0 10) = (none, 9) := by decide +kernel

/-- An unknown in no row, and a name that the table doesn't have. -/
example : [1, 5].map (fun j => reply ((table 2 [([1, 0], -3)]).bound j 10)) = [(none, 10), (none, 10)] := by decide +kernel

/-! ## Around in a circle -/

/-- One step of `Tab.bound`. -/
def step (j : Nat) (t : Tab) : Option Tab := (grows j t).bind fun q => (stops t q).map fun p => t.pivot p q

theorem step_zero {j : Nat} {t u : Tab} (h : step j t = some u) : t.bound j 0 = (.spent, 0) := by
  obtain ⟨q, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p, h2, _⟩ := Option.map_eq_some_iff.mp h
  rw [bound_eq, h1]; dsimp only; rw [h2]

theorem step_succ {j : Nat} {t u : Tab} (h : step j t = some u) (fuel : Nat) : t.bound j (fuel + 1) = u.bound j fuel := by
  obtain ⟨q, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p, h2, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [bound_eq, h1]; dsimp only; rw [h2]

def again (f : Tab → Option Tab) : Nat → Tab → Option Tab
  | 0, t => some t
  | k + 1, t => (f t).bind (again f k)

/-- A table that comes back is stopped by every limit. -/
theorem forever {j k : Nat} {t : Tab} (h : again (step j) (k + 1) t = some t) : ∀ fuel, t.bound j fuel = (.spent, 0) := by
  have walk : ∀ (k : Nat) {t u : Tab}, again (step j) k t = some u → ∀ fuel, (fuel < k → t.bound j fuel = (.spent, 0)) ∧ (k ≤ fuel → t.bound j fuel = u.bound j (fuel - k)) := by
    intro k
    induction k with
    | zero => intro t u h fuel; cases h; exact ⟨nofun, fun _ => rfl⟩
    | succ k ih =>
      intro t u h fuel
      obtain ⟨v, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      cases fuel with
      | zero => exact ⟨fun _ => step_zero h1, nofun⟩
      | succ fuel =>
        rw [step_succ h1, Nat.succ_sub_succ]
        exact ⟨fun l => (ih h2 fuel).1 (Nat.lt_of_succ_lt_succ l), fun l => (ih h2 fuel).2 (Nat.le_of_succ_le_succ l)⟩
  intro fuel
  induction fuel using Nat.strongRecOn with
  | _ fuel ih =>
    rcases Nat.lt_or_ge fuel (k + 1) with l | l
    · exact (walk _ h fuel).1 l
    · rw [(walk _ h fuel).2 l]; exact ih _ (by omega)

/-- **The premise is needed.** Four of these five rows don't hold where all unknowns are 0. -/
def broken : Tab := table 4 [([2, 2, 0, -1], 2), ([2, 2, 2, -2], 1), ([-1, -2, 2, 2], 2), ([-2, -1, 0, -1], -2), ([2, -2, 2, 1], -1)]

/-- **From there the command's own rule goes round in a circle** of 6 tables, after one step. So no limit is enough. -/
theorem broken_never (fuel : Nat) : broken.bound 3 fuel = (.spent, 0) := by
  have h : ((step 3 broken).bind fun t => (again (step 3) 6 t).map (decide <| t = ·)) = some true := by decide +kernel
  obtain ⟨t, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨u, h2, h⟩ := Option.map_eq_some_iff.mp h
  obtain rfl : t = u := of_decide_eq_true h
  cases fuel with
  | zero => exact step_zero h1
  | succ fuel => rw [step_succ h1]; exact forever h2 fuel

/-- The finder never asks there: `Tab.settle` comes first. Here it finds a contradiction. -/
example : (match broken.settle 10 with | (.clash .., k) => some k | _ => none) = some 9 := by decide +kernel

/-! ## Another order

`Tab.bound` takes the first name of the columns that help, and the first name of the rows with the smallest ratio. **With the last name for one of the two, there is a circle from a corner where all constants are 0**, so the proof must use both. -/

/-- The last column that helps. -/
def growsLast (j : Nat) (t : Tab) : Option Nat := match t.eqns.find? (·.owner == .unknown j) with
  | some r => ((t.columns.zip r.entries).zipIdx.foldl (init := (none : Option (Src × Nat))) fun best ((s, x), q) =>
      if 0 ≤ x then best else match best with
      | some (s', _) => if Src.before s' s then some (s, q) else best
      | none => some (s, q)).map (·.2)
  | none => t.columns.findIdx? (· == Src.unknown j)

/-- `stops`, with the last name of equal ratios. -/
def stopsLast (t : Tab) (q : Nat) : Option Eqn := t.eqns.foldl (init := (none : Option Eqn)) fun best r =>
  let x := r.entries.getD q 0
  if x ≤ 0 then best else match best with
  | none => some r
  | some b =>
    let y := b.entries.getD q 0
    if r.const * y < b.const * x || (r.const * y == b.const * x && Src.before b.owner r.owner) then some r else best

def stepBy (column : Nat → Tab → Option Nat) (row : Tab → Nat → Option Eqn) (j : Nat) (t : Tab) : Option Tab := (column j t).bind fun q => (row t q).map fun p => t.pivot p q

theorem step_is : step = stepBy grows stops := rfl

/-- The table after `a` steps comes back after `b` more. -/
def circles (f : Tab → Option Tab) (a b : Nat) (t : Tab) : Bool := match again f a t with
  | some t => again f b t == some t
  | none => false

def tied : Tab := table 3 [([4, 2, 2], 0), ([-4, -1, -4], 0), ([4, 5, -2], 0), ([1, 5, -1], 0)]
def tied' : Tab := table 4 [([2, 0, -2, -1], 0), ([2, -1, 1, -2], 0), ([2, -2, -1, 2], 0)]

/-- The last of the rows with equal ratios. -/
theorem last_row : circles (stepBy grows stopsLast 0) 1 6 tied = true := by decide +kernel

/-- The last of the columns that help. -/
theorem last_column : circles (stepBy growsLast stops 0) 2 12 tied' = true := by decide +kernel

/-- **The command's order ends on both**: 0 is the bound in the first, after 1 step, and there is none in the second, after 2. -/
example : reply (tied.bound 0 34) = (some (0, 4), 33) ∧ reply (tied'.bound 0 34) = (none, 32) := by decide +kernel

/-! ## What the proofs rest on -/

/-- info: 'Cleap.Bridge.M204Bound.Walk.new' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Walk.new
/-- info: 'Cleap.Bridge.M204Bound.bound_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bound_ends
/-- info: 'Cleap.Bridge.M204Bound.Stand.bound_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Stand.bound_ends
/-- info: 'Cleap.Bridge.M204Bound.Stand.sum_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Stand.sum_ends
/-- info: 'Cleap.Bridge.M204Bound.gauge_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gauge_ends
/-- info: 'Cleap.Tests.M204Tests.broken_never' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms broken_never

end Cleap.Tests.M204Tests
