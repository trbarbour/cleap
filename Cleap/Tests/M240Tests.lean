import Cleap.Bridge.M240Mixed

/-!
# Cleap.Tests.M240Tests: `2x + z ≤ 2y + 2, 2y + z ≤ 2x, 1 ≤ z`, where `z` has a limit and `x`, `y` have none (step M240)

doc/TASK-LEAN-AFTER-1763.md M240; doc/reports/REPORT-M240.md. The kernel checks each statement here.
-/

namespace Cleap.Tests.M240Tests

open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M23Round (Row check divide)
open Cleap.Bridge.M25Box (rowsOf)
open Cleap.Bridge.M30Bound (implied)
open Cleap.Bridge.M41Pair (Direction)
open Cleap.Bridge.M46Allow (largest)
open Cleap.Bridge.M92Joint (Limits Notes)
open Cleap.Bridge.M174Divide (tight)
open Cleap.Bridge.M187Enough (oneSum_against)
open Cleap.Bridge.M213Fact (Under cap)
open Cleap.Bridge.M213Second (under_iff)
open Cleap.Bridge.NegFind (Found commandLimits)
open Cleap.Bridge.M222Sum
open Cleap.Bridge.M222Later
open Cleap.Bridge.M223Rounds (top)
open Cleap.Bridge.M229Handover (total)
open Cleap.Bridge.M229Steps
open Cleap.Bridge.M231Rounds (Twice stepsOf)
open Cleap.Bridge.M240Mixed

inductive Ends where
  | no
  | yes (y : List Nat)
  | stopped
  deriving DecidableEq, Repr

/-- What the command's search replies. -/
def reply (n : Nat) (gs : List Con) : Ends := match (Cleap.Bridge.M182Retry.look n gs commandLimits ()).1 with
  | .no _ => .no
  | .yes y => .yes y
  | .stopped _ => .stopped

/-- Whether the first half answers, and the rows of its last facts. -/
def firstHalf (n : Nat) (gs : List Con) : Bool × List Row :=
  let x := Cleap.Bridge.M92Joint.firstPart n gs commandLimits Notes.none () ()
  (x.told.answers, x.ending.last.held.st.facts.map (·.2))

/-! ## The request -/

/-- `2x + z ≤ 2y + 2`, `2y + z ≤ 2x`, `1 ≤ z`. So `z / 2 ≤ x - y ≤ 1 - z / 2`: then `z` is 1, and `x - y` is 1/2. -/
def mixed : List Con := [⟨1, [2, -2, 1], -2⟩, ⟨2, [-2, 2, 1], 0⟩, ⟨3, [0, 0, -1], 1⟩]

theorem mixed_tight : mixed.map tight = mixed := by decide

/-- **All rows that a round may add**: two divisions, and `z ≤ 1`. -/
def added : List Row := [([1, -1, 0], -1), ([-1, 1, 0], 0), ([0, 0, 1], -1)]

/-- **`x` and `y` grow together, and `z` doesn't grow with them.** -/
theorem mixed_grows : ∀ j, j < 2 → Grows (rowsOf mixed ++ added) j fun i => [1, 1, 0].getD i 0 := fun j hj => ⟨by revert j; decide, by decide⟩

theorem mixed_high : Under (rowsOf mixed) 2 1 := (under_iff (n := 3) (by decide)).mpr (oneSum_against (n := 3) (by decide) (pivots := 50) (by decide +kernel))

/-- `x = 1/2`, `y = 0`, `z = 1`: what the bound `z ≤ 1` leaves, and the divisions too. -/
theorem mixed_point : Feasible (rowsOf mixed ++ added) (fun i => [1, 0, 2].getD i 0) 2 := ⟨by decide, by decide⟩

/-- `x` and `z` are never 0. -/
theorem mixed_above : ∀ i ∈ [0, 2], i < 3 ∧ Above (rowsOf mixed) i := fun i hi => by
  have h0 : Above (rowsOf mixed) 0 := (above_iff (n := 3) (by decide)).mpr (oneSum_against (n := 3) (by decide) (pivots := 50) (by decide +kernel))
  have h2 : Above (rowsOf mixed) 2 := (above_iff (n := 3) (by decide)).mpr (oneSum_against (n := 3) (by decide) (pivots := 50) (by decide +kernel))
  cases hi with
  | head => exact ⟨by decide, h0⟩
  | tail _ hi => cases hi with
    | head => exact ⟨by decide, h2⟩
    | tail _ hi => cases hi

/-- **What the theorem asks.** The only whole number that a bound of `z` can have is 1. -/
theorem mixed_ready : Mixed 3 mixed [0, 2] added where
  wide := by decide
  goes
    | 0, _ => .free _ (mixed_grows 0 (by decide))
    | 1, _ => .free _ (mixed_grows 1 (by decide))
    | 2, _ => .held 1 1 mixed_high (.inr ⟨_, 2, mixed_point, by decide⟩) (by decide)
    | _ + 3, h => absurd h (by omega)
  lifts := ⟨by decide, mixed_above⟩
  closed := by decide

/-- **386 steps at most** in the first half. -/
theorem mixed_count : most 3 2 8 6 3 = 386 := by decide

theorem mixed_handed : 1614 ≤ handed 3 mixed commandLimits := by
  have h : 2000 ≤ handed 3 mixed commandLimits + most 3 2 8 6 3 := mixed_ready.handed commandLimits
  rw [mixed_count] at h; omega

/-- Without the two that are never 0 the count is 764. -/
theorem mixed_plain : most 3 0 8 6 3 = 764 := by decide

/-! The second half, by step M231's theorem for one level. -/

/-- `x - y` is 1/2. -/
def caps : List (Direction × Int) := [([(1, 0), (-1, 1)], 0), ([(-1, 0), (1, 1)], -1)]

def spared : List Direction := [[(1, 0)], [(1, 1)], [(1, 0), (1, 1)], [(1, 0), (1, 2)], [(1, 0), (-1, 2)], [(1, 1), (1, 2)], [(1, 1), (-1, 2)], [(-1, 2)], [(-1, 1), (-1, 2)]]

theorem mixed_spared : ∀ d ∈ spared, Spared 3 (rowsOf mixed) d := fun d hd => by
  have all : ∀ d ∈ spared, (sparedBy 3 (rowsOf mixed) d [1, 1, 0] 0 || sparedBy 3 (rowsOf mixed) d [1, 0, 2] 2) = true := by decide
  exact (Bool.or_eq_true_iff.mp (all d hd)).elim sparedBy_ok sparedBy_ok

theorem mixed_levels : Cleap.Bridge.M231Rounds.Levels 3 (rowsOf mixed) [caps] := Cleap.Bridge.M231Rounds.Levels.of_check (pivots := 200) _ (by decide) (by decide +kernel)

theorem mixed_second : stepsOf 3 (top mixed) (rowsOf mixed) caps spared 0 = 1040 := by decide +kernel

/-- **The command's search says no, and its evidence is accepted. No run is assumed**, of either half: 386 + 1,040 = 1,426 of 2,000. -/
theorem mixed_no : ∃ D, (Cleap.Bridge.M182Retry.look 3 mixed commandLimits ()).1 = .no D ∧ check 3 mixed D = none :=
  Mixed.twice (b := 3) (caps := caps) (spared := spared) (levels := []) (by rw [mixed_tight]; exact mixed_ready) (by rw [mixed_tight]; decide) (by rw [mixed_tight]; exact mixed_levels)
    (by rw [mixed_tight]; exact mixed_spared) (by rw [mixed_tight]; show most 3 2 8 6 3 + stepsOf _ _ _ _ _ 0 ≤ 2000; rw [mixed_count, mixed_second]; decide)

/-- **A run, as a check of the estimate only.** The first half has no answer, adds exactly the listed rows, and uses 6 steps. So the second half is needed. -/
theorem mixed_run : (firstHalf 3 mixed).1 = false ∧ (firstHalf 3 mixed).2.length = 6 ∧ (∀ r ∈ added, r ∈ (firstHalf 3 mixed).2) ∧ handed 3 mixed commandLimits = 1994 ∧ reply 3 mixed = .no := by decide +kernel

/-! ## A largest value that isn't whole -/

/-- `2x + z ≤ 2y + 2`, `3y + z ≤ 3x`, `1 ≤ z`. Here `z` is at most 6/5, and the bound is `z ≤ 1`. -/
def rounded : List Con := [⟨1, [2, -2, 1], -2⟩, ⟨2, [-3, 3, 1], 0⟩, ⟨3, [0, 0, -1], 1⟩]

def roundedRows : List Row := [([1, -1, 0], -1), ([-2, 1, 0], 0), ([-1, 1, 0], 0), ([-1, 0, 0], 0), ([0, 0, 1], -1)]

theorem rounded_high : Under (rowsOf rounded) 2 1 := (under_iff (n := 3) (by decide)).mpr (oneSum_against (n := 3) (by decide) (pivots := 50) (by decide +kernel))

/-- **1 is no limit in fractions**: `x = 11/5, y = 9/5, z = 6/5` satisfies the guards. -/
theorem rounded_more : Feasible (rowsOf rounded) (fun i => [11, 9, 6].getD i 0) 5 := ⟨by decide, by decide⟩

theorem rounded_above : ∀ i ∈ [0, 2], i < 3 ∧ Above (rowsOf rounded) i := fun i hi => by
  have h0 : Above (rowsOf rounded) 0 := (above_iff (n := 3) (by decide)).mpr (oneSum_against (n := 3) (by decide) (pivots := 50) (by decide +kernel))
  have h2 : Above (rowsOf rounded) 2 := (above_iff (n := 3) (by decide)).mpr (oneSum_against (n := 3) (by decide) (pivots := 50) (by decide +kernel))
  cases hi with
  | head => exact ⟨by decide, h0⟩
  | tail _ hi => cases hi with
    | head => exact ⟨by decide, h2⟩
    | tail _ hi => cases hi

theorem rounded_ready : Mixed 3 rounded [0, 2] roundedRows where
  wide := by decide
  goes
    | 0, _ => .free (fun i => [1, 1, 0].getD i 0) ⟨by decide, by decide⟩
    | 1, _ => .free (fun i => [1, 1, 0].getD i 0) ⟨by decide, by decide⟩
    | 2, _ => .held 1 1 rounded_high (.inr ⟨fun i => [1, 0, 2].getD i 0, 2, ⟨by decide, by decide⟩, by decide⟩) (by decide)
    | _ + 3, h => absurd h (by omega)
  lifts := ⟨by decide, rounded_above⟩
  closed := by decide

/-- **The first half is bounded here as well, but with the 1,040 steps of the second half it is 123 too many.** -/
theorem rounded_count : most 3 2 8 8 5 = 1083 ∧ stepsOf 3 (top rounded) (rowsOf rounded) caps spared 0 = 1040 ∧ handed 3 rounded commandLimits = 1994 := by decide +kernel

theorem rounded_handed : 917 ≤ handed 3 rounded commandLimits := by
  have h : 2000 ≤ handed 3 rounded commandLimits + most 3 2 8 8 5 := rounded_ready.handed commandLimits
  rw [rounded_count.1] at h; omega

/-! ## All unknowns grow: step M229's example -/

/-- `x = y`, `x + y = 2z + 1`. -/
def odd : List Con := [⟨1, [1, -1, 0], 0⟩, ⟨2, [-1, 1, 0], 0⟩, ⟨3, [1, 1, -2], -1⟩, ⟨4, [-1, -1, 2], 1⟩]

theorem odd_above : ∀ i ∈ [0, 1], i < 3 ∧ Above (rowsOf odd) i := fun i hi => by
  have h0 : Above (rowsOf odd) 0 := (above_iff (n := 3) (by decide)).mpr (oneSum_against (n := 3) (by decide) (pivots := 50) (by decide +kernel))
  have h1 : Above (rowsOf odd) 1 := (above_iff (n := 3) (by decide)).mpr (oneSum_against (n := 3) (by decide) (pivots := 50) (by decide +kernel))
  cases hi with
  | head => exact ⟨by decide, h0⟩
  | tail _ hi => cases hi with
    | head => exact ⟨by decide, h1⟩
    | tail _ hi => cases hi

theorem odd_ready : Mixed 3 odd [0, 1] [([0, 0, -1], 0)] where
  wide := by decide
  goes _ _ := .free (fun _ => 1) ⟨by decide, by decide⟩
  lifts := ⟨by decide, odd_above⟩
  closed := by decide

/-- **The same 173 as in step M229.** -/
theorem odd_count : most 3 2 8 5 1 = 173 ∧ total 3 2 4 1 = 173 := by decide

theorem odd_handed : 1827 ≤ handed 3 odd commandLimits := by
  have h : 2000 ≤ handed 3 odd commandLimits + most 3 2 8 5 1 := odd_ready.handed commandLimits
  rw [odd_count.1] at h; omega

/-! ## All unknowns have a limit -/

/-- The rows `j ≤ q` for all `q` below `k`. -/
def capsBelow (n j k : Nat) : List Row := (List.range k).map (cap n j)

/-- `odd` with `z ≤ 5`. -/
def capped : List Con := odd ++ [⟨5, [0, 0, 1], -5⟩]

/-- No point with whole numbers is left at the end, so that each bound down to 0 is listed. -/
def cappedRows : List Row := ([0, 0, -1], 0) :: capsBelow 3 0 6 ++ capsBelow 3 1 6 ++ capsBelow 3 2 5

theorem capped_high : ∀ j, j < 3 → Under (rowsOf capped) j 5 := fun j hj => (under_iff hj).mpr (oneSum_against (n := 3) (pivots := 50) (by revert j; decide) (by revert j; decide +kernel))

theorem capped_all : ∀ j, j < 3 → ∀ q, q < 5 + 1 → cap 3 j q ∈ cappedRows ∨ ∃ g ∈ rowsOf capped, implied (cap 3 j q) g = true := by decide +kernel

theorem capped_ready : Mixed 3 capped [0, 1] cappedRows where
  wide := by decide
  goes j hj := .held 0 5 (capped_high j hj) (.inl rfl) fun q hq _ => capped_all j hj q hq
  lifts := ⟨by decide, fun i hi => ⟨(odd_above i hi).1, (odd_above i hi).2.more fun _ h => List.mem_append_left _ h⟩⟩
  closed := by decide +kernel

/-- **Here the theorem holds and says nothing at the command's limits**: 23 facts are possible, and eight rounds with up to 23 facts may take 44,452 steps. The run takes 36, and ends at the limit of eight rounds. -/
theorem capped_count : most 3 2 8 23 18 = 44452 ∧ handed 3 capped commandLimits = 1964 ∧ reply 3 capped = .no := by decide +kernel

/-- With more steps it says something. -/
theorem capped_handed : 5548 ≤ handed 3 capped { commandLimits with pivots := 50000 } := by
  have h : 50000 ≤ handed 3 capped { commandLimits with pivots := 50000 } + most 3 2 8 23 18 := capped_ready.handed { commandLimits with pivots := 50000 }
  rw [capped_count.1] at h; omega

/-- `3x + 3 = 5y`, `x ≤ 3`: step M231's request. -/
def slant : List Con := [⟨1, [3, -5], 3⟩, ⟨2, [-3, 5], -3⟩, ⟨3, [1, 0], -3⟩]

/-- What the divisions give, and the bounds `x ≤ 2, 1, 0` and `y ≤ 2, 1, 0`. -/
def slantRows : List Row := [([1, -3], 2), ([1, -2], 1), ([0, -2], 1), ([0, -1], 1), ([-2, 2], -1), ([-1, 1], -1), ([-1, 1], 0)] ++ capsBelow 2 0 3 ++ capsBelow 2 1 3

theorem slant_ready : Mixed 2 slant [1] slantRows where
  wide := by decide
  goes
    | 0, _ => .held 0 3 ((under_iff (n := 2) (by decide)).mpr (oneSum_against (n := 2) (by decide) (pivots := 50) (by decide +kernel))) (.inl rfl) (by decide)
    | 1, _ => .held 0 2 ((under_iff (n := 2) (by decide)).mpr (oneSum_against (n := 2) (by decide) (pivots := 50) (by decide +kernel))) (.inl rfl) (by decide)
    | _ + 2, h => absurd h (by omega)
  lifts := ⟨by decide, fun i hi => by rw [List.mem_singleton.mp hi]; exact ⟨by decide, (above_iff (n := 2) (by decide)).mpr (oneSum_against (n := 2) (by decide) (pivots := 50) (by decide +kernel))⟩⟩
  closed := by decide

/-- **Not enough for step M231's request**: its second half needs 1,731 steps, and the count for the first one alone is above 2,000. The run uses 20. -/
theorem slant_count : most 2 1 8 16 13 = 2172 := by decide

/-! ## The limit on the rounds -/

/-- **Fewer rounds, fewer steps**: with one round 185 are enough for `mixed`, and with no round none. -/
theorem few_rounds : most 3 2 1 6 3 = 185 ∧ most 3 2 0 6 3 = 0 := by decide

theorem one_round (pivots : Nat) : pivots ≤ handed 3 mixed { commandLimits with pivots, rounds := 1 } + 185 := few_rounds.1 ▸ mixed_ready.handed { commandLimits with pivots, rounds := 1 }

/-- The command's limits, but no sum of a round may have any bits. -/
def noSums : Limits := { commandLimits with caps := { commandLimits.caps with rounds := 0 } }

/-- **A limit may keep a fact out**: then no row is ever added. -/
theorem none_added : (Cleap.Bridge.M92Joint.firstPart 3 mixed noSums Notes.none () ()).ending.last.held.st.facts.map (·.2) = rowsOf mixed := by decide +kernel

/-- **The count holds there as well.** -/
theorem narrow (pivots : Nat) : pivots ≤ handed 3 mixed { noSums with pivots } + 386 := mixed_count ▸ mixed_ready.handed { noSums with pivots }

/-! ## What can't be left out -/

/-- **The bound of `z` must be listed.** -/
theorem cap_missing : ¬ ∃ lo, lo ≤ 1 ∧ ∀ q, q < 1 + 1 → lo ≤ q → cap 3 2 q ∈ added.take 2 ∨ ∃ g ∈ rowsOf mixed, implied (cap 3 2 q) g = true := fun ⟨lo, h, all⟩ =>
  absurd (all 1 (by decide) h) (by decide)

/-- **`z` has no direction**, so that step M229's theorem has nothing to say here. -/
theorem no_direction (y : Nat → Nat) : ¬ Grows (rowsOf mixed) 2 y := fun G => by
  have h1 := G.up
  have h2 : (-2 : Int) * 0 + (2 * (y 0 : Int) + (-2 * (y 1 : Int) + (1 * (y 2 : Int) + 0))) ≤ 0 := G.flat ([2, -2, 1], -2) (by decide)
  have h3 : (0 : Int) * 0 + (-2 * (y 0 : Int) + (2 * (y 1 : Int) + (1 * (y 2 : Int) + 0))) ≤ 0 := G.flat ([-2, 2, 1], 0) (by decide)
  omega

/-- **Without the point each smaller bound must be listed too**, and the count is larger: the lowest number would be 0, and `z ≤ 0` isn't listed. -/
theorem low_missing : ¬ ∀ q, q < 1 + 1 → 0 ≤ q → cap 3 2 q ∈ added ∨ ∃ g ∈ rowsOf mixed, implied (cap 3 2 q) g = true := fun all => absurd (all 0 (by decide) (Nat.le_refl 0)) (by decide)

/-- **The point must satisfy the listed bounds.** `capped` has the point `(11/2, 11/2, 5)`, but it doesn't satisfy `x ≤ 5`. So 5 isn't the last bound of `x`, and the run goes below it. -/
theorem point_lost : Feasible (rowsOf capped) (fun i => [11, 11, 10].getD i 0) 2 ∧ ¬ Feasible (rowsOf capped ++ cappedRows) (fun i => [11, 11, 10].getD i 0) 2 ∧ cap 3 0 4 ∈ (firstHalf 3 capped).2 :=
  ⟨⟨by decide, by decide⟩, fun F => absurd (F.holds (cap 3 0 5) (by decide)) (by decide), by decide +kernel⟩

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M240Mixed.Mixed.handed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M240Mixed.Mixed.handed

/-- info: 'Cleap.Bridge.M240Mixed.Mixed.accepted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M240Mixed.Mixed.accepted

/-- info: 'Cleap.Tests.M240Tests.mixed_no' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms mixed_no

end Cleap.Tests.M240Tests
