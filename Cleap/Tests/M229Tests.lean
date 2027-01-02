import Cleap.Bridge.M229Handover

/-!
# Cleap.Tests.M229Tests: `x = y, x + y = 2z + 1` with the steps of both halves counted from the request (step M229)

doc/TASK-LEAN-AFTER-1702.md M229; doc/reports/REPORT-M229.md. The kernel checks each statement here.
-/

namespace Cleap.Tests.M229Tests

open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M23Round (Row check)
open Cleap.Bridge.M25Box (rowsOf)
open Cleap.Bridge.M30Bound (Best start)
open Cleap.Bridge.M41Pair (Direction)
open Cleap.Bridge.M92Joint (Limits)
open Cleap.Bridge.M162Corner (Against)
open Cleap.Bridge.M174Divide (tight)
open Cleap.Bridge.M187Enough (oneSum_against)
open Cleap.Bridge.M213Fact (Under)
open Cleap.Bridge.NegFind (commandLimits)
open Cleap.Bridge.M222Sum
open Cleap.Bridge.M222Later
open Cleap.Bridge.M229Steps
open Cleap.Bridge.M229Handover

/-! ## The request -/

/-- `x = y`, `x + y = 2z + 1`: the request of step M222. -/
def odd : List Con := [⟨1, [1, -1, 0], 0⟩, ⟨2, [-1, 1, 0], 0⟩, ⟨3, [1, 1, -2], -1⟩, ⟨4, [-1, -1, 2], 1⟩]

theorem odd_tight : odd.map tight = odd := by decide

/-- `x = y = 1/2, z = 0`. -/
theorem odd_feasible : Feasible (rowsOf odd) (fun i => if i = 2 then 0 else 1) 2 := ⟨by decide, by decide⟩

/-- **All three grow together.** -/
theorem odd_grows : ∀ j, j < 3 → Grows (rowsOf odd) j fun _ => 1 := fun _ _ => ⟨by decide, by decide⟩

/-- So no number is a limit for any of them. This speaks of the guards, and of no search. -/
theorem odd_endless (j : Nat) (hj : j < 3) (B : Nat) : ¬ Under (rowsOf odd) j B := (odd_grows j hj).endless odd_feasible B

/-- `x` and `y` are never 0. Each part is a contradiction in fractions. -/
theorem odd_above : ∀ i ∈ [0, 1], i < 3 ∧ Above (rowsOf odd) i := fun i hi => by
  have h0 : Above (rowsOf odd) 0 := (above_iff (n := 3) (by decide)).mpr (oneSum_against (n := 3) (by decide) (pivots := 50) (by decide +kernel))
  have h1 : Above (rowsOf odd) 1 := (above_iff (n := 3) (by decide)).mpr (oneSum_against (n := 3) (by decide) (pivots := 50) (by decide +kernel))
  cases hi with
  | head => exact ⟨by decide, h0⟩
  | tail _ hi => cases hi with
    | head => exact ⟨by decide, h1⟩
    | tail _ hi => cases hi

/-- **What the theorem asks.** Half of `x + y ≤ 2z + 1`, rounded down, is `0 ≤ z`, and this is the only row that a division adds. -/
theorem odd_ready : Ready 3 odd (fun _ _ => 1) [0, 1] [([0, 0, -1], 0)] where
  wide := by decide
  grows := odd_grows
  lifts := ⟨by decide, odd_above⟩
  closed := by decide

/-- **173 steps at most**: 34 + 3 · 9 in the first round, and 55 + 3 · 19 in the second one. With the 1,776 of the second half these are 1,949 of 2,000. -/
theorem odd_count : total 3 2 4 1 = 173 := by decide

theorem odd_handed : 1827 ≤ handed 3 odd commandLimits := by
  have h : 2000 ≤ handed 3 odd commandLimits + total 3 2 4 1 := odd_ready.handed commandLimits
  rw [odd_count] at h; omega

/-- **Without the two that are never 0 the count is 356**, and that is too many: no more than 224 are allowed. The run uses 4 (`M222Tests.odd_steps`). -/
theorem odd_plain : total 3 0 4 1 = 356 := by decide

/-! Step M222's premises on the sums, as its test has them. -/

def spared : List Direction := [[(1, 0)], [(1, 1)], [(1, 2)], [(1, 0), (1, 1)], [(1, 0), (1, 2)], [(1, 1), (1, 2)], [(1, 0), (-1, 1)], [(-1, 0), (1, 1)], [(-1, 0), (-1, 1)]]

theorem odd_limited : Limited 3 (rowsOf odd) [([(1, 0), (-1, 2)], 0), ([(-1, 0), (1, 2)], -1)] spared where
  bound p hp := by
    have h0 : UnderSum (rowsOf odd) [(1, 0), (-1, 2)] 0 := (underSum_iff (n := 3) (by decide)).mpr (oneSum_against (n := 3) (by decide) (pivots := 255) (by decide +kernel))
    have h1 : UnderSum (rowsOf odd) [(-1, 0), (1, 2)] (-1) := (underSum_iff (n := 3) (by decide)).mpr (oneSum_against (n := 3) (by decide) (pivots := 255) (by decide +kernel))
    cases hp with
    | head => exact ⟨by decide, h0⟩
    | tail _ hp => cases hp with
      | head => exact ⟨by decide, h1⟩
      | tail _ hp => cases hp
  spares d hd := by
    have all : ∀ d ∈ spared, (sparedBy 3 (rowsOf odd) d [1, 1, 1] 0 || sparedBy 3 (rowsOf odd) d [1, 1, 0] 2) = true := by decide
    exact (Bool.or_eq_true_iff.mp (all d hd)).elim sparedBy_ok sparedBy_ok
  against := oneSum_against (n := 3) (by decide) (pivots := 511) (by decide +kernel)

theorem odd_second : stepsFor 3 (rowsOf odd) (cost spared (sumsOf 3)) = 1776 := by decide +kernel

/-- **The command's search says no, and its evidence is accepted. No run is assumed**, of either half. -/
theorem odd_no : ∃ D, (Cleap.Bridge.M182Retry.look 3 odd commandLimits ()).1 = .no D ∧ check 3 odd D = none :=
  Ready.accepted (b := 3) (spared := spared) (by rw [odd_tight]; exact odd_ready) (by decide) (by rw [odd_tight]; exact odd_limited)
    (by rw [odd_tight, odd_second]; show total 3 2 4 1 + 1776 ≤ 2000; rw [odd_count]; decide)

/-- `3x = 3y`, `2x + 2y = 4z + 2`: divided, it is the same request. -/
def scaled : List Con := [⟨1, [3, -3, 0], 0⟩, ⟨2, [-3, 3, 0], 0⟩, ⟨3, [2, 2, -4], -2⟩, ⟨4, [-2, -2, 4], 2⟩]

theorem scaled_no : ∃ D, (Cleap.Bridge.M182Retry.look 3 scaled commandLimits ()).1 = .no D ∧ check 3 scaled D = none := by
  have e : scaled.map tight = odd := by decide
  exact Ready.accepted (b := 3) (spared := spared) (by rw [e]; exact odd_ready) (by decide) (by rw [e]; exact odd_limited)
    (by rw [e, odd_second]; show total 3 2 4 1 + 1776 ≤ 2000; rw [odd_count]; decide)

/-! ## What the search's own stop test says -/

inductive Stops where
  | bounded
  | unbounded
  | spent
  deriving DecidableEq, Repr

/-- How the search for a bound of `j` ends, from the first corner. Nothing where there is no corner. -/
def stops (n : Nat) (gs : List Con) (j fuel : Nat) : Option Stops := match ((start n (Cleap.Bridge.M46Allow.initial gs).facts).settle 50).1 with
  | .reached t => match (t.bound j fuel).1 with
    | .bounded .. => some .bounded
    | .unbounded .. => some .unbounded
    | .spent => some .spent
  | _ => none

/-- `x ≤ y`. -/
def less : List Con := [⟨1, [1, -1], 0⟩]

/-- **No number is a limit for `x`, but the stop test doesn't say so without a step**: "no bound" is a fact about the guards, and "unbounded" is an answer that needs fuel. -/
theorem two_things : (∀ B, ¬ Under (rowsOf less) 0 B) ∧ stops 2 less 0 0 = some .spent ∧ stops 2 less 0 1 = some .unbounded :=
  ⟨fun B => Grows.endless (y := fun _ => 1) (x := fun _ => 0) (h := 1) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ B, by decide +kernel, by decide +kernel⟩

/-! ## Controls -/

/-- `x = y`, `x ≥ y + 1`. -/
def clash : List Con := [⟨1, [1, -1], 0⟩, ⟨2, [-1, 1], 1⟩]

theorem clash_against : Against (rowsOf clash) := oneSum_against (n := 2) (by decide) (pivots := 50) (by decide +kernel)

/-- **Guards that contradict each other**: both unknowns have a direction, and still every number is a limit, since there is no feasible point. The search doesn't come to a stop test. -/
theorem clash_limits : (∀ j, j < 2 → Grows (rowsOf clash) j fun _ => 1) ∧ (∀ j B, Under (rowsOf clash) j B) ∧ stops 2 clash 0 50 = none :=
  ⟨fun _ _ => ⟨by decide, by decide⟩, vacuous clash_against, by decide +kernel⟩

/-- **The steps are counted there as well**: `Ready` doesn't ask for a solution. -/
theorem clash_ready : Ready 2 clash (fun _ _ => 1) [] [] := ⟨by decide, clash_limits.1, ⟨by decide, nofun⟩, by decide⟩

theorem clash_handed : 1985 ≤ handed 2 clash commandLimits := by
  have h : 2000 ≤ handed 2 clash commandLimits + total 2 0 2 0 := clash_ready.handed commandLimits
  rw [show total 2 0 2 0 = 15 by decide] at h; omega

/-- The same request with `z ≤ 5`. -/
def capped : List Con := odd ++ [⟨5, [0, 0, 1], -5⟩]

/-- **A bounded coordinate has no direction**, and its search ends with a bound. So has neither of the others, which `z` holds back. -/
theorem capped_bound : (∀ y, ¬ Grows (rowsOf capped) 2 y) ∧ Under (rowsOf capped) 2 5 ∧ ∀ j, j < 3 → stops 3 capped j 50 = some .bounded := by
  refine ⟨fun y G => ?_, (Cleap.Bridge.M213Second.under_iff (n := 3) (by decide)).mpr (oneSum_against (n := 3) (by decide) (pivots := 50) (by decide +kernel)), by decide +kernel⟩
  have h1 := G.up
  have h2 : (-5 : Int) * 0 + (0 * (y 0 : Int) + (0 * (y 1 : Int) + (1 * (y 2 : Int) + 0))) ≤ 0 := G.flat ([0, 0, 1], -5) (by decide)
  omega

/-- `x ≤ 3`, and nothing about `y`. -/
def slope : List Con := [⟨1, [1, 0], -3⟩]

/-- **A direction with the slope 0 says nothing of an unknown**: along `(0, 1)` no row grows, and `x` has a limit, `y` has none. -/
theorem slope_zero : (∀ r ∈ rowsOf slope, Cleap.Bridge.M162Corner.side (fun i => ([0, 1].getD i 0 : Nat)) 0 r ≤ 0) ∧ ¬ Grows (rowsOf slope) 0 (fun i => [0, 1].getD i 0) ∧ Under (rowsOf slope) 0 3 ∧
    Grows (rowsOf slope) 1 (fun i => [0, 1].getD i 0) ∧ stops 2 slope 0 50 = some .bounded ∧ stops 2 slope 1 50 = some .unbounded :=
  ⟨by decide, fun G => absurd G.up (by decide), (Cleap.Bridge.M213Second.under_iff (n := 2) (by decide)).mpr (oneSum_against (n := 2) (by decide) (pivots := 50) (by decide +kernel)),
    ⟨by decide, by decide⟩, by decide +kernel, by decide +kernel⟩

/-- **Too little fuel**: with 4 steps in all nothing is left, and with 5 there is one. The theorem holds for both, and says nothing below 174. -/
theorem too_little : handed 3 odd { commandLimits with pivots := 4 } = 0 ∧ handed 3 odd { commandLimits with pivots := 5 } = 1 := by decide +kernel

theorem too_little_holds (pivots : Nat) : pivots ≤ handed 3 odd { commandLimits with pivots } + 173 := odd_count ▸ odd_ready.handed { commandLimits with pivots }

/-- **The list of rows can't be left out**: the division of a guard is missing there. -/
theorem row_missing : ¬ Ready 3 odd (fun _ _ => 1) [] [] := fun R => by
  have : ∀ r ∈ rowsOf odd ++ [], ∀ d, d < Cleap.Bridge.M46Allow.largest r + 1 → 1 < d → Cleap.Bridge.M23Round.divide d r ∈ ([] : List Row) ∨ ∃ g ∈ rowsOf odd, Cleap.Bridge.M30Bound.implied (Cleap.Bridge.M23Round.divide d r) g = true := R.closed
  exact absurd this (by decide)

/-- `z` may be 0, so that it can't be used to lower the count. -/
theorem not_above : ¬ Above (rowsOf odd) 2 := fun A => absurd (A (fun i => if i = 2 then 0 else 1) 2 (by decide) (fun i => by split <;> decide) (by decide)) (by decide)

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M229Handover.Ready.accepted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M229Handover.Ready.accepted

/-- info: 'Cleap.Tests.M229Tests.odd_no' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms odd_no

/-- info: 'Cleap.Bridge.M229Steps.Grows.endless' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M229Steps.Grows.endless

end Cleap.Tests.M229Tests
