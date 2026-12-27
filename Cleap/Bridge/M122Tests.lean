import Cleap.Bridge.M122Client
import Cleap.Bridge.M122Source

/-!
# Cleap.Bridge.M122Tests: rows traced back past a repeated guard, a swapped equation and a premise that is gone (step M122)

doc/TASK-LEAN-AFTER-976.md M122; doc/reports/REPORT-M122.md. The query comes from public commands. The kernel computes every list here. Guards, rows and unknowns are counted from 0, the innermost unknown first.
-/

open Cleap.Source (Ctx Ty Tm Val Var)
open Cleap.Bridge.LeastPoint (system)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.NegTable
open Cleap.Bridge.M23Round (Row find)
open Cleap.Bridge.M98Source
open Cleap.Bridge.M122Client Cleap.Bridge.M122Source

namespace Cleap.Bridge.M122Tests

local notation "twice!" => twice.negQuery.body
local notation "ρt" => Inp.env (twice.input 9)

/-- The rows of the request for the value 3, at 9. -/
noncomputable def all : List (Origin × Row) := tagged ρt twice! (some (.ofNat 3))

/-- **Ten rows from five guards and the value's equation.** Rows 1 and 2 are equal, and so are 0 and 3: the swapped equation has its sides the other way round. Rows 4 and 5 are the repeated guard. -/
theorem rows_all : all =
    [(.guard 0 .atMost, ([2, 2, 1], -9)), (.guard 0 .atLeast, ([-2, -2, -1], 9)), (.guard 1 .atMost, ([-2, -2, -1], 9)), (.guard 1 .atLeast, ([2, 2, 1], -9)),
      (.guard 2 .atMost, ([-1, 1, 0], 0)), (.guard 3 .atMost, ([-1, 1, 0], 0)), (.guard 4 .atMost, ([0, 1, -1], -1)), (.guard 4 .atLeast, ([0, -1, 1], 1)),
      (.result .atMost, ([0, 0, 1], -3)), (.result .atLeast, ([0, 0, -1], 3))] := by decide +kernel

/-- Every guard but one. -/
def but (g : Nat) : Nat → Bool := fun i => i != g

/-- The first row of the original with the same coefficients and constant: what a search by content finds. -/
noncomputable def byContent (r : Row) : Option Nat := all.findIdx? fun t => t.2 = r

/-! ## A repeated guard -/

/-- **The first of the two equal guards is left out.** Row 4 is then row 5 of the original, from guard 3. -/
theorem repeated : places (but 2) twice! = [0, 1, 3, 4] ∧ rowPlaces (but 2) true all = [0, 1, 2, 3, 5, 6, 7, 8, 9] ∧
    (tagged ρt (drop (but 2) twice!) (some (.ofNat 3)))[4]? = some (.guard 2 .atMost, ([-1, 1, 0], 0)) := by decide +kernel

/-- **By its content the row can't be told**: the search finds row 4, of the guard that was left out. -/
theorem repeated_content : byContent ([-1, 1, 0], 0) = some 4 ∧ 4 ∉ rowPlaces (but 2) true all := by decide +kernel

/-- With the second left out, row 4 is itself. -/
theorem repeated_other : places (but 3) twice! = [0, 1, 2, 4] ∧ rowPlaces (but 3) true all = [0, 1, 2, 3, 4, 6, 7, 8, 9] := by decide +kernel

/-! ## The swapped equation -/

/-- **The first equation is left out.** The two rows of the other move from 2 and 3 to 0 and 1, and each keeps its side. -/
theorem swapped : rowPlaces (but 0) true all = [2, 3, 4, 5, 6, 7, 8, 9] ∧
    (tagged ρt (drop (but 0) twice!) (some (.ofNat 3))).take 2 = [(.guard 0 .atMost, ([-2, -2, -1], 9)), (.guard 0 .atLeast, ([2, 2, 1], -9))] ∧
    back (places (but 0) twice!) (.guard 0 .atMost) = some (.guard 1 .atMost) := by decide +kernel

/-- By content they would be found the other way round, and at the guard that is gone. -/
theorem swapped_content : [([-2, -2, -1], 9), ([2, 2, 1], -9)].map byContent = [some 1, some 0] := by decide +kernel

/-! ## A premise that is gone -/

/-- **A guard that is left out has no place**, and the others know theirs. -/
theorem gone : (List.range 5).map (ahead (but 2)) = [some 0, some 1, none, some 2, some 3] := by decide +kernel

/-- A position beyond the shorter term traces back to nothing. -/
theorem beyond : back (places (but 2) twice!) (.guard 4 .atMost) = none ∧ (rowPlaces (but 2) true all)[9]? = none := by decide +kernel

/-- **The value's equation is a premise of its own**: every guard may stay without it, and it may stay without any guard. -/
theorem value_alone : rowPlaces (but 2) false all = [0, 1, 2, 3, 5, 6, 7] ∧ rowPlaces (fun _ => false) true all = [8, 9] ∧
    tagged ρt (drop (fun _ => false) twice!) (some (.ofNat 3)) = [(.result .atMost, ([0, 0, 1], -3)), (.result .atLeast, ([0, 0, -1], 3))] := by decide +kernel

/-- What is kept, from the five digits of a number. -/
def pick (m : Nat) : Nat → Bool := fun g => m / 2 ^ g % 2 = 1

/-- **For all 32 choices** there are as many rows as `rowPlaces` says, with the value's equation and without it. -/
theorem every : (List.range 32).all (fun m => (tagged ρt (drop (pick m) twice!) (some (.ofNat 3))).length = (rowPlaces (pick m) true all).length ∧
    (tagged ρt (drop (pick m) twice!) none).length = (rowPlaces (pick m) false all).length) = true := by decide +kernel

/-- The result stands right after the guards, so every choice is clear. -/
theorem twice_clear (keep : Nat → Bool) : Clear keep twice! := clear_of_after nofun

/-- The general statement at this query, for whatever is kept. -/
example (keep : Nat → Bool) (j : Nat) := lookup (ρ := ρt) (twice_clear keep) (some (.ofNat 3)) j

/-! ## A private number after the guards -/

/-- `x ≤ 3`, and only then is `y` bound, with `y ≤ x`. The second guard isn't a leading one, so it has no row. -/
def late : Tm [] .nat :=
  .let_ (a := .nat) .free <| .guard (.atom .le [(1, .here)] (-3)) <|
    .let_ (a := .nat) .free <| .guard (.atom .le [(1, .here), (-1, .there .here)] 0) (.var .here)

/-- **With its only guard left out, `y` moves to the front**: there are two unknowns instead of one, and a row that the original doesn't have. -/
theorem late_moves : (system (fun _ => 0) 0 late).1 = 1 ∧ guardRows (fun _ => 0) 0 late = [(.guard 0 .atMost, ([1], -3))] ∧
    (system (fun _ => 0) 0 (drop (fun _ => false) late)).1 = 2 ∧ guardRows (fun _ => 0) 0 (drop (fun _ => false) late) = [(.guard 0 .atMost, ([1, -1], 0))] := by decide +kernel

/-- So the condition of the theorems can't be left out, -/
theorem late_not_clear : ¬ Clear (fun _ => false) late := fun h => h _ rfl

/-- and one kept guard is enough for it. -/
theorem late_clear : Clear (fun _ => true) late := clear_of_kept (g := 0) (by decide) rfl

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M122Source.lookup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms lookup
/-- info: 'Cleap.Bridge.M122Source.lookup_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms lookup_value
/-- info: 'Cleap.Bridge.M122Source.find_place' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms find_place
/-- info: 'Cleap.Bridge.M122Source.rowPlaces_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rowPlaces_all

end Cleap.Bridge.M122Tests
