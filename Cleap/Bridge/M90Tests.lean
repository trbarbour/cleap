import Cleap.Bridge.M21Client
import Cleap.Bridge.M90Ends

/-!
# Cleap.Bridge.M90Tests: both ends of a box in one pass (step M90)

doc/TASK-LEAN-AFTER-811.md M90; doc/reports/REPORT-M90.md. A row `(cs, k)` says `cs · x + k ≤ 0`.
-/

open Cleap.Source (Total Derives)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M21Point
open Cleap.Bridge.M90Ends

namespace Cleap.Bridge.M90Tests

def cons (rows : Guards) : List Con := rows.zipIdx.map fun ((cs, k), i) => ⟨i + 1, cs, k⟩

/-- The ends in the three ways, in the box up to `B`, and the rows that the last one reads. -/
def ends (B : Nat) (rows : Guards) : (Nat × Nat) × (Nat × Nat) × (Nat × Nat) × Nat :=
  let gs := cons rows
  (two.ends B gs, once.ends B gs, early.ends B gs, reads B gs)

/-! ## The ends -/

/-- **One number is left**: `x ≤ 2`, `2 ≤ x`. All rows are read. -/
theorem singleton : ends 7 [([1], -2), ([-1], 2)] = ((2, 3), (2, 3), (2, 3), 2) := by decide +kernel

/-- **No number is left**: `x ≤ 1`, `3 ≤ x`, `5 ≤ x`. The last way doesn't read the third row, and its first number is 3 and not 5. Both pairs have no number between them. -/
theorem empty : ends 7 [([1], -1), ([-1], 3), ([-1], 5)] = ((5, 2), (5, 2), (3, 2), 2) := by decide +kernel

/-- **Several unknowns with both signs**: `x + 1 ≤ y`, `y ≤ 2x + 1` and `2y ≤ 3x + 1`, with `y` up to 3. The other unknown counts with the best that it can do. -/
theorem mixed : ends 3 [([1, -1], 1), ([-2, 1], -1), ([-3, 2], -1)] = ((0, 3), (0, 3), (0, 3), 3) := by decide +kernel

/-- **A row without this unknown** ends the box if it can't hold there: `4 ≤ y`, with `y` up to 3. The row after it isn't read by the last way. -/
theorem other : ends 3 [([0, -1], 4), ([1, 0], -2)] = ((0, 0), (0, 0), (0, 0), 1) := by decide +kernel

/-- **Rows without any unknown**, and no rows. -/
theorem none_ : ends 3 [([], 1)] = ((0, 0), (0, 0), (0, 0), 1) ∧ ends 3 [([], 0)] = ((0, 4), (0, 4), (0, 4), 1) ∧ ends 3 [] = ((0, 4), (0, 4), (0, 4), 0) := by decide +kernel

/-! ## The search -/

/-- The search in one box in the three ways. -/
def boxed (B n : Nat) (rows : Guards) (left : Nat) : List Boxed :=
  box B n (cons rows) left :: [once, early].map fun E => boxWith E B n (cons rows) left

/-- **No unknowns**: the rows alone decide, and nothing is tried. -/
theorem zero : boxed 3 0 [([], 0)] 5 = List.replicate 3 (.found [] 5) ∧ boxed 3 0 [([], 1)] 5 = List.replicate 3 (.empty 5) := by decide +kernel

/-- **An empty box costs no credit**, also with none left. A box with a number needs some. -/
theorem credit : boxed 7 1 [([1], -1), ([-1], 3)] 0 = List.replicate 3 (.empty 0) ∧ boxed 7 1 [([1], -2), ([-1], 2)] 0 = List.replicate 3 .spent ∧
    boxed 7 1 [([1], -2), ([-1], 2)] 1 = List.replicate 3 (.found [2] 0) := by decide +kernel

/-- `x + y = 5`, `x ≤ y` and `4 ≤ y`. -/
def five : Guards := [([1, 1], -5), ([-1, -1], 5), ([1, -1], 0), ([0, -1], 4)]

/-- **The first box with a solution ends the search**: that is the one up to 7, with 2 numbers tried in all. The boxes before it are cleared, and the one up to 15 isn't begun. -/
theorem first_box : [two, once, early].map (fun E => sweepWith E 2 (cons five) [0, 1, 3, 7, 15] none 100) = List.replicate 3 (.found 7 [0, 5] 98) ∧
    sweep 2 (cons five) [0, 1, 3, 7, 15] none 100 = .found 7 [0, 5] 98 := by decide +kernel

/-- **Steps M49 and M62 with it**: the boxes have the numbers, and `dive` isn't started. -/
theorem programs : [once, early].map (fun E => (turnsWith E {} sides 200 2 (cons five)).proposal) = List.replicate 2 (.numbers [0, 5]) ∧
    [once, early].map (fun E => (chooseWith E {} sides ⟨.reach, 8, .boxes 2000, .boxes 20⟩ 2 (cons five)).origin) = List.replicate 2 (some .boxes) := by decide +kernel

/-- **A pass that stops too soon**: it takes one number for none. -/
def hasty (B : Nat) (gs : List Con) : Nat × Nat := let p := fold B gs 0 (B + 1); if p.2 ≤ p.1 + 1 then (p.1, p.1) else p

/-- It would lose the solution of `singleton`. **It can't be used**, since `Ends` asks for the proof that the numbers are the same. -/
theorem hasty_refused : ¬ Alike (hasty 7 (cons [([1], -2), ([-1], 2)])) (start 7 (cons [([1], -2), ([-1], 2)]), stop 7 (cons [([1], -2), ([-1], 2)])) :=
  fun h => absurd h.1 (by decide +kernel)

/-! ## A client on the original term -/

/-- **What the search finds is a result of the original term**, by step M40's check on the term. -/
theorem client : ∃ v, Total v ∧ Derives .nil (query 2 five) v :=
  M40Point.recoverAny_sound (p := boxesWith early sides 100) (by decide +kernel)

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M90Ends.fold_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M90Ends.fold_same
/-- info: 'Cleap.Bridge.M90Ends.cut_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M90Ends.cut_same
/-- info: 'Cleap.Bridge.M90Ends.boxWith_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M90Ends.boxWith_same
/-- info: 'Cleap.Bridge.M90Ends.boxesWith_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M90Ends.boxesWith_same
/-- info: 'Cleap.Bridge.M90Ends.turnsWith_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M90Ends.turnsWith_same
/-- info: 'Cleap.Bridge.M90Ends.chooseWith_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M90Ends.chooseWith_same
/-- info: 'Cleap.Bridge.M90Ends.reads_le' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms M90Ends.reads_le
/-- info: 'Cleap.Bridge.M90Ends.counted_ends' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms M90Ends.counted_ends

end Cleap.Bridge.M90Tests
