import Cleap.Bridge.M22Tests
import Cleap.Bridge.M24Tests
import Cleap.Bridge.M27Both

/-!
# Cleap.Bridge.M27Tests: choosing the next unknown, and looking before each step (step M27)

doc/TASK-LEAN-AFTER-526.md, M27. The generated systems are measured outside the library, by `scripts/m27` (`doc/reports/REPORT-M27.md`). Those
that show something are here, by their name there.
-/

open Cleap.Source (Total Derives Val)
open Cleap.Bridge
open Cleap.Bridge.AbsCases (Row)
open Cleap.Bridge.M14Find
open Cleap.Bridge.M22Pivot (elimBy elimFewest fewest given Picks)
open Cleap.Bridge.M24Early (nonneg zeros elimIn elimEarly Order Reply.ended)
open Cleap.Bridge.M24Tests (guards upTo e690 e3288)
open Cleap.Bridge.M27Both

namespace Cleap.Bridge.M27Tests

/-! ## The systems of the review, and what a choice without a look costs -/

/-- **E:690 and E:3288**: the choice alone stops on both, and with the scans it has a sum. The old order with scans has one too, sooner and with
other multipliers. -/
theorem seen_both : (answer (elimFewest (upTo 500)) 5 e690 matches .stopped .combos (some 1) 1320 _) = true ∧
    answer (finder (upTo 500)) 5 e690 = .sum [0, 3, 4, 0, 4, 6, 0] ⟨137, 111, 132⟩ ∧
    answer (M24Early.finder (upTo 500)) 5 e690 = .sum [0, 1, 2, 0, 0, 2, 0] ⟨57, 48, 46⟩ ∧
    (answer (elimFewest (upTo 500)) 5 e3288 matches .stopped .combos (some 3) 633 _) = true ∧
    (answer (finder (upTo 500)) 5 e3288).vector = some [0, 0, 0, 2, 0, 6, 4] := by decide +kernel

/-- **A sum exactly at the limit**: 137 combinations are enough for E:690, 136 aren't. -/
theorem at_the_limit : (answer (finder (upTo 137)) 5 e690).vector = some [0, 3, 4, 0, 4, 6, 0] ∧
    (answer (finder ⟨500, 136, 10 ^ 9⟩) 5 e690 matches .stopped .combos _ 137 _) = true := by decide +kernel

/-! ## Two choices under a limit

Neither includes the other. -/

/-- E:1422. -/
def lost : List Row := guards [([0, -2, 0, -1, 1], -3), ([1, 1, -2, 0, 0], 0), ([-2, -1, 1, -1, 2], -2), ([0, 2, 1, -2, 1], 0), ([2, -1, 2, -1, 0], 0),
  ([1, 2, 2, 2, 2], -3), ([-2, 0, -2, 1, -2], 3)]

/-- E:196. -/
def gained : List Row := guards [([1, -1, 2, -2, -1], 1), ([-1, 2, 2, -1, 0], 1), ([-2, 0, 1, 2, -1], 2), ([1, -2, 2, 0, 2], 3), ([0, -2, 2, -2, -1], 1),
  ([2, -1, -2, 0, 0], 1)]

/-- **A choice can lose a sum under a limit**: at 200 the old order with scans has a sum of E:1422, and the choice stops, with scans or without. At 500
it has one, for eleven times the combinations and with much larger multipliers. -/
theorem choice_loses : (answer (M24Early.finder (upTo 200)) 5 lost).vector = some [0, 0, 2, 0, 6, 4, 6] ∧
    (answer (finder (upTo 200)) 5 lost matches .stopped .combos (some 0) 485 _) = true ∧
    (answer (elimFewest (upTo 200)) 5 lost matches .stopped .combos (some 0) 485 _) = true ∧
    (answer (finder (upTo 500)) 5 lost).vector = some [0, 216, 0, 384, 216, 264, 456] := by decide +kernel

/-- **And it can gain one**: at 500 the old order stops on E:196, with scans too, and the choice has a sum after 17. -/
theorem choice_gains : (answer (M24Early.finder (upTo 500)) 5 gained matches .stopped .combos (some 3) 535 _) = true ∧
    (answer (finder (upTo 500)) 5 gained).vector = some [0, 24, 12, 16, 0, 16] ∧ (finder (upTo 17) 5 gained).used.combos = 17 := by decide +kernel

/-! ## The four open systems that stay stopped at 500

Two of them have no sum at all, by an elimination in another order that ends. The others have one that the finder doesn't reach. -/

/-- E:1528. -/
def e1528 : List Row := guards [([-2, 1, -2, 0, -2], 1), ([1, 0, -2, 2, 2], -3), ([2, -1, 1, 1, -2], -1), ([2, -1, 2, -2, 0], 0), ([-1, 1, 2, -2, -1], 2),
  ([2, 2, 2, 2, -2], -3), ([0, -2, 2, -2, 2], 0)]

theorem order_1528 : Order 5 [1, 4, 3, 2, 0] := ⟨by decide, fun j => ⟨(by decide : ∀ j ∈ [1, 4, 3, 2, 0], j < 5) j, (by decide : ∀ j < 5, j ∈ [1, 4, 3, 2, 0]) j⟩⟩

/-- **E:926 has no sum**: the old order ends. So its stop loses nothing. -/
theorem none_926 : (answer (finder (upTo 500)) 5 M22Tests.lost matches .stopped ..) = true ∧ ∀ v, rowsOk 5 M22Tests.lost v = false :=
  ⟨by decide +kernel, order_final (M24Early.range_order 5) (b := upTo 500) (by decide) (by decide +kernel)⟩

/-- **E:1528 has no sum** either: the order 1, 4, 3, 2, 0 ends after 158 combinations. -/
theorem none_1528 : (answer (finder (upTo 500)) 5 e1528 matches .stopped ..) = true ∧ ∀ v, rowsOk 5 e1528 v = false :=
  ⟨by decide +kernel, order_final order_1528 (b := upTo 500) (by decide) (by decide +kernel)⟩

/-- **E:4048 and E:6841 have a sum**, which is found in other orders. -/
theorem missed : let e4048 := guards [([-2, 1, 2, -1, 1], -3), ([-1, -2, 1, 2, 1], -1), ([2, 1, -1, -2, -1], -1), ([-1, -1, -1, 2, 2], -2), ([2, -1, 1, 1, -2], -3),
      ([-1, 0, 2, 1, 2], 0), ([0, 1, 0, 2, -1], 2)]
    let e6841 := guards [([2, 2, 2, 1, 1], -3), ([2, -1, 1, -1, 2], 1), ([-1, 1, -1, -2, 2], -3), ([0, 2, 2, -1, -1], -3), ([-1, -2, 1, 1, -1], 1),
      ([-1, 2, 1, 2, 0], -2), ([-1, 1, 1, -2, 0], 2)]
    (answer (finder (upTo 500)) 5 e4048 matches .stopped ..) = true ∧ rowsOk 5 e4048 [0, 0, 1, 0, 0, 2, 3] = true ∧
    (answer (finder (upTo 500)) 5 e6841 matches .stopped ..) = true ∧ rowsOk 5 e6841 [5, 1, 0, 0, 7, 0, 5] = true := by decide +kernel

/-! ## An end is about sums, not about results -/

/-- `2 · y = 1`: no number satisfies it, but the fraction 1/2 does. The elimination ends, and rightly no sum passes. So an end without a sum says
nothing of the program. With a second equation, since the elimination is asked only of three guards or more. -/
def half : List Row := [⟨[2, 0], some (-1), .eq⟩, ⟨[0, 1], some 0, .eq⟩, ⟨[1, 1], some (-5), .le⟩]

theorem end_is_no_answer : (∀ v, rowsOk 2 half v = false) ∧ (List.range 10).all (fun y => decide (2 * (y : Int) - 1 ≠ 0)) = true :=
  ⟨scan_final M22Pivot.fewest_picks (fun _ h => h) (t := nonneg) (skip := 2) (b := upTo 500) (by decide) (by decide +kernel), by decide⟩

/-! ## Old replies -/

/-- **A pair is found as before**, and the sums through equations too. -/
theorem kept : answer (finder (upTo 500)) 4 M14Tests.two = .pair [1, 1] ∧ answer (finder ⟨0, 0, 0⟩) 4 M14Tests.two = .pair [1, 1] ∧
    (answer (finder (upTo 500)) 3 M24Tests.signed).vector = some [-1, 1, 1] ∧ (answer (finder (upTo 500)) 3 M14Tests.equation).vector.isSome = true ∧
    Reply.ended (answer (finder (upTo 500)) 4 M14Tests.fractions) = true := by decide +kernel

/-- **A choice that isn't one of the unknowns left would break this**: `Picks` is needed. Here it takes an unknown that isn't there, so the step
removes nothing, and a row that still has unknowns is read as a contradiction. The check refuses it. -/
theorem no_pick : let rows := guards [([-1], 1), ([-1], 1), ([-1], 1)]
    let bad : M22Pivot.Pivot := fun _ _ _ => 7
    (elimScan bad nonneg 0 ⟨500, 500, 10 ^ 9⟩ 1 rows matches .done (_ :: _) _) = true ∧ (answer (elimScan bad nonneg 0 (upTo 500)) 1 rows).vector = none := by
  decide +kernel

/-! ## A program -/

/-- **E:690 as a program has no result**, by the rule `freeN` as it is and the multipliers that this finder returns. -/
theorem query_none (v : Val .nat) (hv : Total v) : ¬ Derives .nil M24Tests.query v :=
  (AbsCases.checkX_sound (c := .freeN 5 [0, 3, 4, 0, 4, 6, 0]) (by decide +kernel)).excl v hv

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M27Both.earlyBy_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms earlyBy_eq
/-- info: 'Cleap.Bridge.M27Both.elimScan_given' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms elimScan_given
/-- info: 'Cleap.Bridge.M27Both.scan_within' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms scan_within
/-- info: 'Cleap.Bridge.M27Both.scan_reply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms scan_reply
/-- info: 'Cleap.Bridge.M27Both.point' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms point
/-- info: 'Cleap.Bridge.M27Both.order_final' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms order_final
/-- info: 'Cleap.Bridge.M27Both.lost_by_stop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms lost_by_stop
/-- info: 'Cleap.Bridge.M27Both.finder_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms finder_spec
/-- info: 'Cleap.Bridge.M27Tests.query_none' depends on axioms: [propext] -/
#guard_msgs in
#print axioms query_none

end Cleap.Bridge.M27Tests
