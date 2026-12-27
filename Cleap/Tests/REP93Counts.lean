import Cleap.Bridge.REP93Support
import Cleap.Tests.REP61Six

/-!
# Cleap.Tests.REP93Counts: the numbers of tails for seven fields, and small tables (step REP93)

doc/TASK-LEAN-AFTER-976.md (#1017); results in doc/reports/REPORT-REP93.md. This module uses
`Cleap.Bridge.REP93Support` as another study would.

* **`seven`** (an importing client): a table for seven fields with a surplus that has the empty tail once, and no empty
  list in the surplus. For each number of fields the tails are 1, 0, 1, 1, 5, 19, 101, 619 more than the surplus.
  `seven_long`: a list of the surplus that is no tail has three fields or more.
* `values`: the numbers for the other cases of the empty list. `all_sets`: over all sets the numbers have the sum 1,957.
* `absent_three`: three is the best possible. Two lists of three fields are the surplus, and neither is a tail.
* `twice_two`, `empty_pair`, `empty_four`, `empty_twice`: a list that is twice in the surplus, the empty list there, and
  the empty tail twice.
* `needs_distinct`, `needs_empty`, `needs_no_empty`: no condition of `Glued.pair_there` and `Glued.single_there` can be
  left out. `wrong_order`: the numbers don't tell that a table has a surplus. `one_less`: they show that one hasn't.
-/

namespace Cleap.Tests.REP93Counts

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Support
open Cleap.Bridge.M95Minors (factorial)
open Cleap.Tests.REP61Six (a b c d four)

attribute [-instance] Fin.instLinearOrderPackage

/-! ## Seven fields -/

theorem over {n : Nat} (S : List (Fin n)) : ∀ y ∈ S, y ∈ digits n := fun y _ => List.mem_finRange y

/-- **Seven fields**, with the empty tail once and not in the surplus. -/
theorem seven {ws rs : List (List (Fin 7))} (h : Glued ws (digits 7) rs) (ho : tails [] ws = 1) (hr : [] ∉ rs)
    {S : List (Fin 7)} (hS : S.Nodup) : ∃ k, [1, 0, 1, 1, 5, 19, 101, 619][S.length]? = some k ∧
      tails S ws = k + tails S rs := by
  have g := h.gap (List.nodup_finRange 7) hS (over S)
  rw [ho, empty_zero.mpr hr] at g
  have le : S.length < 8 := Nat.lt_succ_of_le (length_le_of_nodup (xs := digits 7) hS (over S))
  have key : ∀ k < 8, ∃ j : Nat, [1, 0, 1, 1, 5, 19, 101, 619][k]? = some j ∧
      Support.gap (((1 : Nat) : Int) - ((0 : Nat) : Int)) k = j := by
    intro k hk
    match k, hk with
    | 0, _ => exact ⟨1, rfl, rfl⟩
    | 1, _ => exact ⟨0, rfl, rfl⟩
    | 2, _ => exact ⟨1, rfl, rfl⟩
    | 3, _ => exact ⟨1, rfl, rfl⟩
    | 4, _ => exact ⟨5, rfl, rfl⟩
    | 5, _ => exact ⟨19, rfl, rfl⟩
    | 6, _ => exact ⟨101, rfl, rfl⟩
    | 7, _ => exact ⟨619, rfl, rfl⟩
  obtain ⟨j, e, e'⟩ := key _ le
  exact ⟨j, e, by omega⟩

/-- **A list of the surplus that is no tail** has three fields or more. -/
theorem seven_long {ws rs : List (List (Fin 7))} (h : Glued ws (digits 7) rs) (hw : ws.Nodup) (hd : ∀ w ∈ ws, w.Nodup)
    (ho : [] ∈ ws) (hr : [] ∉ rs) : ∀ r ∈ rs, r.Nodup → r ∉ ws → 3 ≤ r.length := fun _ hm hn no =>
  h.long (List.nodup_finRange 7) hw hd ho hr hm hn (over _) no

/-- **By the number of fields**: the tails, less the surplus. The first number is the difference for the empty list. -/
theorem values : (List.range 8).map level = [0, 1, 0, 2, 4, 20, 100, 620] ∧
    (List.range 8).map (gap 1) = [1, 0, 1, 1, 5, 19, 101, 619] ∧
    (List.range 8).map (gap 0) = [0, 1, 0, 2, 4, 20, 100, 620] ∧
    (List.range 8).map (gap (-1)) = [-1, 2, -1, 3, 3, 21, 99, 621] ∧
    (List.range 8).map (gap 2) = [2, -1, 2, 0, 6, 18, 102, 618] := by decide +kernel

/-- There are 1, 7, 21, 35, 35, 21, 7 and 1 sets. Whatever the empty list does, the sum is the least number of tails. -/
theorem all_sets : ∀ e ∈ [(1 : Int), 0, -1, 2],
    ((List.zipWith (fun n k => n * gap e k) [1, 7, 21, 35, 35, 21, 7, 1] (List.range 8)).sum = 1957) := by
  decide +kernel

/-! ## Four fields -/

/-- A table with the surplus `a, b, c` and `a, b, d`. -/
abbrev without_two : List (List (Fin 4)) := [[], [a, b], [a, c], [a, d], [b, c], [b, d], [c, d], [a, c, b], [a, d, b],
  [b, c, a], [b, d, a], [d, c, a], [d, c, b], [a, b, c, d], [a, b, d, c], [c, b, a, d], [c, d, a, b], [d, b, a, c]]

/-- **Three is the best possible**: neither list of the surplus is a tail. -/
theorem absent_three : Glued without_two (digits 4) [[a, b, c], [a, b, d]] ∧ without_two.Nodup ∧ [] ∈ without_two ∧
    [a, b, c] ∉ without_two ∧ [a, b, d] ∉ without_two :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The numbers of this table: for `a, b` one tail, for `a, b, c` one and the surplus, for all four five. -/
theorem counted : tails [a, b] without_two = 1 ∧ tails [b, a, c] without_two = 2 ∧ tails [a, c, d] without_two = 1 ∧
    tails (digits 4) without_two = 5 := by decide +kernel

/-- **The same list twice in the surplus.** Both orders of the two fields are tails. So the empty list isn't, by
`Glued.pair_count`. -/
theorem twice_two : let ws := [[a], [b], [c], [d], [a, b], [b, a], [a, b, c], [a, b, d], [c, a, b], [c, a, d],
      [c, b, d], [d, a, b], [d, a, c], [d, b, c], [a, d, c, b], [b, a, c, d], [b, d, c, a], [c, d, b, a]]
    Glued ws (digits 4) [[a, b], [a, b]] ∧ ws.Nodup ∧ tails [a, b] ws = 2 ∧ [] ∉ ws :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **The empty list in the surplus**, and `a, b` there is no tail. -/
theorem empty_pair : let ws := [[], [a], [b], [c], [d], [b, a], [a, b, c], [a, b, d], [c, a, b], [c, a, d], [c, b, d],
      [d, a, b], [d, a, c], [d, b, c], [a, d, c, b], [b, a, c, d], [b, d, c, a], [c, d, b, a]]
    Glued ws (digits 4) [[], [a, b]] ∧ ws.Nodup ∧ [a, b] ∉ ws :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The same with all four fields in place of two. -/
theorem empty_four : let ws := [[], [a], [b], [c], [d], [a, c, d], [a, d, b], [b, a, c], [b, c, d], [b, d, a],
      [c, a, b], [d, c, a], [d, c, b], [a, b, d, c], [a, c, b, d], [b, c, a, d], [c, d, b, a], [d, a, b, c]]
    Glued ws (digits 4) [[], [a, b, c, d]] ∧ ws.Nodup ∧ [a, b, c, d] ∉ ws :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **The empty tail twice more** in a tight table. The equations hold, with the empty list twice in the surplus. No
table without repetitions has that. -/
theorem empty_twice : Glued ([] :: [] :: four) (digits 4) [[], []] ∧ tails [] ([] :: [] :: four) = 3 ∧
    ∀ ws, Glued ws (digits 4) [[], []] → ws.Nodup → ¬ ∀ w ∈ ws, w.Nodup :=
  ⟨by decide +kernel, by decide +kernel, fun _ h hw hd =>
    absurd (h.empty_once (List.nodup_finRange 4) hw hd (by decide) List.mem_cons_self).1 (by decide +kernel)⟩

/-! ## Controls -/

abbrev x : Fin 2 := 0
abbrev y : Fin 2 := 1

/-- **With the empty tail twice** a surplus of one field needs no tail. -/
theorem needs_distinct : Glued [[], [], [x, y], [y, x]] (digits 2) [[x], [y]] ∧ [x] ∉ [[], [], [x, y], [y, x]] :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- **Without the empty tail** a surplus of two fields need not be a tail. -/
theorem needs_empty : let ws := [[x], [y], [y, x]]
    Glued ws (digits 2) [[x, y]] ∧ ws.Nodup ∧ [x, y] ∉ ws :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **With the empty list in the surplus** it need not be one either. -/
theorem needs_no_empty : let ws := [[], [x], [y], [y, x]]
    Glued ws (digits 2) [[], [x, y]] ∧ ws.Nodup ∧ [x, y] ∉ ws :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **All numbers are right, and it is no table.** `2, 1, 0` in place of `2, 0, 1` would make it one. -/
theorem wrong_order : let ws : List (List (Fin 3)) := [[], [0, 1], [0, 2], [1, 2], [2, 0, 1]]
    let vs : List (List (Fin 3)) := [[], [0, 1], [0, 2], [1, 2], [2, 1, 0]]
    Glued vs (digits 3) [] ∧ ¬ Glued ws (digits 3) [] ∧ ∀ S ∈ seqs (digits 3) 3, tails S ws = tails S vs :=
  ⟨by decide +kernel, fun h => absurd ((h 2 (by decide)).count_eq [1, 0]) (by decide +kernel),
    by decide +kernel⟩

/-- **A tight table without one of its tails** has no surplus that lacks the empty list and lists of `c, b`: the numbers
for `c, b` and `c` don't fit. -/
theorem one_less : ∀ rs, [] ∉ rs → tails [c, b] rs = 0 → ¬ Glued (four.erase [c, b]) (digits 4) rs := by
  intro rs ho hr h
  have e := h.pair_count (List.nodup_finRange 4) (x := c) (y := b) (by decide) (by decide) (by decide)
  rw [empty_zero.mpr ho, hr] at e
  exact absurd e (by decide +kernel)

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP93Counts.seven' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms seven
/-- info: 'Cleap.Tests.REP93Counts.seven_long' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms seven_long
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Support.Glued.support' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Glued.support
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Support.Glued.level' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Glued.level
/-- info: 'Cleap.Tests.REP93Counts.absent_three' depends on axioms: [propext] -/
#guard_msgs in #print axioms absent_three

end Cleap.Tests.REP93Counts
