import Cleap.Bridge.M21Client
import Cleap.Bridge.M29Range

/-!
# Cleap.Bridge.M29Tests: ranges of values with a hidden unknown (step M29)

doc/TASK-LEAN-AFTER-554.md M29; doc/reports/REPORT-M29.md. In each system `a` is the first unknown, whose values are asked for, and `t` is the
hidden one at the place 1. A guard is its coefficients, in the order of the unknowns, and its constant.
-/

open Cleap.Source (Env Tm Val Total Derives)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range

namespace Cleap.Bridge.M29Tests

def rows (s : Guards) : List Con := s.zipIdx.map fun ((cs, k), i) => ⟨i + 1, cs, k⟩

/-- The rows of the term are those of the text, so that the tables below are about the term. -/
theorem system_rows {n : Nat} {s : Guards} (h : system (numIx .nil) 0 (query n s) = (n, rows s))
    (hf : FirstResult .nil (query n s) = true) {hidden : Nat} {lss : List (List Int)} {work : Nat} {es : Table}
    (hc : certify n (rows s) hidden lss work = .table es) (m : Nat) :
    Derives .nil (query n s) (.ofNat m) ↔ ∃ z, es[m]? = some (some z) := by
  refine derives_iff_table (hidden := hidden) (lss := lss) (work := work) hf ?_ (Total.ofNat m) (PairSound.num?_ofNat m)
  rw [h]; exact hc

/-! ## A hidden unknown that no row bounds -/

/-- `a = 2 b`, `b ≤ 3`, `a + 1 ≤ t`, `5 ≤ t + b`, with the unknowns `a`, `t`, `b`. -/
def doubles : Guards := [([1, 0, -2], 0), ([-1, 0, 2], 0), ([0, 0, 1], -3), ([1, -1, 0], 1), ([0, -1, -1], 5)]

/-- **The box of step M25 refuses it**, whatever the multipliers and the work: from 0, 5, 0 the number `t` grows for ever. -/
theorem doubles_blocked (lss : List (List Int)) (work : Nat) : ∃ why, judge true 3 (rows doubles) lss work = .refused why :=
  unbounded_blocks (z := [0, 5, 0]) (r := [0, 1, 0]) (d := 1) (i := 1) (by decide) rfl (by decide) (by decide) (by decide) (by decide) lss work

/-- **The table**: the sides are `a ≤ 6` and `b ≤ 3`, from the three rows without `t`. Each point is `a`, `t`, `b`, and `t` is the larger of its two
lower bounds. The odd numbers between are excluded. -/
theorem doubles_table : certify 3 (rows doubles) 0 [[1, 0, 2], [0, 0, 1]] 20 = .table
    [some [0, 5, 0], none, some [2, 4, 1], none, some [4, 5, 2], none, some [6, 7, 3]] := by decide +kernel

/-- **The values of the term, all of them**: a range is excluded inside the table and everything beyond it. -/
theorem doubles_values (m : Nat) : Derives .nil (query 3 doubles) (.ofNat m) ↔ m ∈ [0, 2, 4, 6] := by
  rw [system_rows (by decide +kernel) (by decide +kernel) doubles_table m]
  rcases m with _ | _ | _ | _ | _ | _ | _ | m
  · exact ⟨fun _ => by decide, fun _ => ⟨_, rfl⟩⟩
  · exact ⟨fun ⟨_, h⟩ => (nomatch h), fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => ⟨_, rfl⟩⟩
  · exact ⟨fun ⟨_, h⟩ => (nomatch h), fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => ⟨_, rfl⟩⟩
  · exact ⟨fun ⟨_, h⟩ => (nomatch h), fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => ⟨_, rfl⟩⟩
  · refine ⟨fun ⟨_, h⟩ => (nomatch h), fun h => ?_⟩
    have := (by decide : ∀ x ∈ [0, 2, 4, 6], x ≤ 6) _ h
    exact absurd this (by omega)

/-! ## One number for several rows -/

/-- `a ≤ t`, `3 ≤ t`, `t ≤ 2 a`, `a ≤ 4`. -/
def between : Guards := [([1, -1], 0), ([0, -1], 3), ([-2, 1], 0), ([1, 0], -4)]

/-- **The rows with `t` need one number for all.** At 1 the number 1 serves the first and the third row, and 3 serves the first and the second, but
the second and the third share none. So the table excludes 1, and 0 in the same way. At 2 the largest lower bound is 3, and at 4 it is 4. -/
theorem between_table :
    certify 2 (rows between) 0 [[1, 0, 0, 0]] 20 = .table [none, none, some [2, 3], some [3, 3], some [4, 4]] ∧
    -- at 1, first with `t = 1` and then with `t = 3`
    ((rows between).map (·.holds [1, 1])) = [true, false, true, true] ∧ ((rows between).map (·.holds [1, 3])) = [true, true, false, true] := by
  decide +kernel

theorem between_values (m : Nat) : Derives .nil (query 2 between) (.ofNat m) ↔ 2 ≤ m ∧ m ≤ 4 := by
  rw [system_rows (by decide +kernel) (by decide +kernel) between_table.1 m]
  rcases m with _ | _ | _ | _ | _ | m
  · exact ⟨fun ⟨_, h⟩ => (nomatch h), fun h => absurd h (by decide)⟩
  · exact ⟨fun ⟨_, h⟩ => (nomatch h), fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => ⟨_, rfl⟩⟩
  · exact ⟨fun _ => by decide, fun _ => ⟨_, rfl⟩⟩
  · exact ⟨fun _ => by decide, fun _ => ⟨_, rfl⟩⟩
  · exact ⟨fun ⟨_, h⟩ => (nomatch h), fun ⟨_, h⟩ => absurd h (by omega)⟩

/-- **The pairs are needed**: with each upper bound only against zero, 1 would pass. -/
theorem between_pairs : (split 1 0 (rowsOf (rows between))).toOption.map (fun p =>
      ((p.free ++ p.uppers).all fun r => decide (value r [1] ≤ 0), p.project.all fun r => decide (value r [1] ≤ 0))) = some (true, false) := by
  decide +kernel

/-! ## Bounds that are missing or contradictory -/

/-- `3 ≤ t`, `t ≤ 2`, `a ≤ 1`. -/
def contradictory : Guards := [([0, -1], 3), ([0, 1], -2), ([1, 0], -1)]

/-- **Contradictory bounds** exclude every value: by the search, and at once by the multiplier of the pair, which says `1 ≤ 0`. -/
theorem contradictory_table :
    certify 2 (rows contradictory) 0 [[1, 0, 0]] 20 = .table [none, none] ∧ certify 2 (rows contradictory) 0 [[0, 0, 1]] 20 = .table [] := by
  decide +kernel

theorem contradictory_values (m : Nat) : ¬ Derives .nil (query 2 contradictory) (.ofNat m) := by
  rw [system_rows (by decide +kernel) (by decide +kernel) contradictory_table.2 m]
  exact fun ⟨_, h⟩ => nomatch h

/-- **No lower bound** (`a + t ≤ 3`): zero is the one that is always there. **No upper bound** (`a + 2 ≤ t`, `a ≤ 1`). **No row with the hidden
unknown** (`a ≤ 1`). An upper bound below zero (`t + 1 ≤ a`, `a ≤ 1`) excludes 0. -/
theorem missing_bounds :
    certify 2 (rows [([1, 1], -3)]) 0 [[1]] 9 = .table [some [0, 0], some [1, 0], some [2, 0], some [3, 0]] ∧
    certify 2 (rows [([1, -1], 2), ([1, 0], -1)]) 0 [[1]] 9 = .table [some [0, 2], some [1, 3]] ∧
    certify 2 (rows [([1, 0], -1)]) 0 [[1]] 9 = .table [some [0, 0], some [1, 0]] ∧
    certify 2 (rows [([-1, 1], 1), ([1, 0], -1)]) 0 [[1, 0]] 9 = .table [none, some [1, 0]] := by decide +kernel

/-! ## Refusals. None of them says anything about a value. -/

/-- `a = 2 t`, `a ≤ 3`. -/
def halved : Guards := [([1, -2], 0), ([-1, 2], 0), ([1, 0], -3)]

/-- **A coefficient of two is refused**, with its row, whatever the multipliers. -/
theorem halved_refused (lss : List (List Int)) (work : Nat) : certify 2 (rows halved) 0 lss work = .stopped (.unsupported ⟨0, -2⟩) :=
  certify_unsupported (by decide) rfl

/-- **And it must be**: added up as if the two were ones, the rows for `a` alone allow 1, and no `t` completes it. So the projection would no longer
be exact, and a table would have a value that the query doesn't give. -/
theorem halved_unsound :
    ([(([0] : List Int), (0 : Int)), ([1], -3)].all fun r => decide (value r [1] ≤ 0)) = true ∧ ∀ t : Nat, ¬ Sol (rows halved) [1, t] := by
  refine ⟨by decide +kernel, fun t h => ?_⟩
  have h1 : 1 * ((1 : Nat) : Int) + (-2 * (t : Int) + 0) + 0 ≤ 0 := of_decide_eq_true (h ⟨1, [1, -2], 0⟩ (by decide))
  have h2 : -1 * ((1 : Nat) : Int) + (2 * (t : Int) + 0) + 0 ≤ 0 := of_decide_eq_true (h ⟨2, [-1, 2], 0⟩ (by decide))
  omega

/-- The hidden place isn't an unknown; a side that the multipliers don't give; a list of multipliers too few; too little work, at the value 1. -/
theorem refusals :
    certify 2 (rows between) 1 [[1, 0, 0, 0]] 20 = .stopped (.place 2) ∧
    certify 2 (rows between) 0 [[0, 1, 0, 0]] 20 = .stopped (.range (.side 0 (.leftover 0 (-2)))) ∧
    certify 3 (rows doubles) 0 [[1, 0, 2]] 20 = .stopped (.range (.count 2 1)) ∧
    certify 3 (rows doubles) 0 [[1, 0, 2], [0, 0, 1]] 2 = .stopped (.spent 1) := by decide +kernel

/-! ## A public number -/

/-- `let t := free; let a := free; a ≤ p &> a + 1 ≤ t &> a`. -/
def upTo : Tm [.nat] .nat :=
  .let_ .free (.let_ .free (.guard (.atom .le [(1, .here), (-1, .there (.there .here))] 0)
    (.guard (.atom .le [(1, .here), (-1, .there .here)] 1) (.var .here))))

/-- The table of `upTo` at the public value `p`. -/
def upToAt (p : Val .nat) : Reply :=
  let s := system (numIx (.cons p .nil)) 0 upTo
  certify s.1 s.2 0 [[1]] 9

/-- **The range follows the public number**: 0 to 2 at 2, and 0 alone at 0. Without a public value the term is outside the grammar, although the rows,
which read it as 0, have a table. -/
theorem upTo_tables :
    upToAt (.ofNat 2) = .table [some [0, 1], some [1, 2], some [2, 3]] ∧ upToAt (.ofNat 0) = .table [some [0, 1]] ∧
    FirstResult (.cons (.ofNat 2) .nil) upTo = true ∧ FirstResult (.cons .bot .nil) upTo = false ∧ upToAt .bot = .table [some [0, 1]] := by
  decide +kernel

theorem upTo_at_two (m : Nat) : Derives (.cons (.ofNat 2) .nil) upTo (.ofNat m) ↔ m ≤ 2 := by
  rw [derives_iff_table (hidden := 0) (lss := [[1]]) (work := 9) upTo_tables.2.2.1 upTo_tables.1 (Total.ofNat m) (PairSound.num?_ofNat m)]
  rcases m with _ | _ | _ | m
  · exact ⟨fun _ => by decide, fun _ => ⟨_, rfl⟩⟩
  · exact ⟨fun _ => by decide, fun _ => ⟨_, rfl⟩⟩
  · exact ⟨fun _ => by decide, fun _ => ⟨_, rfl⟩⟩
  · exact ⟨fun ⟨_, h⟩ => (nomatch h), fun h => absurd h (by omega)⟩

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M29Range.project_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms project_iff
/--
info: 'Cleap.Bridge.M29Range.Parts.At.witness_least' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Parts.At.witness_least
/--
info: 'Cleap.Bridge.M29Range.unbounded_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms unbounded_iff
/--
info: 'Cleap.Bridge.M29Range.certify_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms certify_iff
/--
info: 'Cleap.Bridge.M29Range.certify_point' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms certify_point
/--
info: 'Cleap.Bridge.M29Range.derives_iff_table' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms derives_iff_table
/--
info: 'Cleap.Bridge.M29Tests.doubles_blocked' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms doubles_blocked
/--
info: 'Cleap.Bridge.M29Tests.doubles_values' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms doubles_values
/--
info: 'Cleap.Bridge.M29Tests.between_values' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms between_values
/--
info: 'Cleap.Bridge.M29Tests.halved_unsound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms halved_unsound
/--
info: 'Cleap.Bridge.M29Tests.upTo_at_two' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms upTo_at_two

end Cleap.Bridge.M29Tests
