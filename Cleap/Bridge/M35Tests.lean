import Cleap.Bridge.M21Client
import Cleap.Bridge.M35Chain

/-!
# Cleap.Bridge.M35Tests: several hidden unknowns taken out (step M35)

doc/TASK-LEAN-AFTER-588.md M35; doc/reports/REPORT-M35.md. In each system `a` is the first unknown, at the place 0, whose values are asked for. The
hidden ones are `t` at 1 and `s` at 2. A guard is its coefficients, in the order of the unknowns, and its constant. An order names places among all
unknowns.
-/

open Cleap.Source (Total Derives)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range
open Cleap.Bridge.M35Chain

namespace Cleap.Bridge.M35Tests

def rows (n : Nat) (s : Guards) : List Row := rowsOf (system (numIx .nil) 0 (query n s)).2

/-- What a run shows: the last rows, the places left in the original order, and the places of the links. Or why it stopped. -/
def shown (n : Nat) (order : List Nat) (s : Guards) (limit : Nat := 100) : Except M35Chain.Stop (List Row × List Nat × List Nat) :=
  (run limit n order (rows n s)).map fun r => (r.out, r.chain.kept n, r.chain.places)

/-- The hidden numbers put back for the visible ones `y`. -/
def lifted (n : Nat) (order : List Nat) (s : Guards) (y : List Nat) : Option (List Nat) :=
  (run 100 n order (rows n s)).toOption.map (·.chain.lift y)

/-! ## A range without an end -/

/-- `s ≤ t`, `t + s ≤ a`, `s ≥ 1`. -/
def atLeastTwo : Guards := [([0, -1, 1], 0), ([-1, 1, 1], 0), ([0, 0, -1], 1)]

/-- **First `s`, then `t`**: both have the place that the other links leave them. What is left says `a ≥ 2`, beside weaker rows. -/
theorem atLeastTwo_out : shown 3 [2, 1] atLeastTwo = .ok ([([-1], 0), ([-1], 1), ([-1], 0), ([-1], 1), ([-1], 1), ([-1], 2)], [0], [2, 1]) := by rfl

theorem holds_cons {r : Row} {rs : List Row} {y : List Nat} (h : value r y ≤ 0) (hs : Holds rs y) : Holds (r :: rs) y := fun _ hm => by
  cases hm with
  | head => exact h
  | tail _ hm => exact hs _ hm

/-- **All values of the term**: exactly the numbers from 2 on. No unknown has an upper bound, and the values have none. -/
theorem atLeastTwo_values (m : Nat) : Derives .nil (query 3 atLeastTwo) (.ofNat m) ↔ 2 ≤ m := by
  have hn : (system (numIx .nil) 0 (query 3 atLeastTwo)).1 = 3 := by decide +kernel
  have hs : (run 100 (system (numIx .nil) 0 (query 3 atLeastTwo)).1 [2, 1] (rows 3 atLeastTwo)).map (fun r =>
      (r.out, r.chain.kept (system (numIx .nil) 0 (query 3 atLeastTwo)).1, r.chain.places)) = .ok ([([-1], 0), ([-1], 1), ([-1], 0), ([-1], 1), ([-1], 1), ([-1], 2)], [0], [2, 1]) := by
    rfl
  cases hr : run 100 (system (numIx .nil) 0 (query 3 atLeastTwo)).1 [2, 1] (rows 3 atLeastTwo) with
  | error _ => rw [hr] at hs; cases hs
  | ok r =>
    rw [hr] at hs
    have ho : r.out = [([-1], 0), ([-1], 1), ([-1], 0), ([-1], 1), ([-1], 1), ([-1], 2)] := (Prod.mk.inj (Except.ok.inj hs)).1
    have hk : r.chain.kept (system (numIx .nil) 0 (query 3 atLeastTwo)).1 = [0] := (Prod.mk.inj (Prod.mk.inj (Except.ok.inj hs)).2).1
    rw [derives_iff_visible (by decide +kernel) hr (congrArg List.head? hk) (Total.ofNat m) (PairSound.num?_ofNat m), hn, ho]
    constructor
    · rintro ⟨ys, hl, h⟩
      match ys, hl with
      | [], _ =>
        have : (-1 : Int) * m + 0 + 2 ≤ 0 := h ([-1], 2) (by decide)
        omega
    · intro hm
      have two : (-1 : Int) * m + 0 + 2 ≤ 0 := by omega
      have one : (-1 : Int) * m + 0 + 1 ≤ 0 := by omega
      have zero : (-1 : Int) * m + 0 + 0 ≤ 0 := by omega
      exact ⟨[], rfl, holds_cons zero <| holds_cons one <| holds_cons zero <| holds_cons one <| holds_cons one <| holds_cons two fun _ h => nomatch h⟩

/-! ## An order that is refused -/

/-- **First `t`**: then `s ≤ t ≤ a - s` leaves `2 s ≤ a`, and `s` can't go any more. The check before each link finds it, with the row. -/
theorem other_order : shown 3 [1, 2] atLeastTwo = .error (.unsupported 2 1 ⟨2, 2⟩) := by rfl

/-- **A refusal isn't emptiness.** With `a ≤ 1` as well there is no solution, and without it there is one. The refusal is the same. -/
theorem refused_both :
    shown 3 [1, 2] (atLeastTwo ++ [([1, 0, 0], -1)]) = .error (.unsupported 2 1 ⟨3, 2⟩) ∧
    (∀ m, ¬ (m ≤ 1 ∧ 2 ≤ m)) ∧ Derives .nil (query 3 atLeastTwo) (.ofNat 2) :=
  ⟨by rfl, fun _ h => by omega, (atLeastTwo_values 2).mpr (Nat.le_refl 2)⟩

/-- `2 s ≤ t`, `t ≤ s + a`, `s ≥ 1`. -/
def becomes : Guards := [([0, -1, 2], 0), ([-1, 1, -1], 0), ([0, 0, -1], 1)]

/-- **It goes the other way too**: here `s` has a 2 at the start, and it can't be the first. Once `t` is out, its coefficients are ones. So looking at the
first rows alone would refuse a chain that works. -/
theorem becomes_supported :
    shown 3 [2, 1] becomes = .error (.unsupported 2 0 ⟨0, 2⟩) ∧
    shown 3 [1, 2] becomes = .ok ([([-1], 0), ([-1], 1), ([-2], 0)], [0], [1, 1]) := ⟨by rfl, by rfl⟩

/-! ## Two orders, one relation, other hidden numbers -/

/-- `a ≤ t + s`, `t ≤ a`, `s ≤ a`, `a ≤ 3`. -/
def shared : Guards := [([1, -1, -1], 0), ([-1, 1, 0], 0), ([-1, 0, 1], 0), ([1, 0, 0], -3)]

/-- **Both orders leave the same relation**, by the theorem for all orders. -/
theorem shared_relation {r r' : Result (rows 3 shared)} (h : run 100 3 [1, 2] (rows 3 shared) = .ok r) (h' : run 100 3 [2, 1] (rows 3 shared) = .ok r')
    (m : Nat) : Holds r.out [m] ↔ Holds r'.out [m] := run_perm (List.Perm.swap 2 1 []) h h' rfl

/-- **The hidden numbers differ.** Each is the least for what is there when it comes back, and the one that comes back first gets zero. Both points satisfy
the rows, and neither is below the other. -/
theorem shared_points :
    lifted 3 [1, 2] shared [3] = some [3, 3, 0] ∧ lifted 3 [2, 1] shared [3] = some [3, 0, 3] ∧
    ([[3, 3, 0], [3, 0, 3]].all fun z => (rows 3 shared).all fun r => decide (value r z ≤ 0)) = true := ⟨by rfl, by rfl, by decide +kernel⟩

/-! ## Places -/

/-- **A place that comes twice is refused**, and so is one that no unknown has. A link with the same place as the one before is right: with `t` out, `s` is the one at 1. -/
theorem places :
    shown 3 [1, 1] shared = .error (.absent 1 1) ∧ shown 3 [3] shared = .error (.absent 3 0) ∧
    ((shown 3 [1, 2] shared).toOption.map fun x => x.2.2) = some [1, 1] ∧ ((shown 3 [2, 1] shared).toOption.map fun x => x.2.2) = some [2, 1] :=
  ⟨by rfl, by rfl, by rfl, by rfl⟩

/-- `a + 1 ≤ t`, `a ≤ 2`, and no guard has `s`. -/
def unused : Guards := [([1, -1, 0], 1), ([1, 0, 0], -2)]

/-- **A hidden unknown in no row** goes without a change to the rows, and comes back as 0. -/
theorem unused_out :
    shown 3 [2] unused = .ok ([([1, -1], 1), ([1, 0], -2)], [0, 1], [2]) ∧ lifted 3 [2] unused [2, 3] = some [2, 3, 0] ∧
    shown 3 [2, 1] unused = .ok ([([1], -2)], [0], [2, 1]) ∧ lifted 3 [2, 1] unused [2] = some [2, 3, 0] := ⟨by rfl, by rfl, by rfl, by rfl⟩

/-- **The visible unknown can be any.** With `a` and `s` out, `t` is left, and `kept` says so. -/
theorem middle_kept : shown 3 [0, 2] unused = .ok ([([-1], 1), ([0], -2)], [1], [0, 1]) := by rfl

/-- `a ≤ t`, `t ≤ s`: every value works. -/
def climbs : Guards := [([1, -1, 0], 0), ([0, 1, -1], 0)]

/-- **Original places can't be used as they are.** Once `t` is out, no unknown has the place 2. Step M29 finds no coefficient there, so it leaves the rows as
they are, and `s` with them. The last rows then refuse the value 3, which has the solution (3, 3, 3). That is what `Fits` is for, and the driver's own places
are right. -/
theorem raw_places :
    (∃ (out : List Row) (c : Chain (rows 3 climbs) out), c.places = [1, 2] ∧ ¬ Holds out [3] ∧ ∀ m, ¬ c.Fits 3 m) ∧
    Holds (rows 3 climbs) [3, 3, 3] ∧ shown 3 [1, 2] climbs = .ok ([], [0], [1, 1]) := by
  refine ⟨⟨[([0, -1], 0), ([1, -1], 0)], .take 1 ⟨[], [([1, 0], 0)], [([0, -1], 0)]⟩ (by rfl)
      (.take 2 ⟨[([0, -1], 0), ([1, -1], 0)], [], []⟩ (by rfl) .done), rfl, ?_, ?_⟩, ?_, by rfl⟩
  · exact fun h => absurd (h ([1, -1], 0) (.tail _ (.head _))) (by decide)
  · exact fun _ h => absurd h.2.1 (by decide)
  · exact holds_cons (by decide) (holds_cons (by decide) fun _ h => nomatch h)

/-! ## The limit on rows -/

/-- `t` and `s` each between two pairs of bounds from `a`. -/
def grows : Guards :=
  [([1, -1, 0], 0), ([0, -1, -1], 1), ([0, -1, 1], 0), ([-1, 1, 0], 0), ([0, 1, 0], -5), ([0, 1, -1], -2)]

/-- **Three lower and three upper bounds** leave 12 rows. With a limit of 11 the driver stops before it makes them, with the number that it needs. -/
theorem limited :
    shown 3 [1] grows 11 = .error (.rows 1 0 12) ∧ ((run 12 3 [1] (rows 3 grows)).toOption.map fun r => (r.out.length, r.chain.counts)) = some (12, [12]) :=
  ⟨by rfl, by rfl⟩

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M35Chain.visible_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M35Chain.visible_iff
/--
info: 'Cleap.Bridge.M35Chain.same_visible' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M35Chain.same_visible
/--
info: 'Cleap.Bridge.M35Chain.empty_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M35Chain.empty_iff
/--
info: 'Cleap.Bridge.M35Chain.run_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M35Chain.run_iff
/--
info: 'Cleap.Bridge.M35Chain.run_perm' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M35Chain.run_perm
/--
info: 'Cleap.Bridge.M35Chain.derives_iff_visible' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M35Chain.derives_iff_visible
/--
info: 'Cleap.Bridge.M35Tests.atLeastTwo_values' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms atLeastTwo_values
/--
info: 'Cleap.Bridge.M35Tests.shared_relation' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms shared_relation

end Cleap.Bridge.M35Tests
