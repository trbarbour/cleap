import Cleap.Bridge.M21Client
import Cleap.Bridge.M53Mixed

/-!
# Cleap.Bridge.M53Tests: several hidden unknowns with mixed coefficients (step M53)

doc/TASK-LEAN-AFTER-654.md M53; doc/reports/REPORT-M53.md. In each system `a` is the first unknown, whose values are asked for. A guard is its coefficients,
in the order of the unknowns, and its constant. An order names places among all unknowns.
-/

open Cleap.Source (Total Derives)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range (value)
open Cleap.Bridge.M36Even hiding Stop
open Cleap.Bridge.M44Scale (Left)
open Cleap.Bridge.M53Mixed

namespace Cleap.Bridge.M53Tests

def rows (n : Nat) (s : Guards) : List Row := rowsOf (system (numIx .nil) 0 (query n s)).2

/-- An end without its proofs. -/
inductive Shown where
  | complete (rows : List Row)
  | residual (at_ magnitude : Nat) (needs : List Need)
  | wide (at_ needed : Nat)
  | absent (at_ : Nat)
  deriving DecidableEq, Repr

def endShown {m : Nat} {rows : List Row} : End m rows → Shown
  | .complete => .complete rows
  | .residual x _ l _ _ => .residual x l.magnitude l.needs
  | .wide x needed => .wide x needed
  | .absent x => .absent x

/-- The end, the magnitudes of the links, what is out, what isn't, and what is kept. -/
def shown (n : Nat) (order : List Nat) (s : Guards) (limit : Nat := 100) : Shown × List Nat × List Nat × List Nat × List Nat :=
  let o := run limit n order (rows n s)
  (endShown o.fin, o.chain.magnitudes, o.taken, o.todo, o.kept)

/-- The point with the hidden numbers put back, if what is left holds at `y`. -/
def lifted (n : Nat) (order : List Nat) (s : Guards) (y : List Nat) : Option (List Nat) :=
  let o := run 100 n order (rows n s)
  if o.Holds y then some (o.lift y) else none

/-! ## Two mixed columns -/

/-- `1 ≤ s`, `s ≤ 2t`, `2t + 3s ≤ a`, with `t` at 1 and `s` at 2. -/
def five : Guards := [([0, 0, -1], 1), ([0, -2, 1], 0), ([-1, 2, 3], 0)]

/-- **First `s`, then `t`**: the columns have the magnitudes 3 and 6, and only rows are left. The last one says `3a ≥ 15`. -/
theorem five_out : shown 3 [2, 1] five =
    (.complete [([-3], 0), ([-3], 9), ([-3], 0), ([-3], 9), ([-3], 6), ([-3], 15)], [3, 6], [2, 1], [], [0]) := by rfl

/-- **The other order ends at once with a condition on remainders**: `s ≤ 2t ≤ a - 3s`. It comes back with the end, `s` is still there, and no link is lost. -/
theorem five_stops : shown 3 [1, 2] five =
    (.residual 1 2 [.row ([0, -1], 1), .row ([-1, 3], 0), .parity ([0, 1], 0) ([-1, 3], 0)], [], [1], [2], [0, 2]) := by rfl

/-- **All values of the term**: exactly the numbers from 5 on. -/
theorem five_values (m : Nat) : Derives .nil (query 3 five) (.ofNat m) ↔ 5 ≤ m := by
  have hn : (system (numIx .nil) 0 (query 3 five)).1 = 3 := by decide +kernel
  rw [derives_iff_visible (by decide +kernel) (run 100 (system (numIx .nil) 0 (query 3 five)).1 [2, 1] (rows 3 five)) (by decide +kernel) (Total.ofNat m)
    (PairSound.num?_ofNat m), hn]
  have hs : (run 100 3 [2, 1] (rows 3 five)).size = 1 := by rfl
  show (∃ ys : List Nat, ys.length + 1 = (run 100 3 [2, 1] (rows 3 five)).size ∧ Holds [([-3], 0), ([-3], 9), ([-3], 0), ([-3], 9), ([-3], 6), ([-3], 15)] (m :: ys)) ↔ _
  rw [hs]
  constructor
  · rintro ⟨ys, hl, h⟩
    match ys, hl with
    | [], _ => have : (-3 : Int) * m + 0 + 15 ≤ 0 := h ([-3], 15) (by decide); omega
  · intro hm
    have key : ∀ k : Int, k ≤ 15 → value ([-3], k) [m] ≤ 0 := fun k hk => by show (-3 : Int) * m + 0 + k ≤ 0; omega
    refine ⟨[], rfl, fun r hr => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact key _ (by decide)

/-- **The way back through both links**: 5 gets `t = 1` and `s = 1`, and 4 has no point. From the other end `s` is still visible. -/
theorem five_points : lifted 3 [2, 1] five [5] = some [5, 1, 1] ∧ lifted 3 [2, 1] five [4] = none ∧ lifted 3 [1, 2] five [9, 2] = some [9, 1, 2] ∧
    lifted 3 [1, 2] five [5, 0] = none := by decide +kernel

/-! ## A condition on remainders must not be dropped -/

/-- **A broken driver**: it forgets each condition and goes on with the rows. -/
def careless (n : Nat) : List Nat → List Row → List Row
  | [], rows => rows
  | i :: is, rows => match M44Scale.takeOutAny n i rows with
    | .error _ => rows
    | .ok l => careless (n - 1) is (l.needs.filterMap fun | .row r => some r | .parity _ _ => none)

/-- **It gives a wrong value.** After `t` it goes on with `s`, which then has the place 1. What is left says `a ≥ 3`, but the term doesn't have the value 3.
The driver's own last rows refuse it. -/
theorem careless_wrong : careless 3 [1, 1] (rows 3 five) = [([-1], 0), ([-1], 3)] ∧ Holds (careless 3 [1, 1] (rows 3 five)) [3] ∧
    ¬ Derives .nil (query 3 five) (.ofNat 3) ∧ lifted 3 [2, 1] five [3] = none :=
  ⟨by rfl, by unfold Holds; decide +kernel, fun h => absurd ((five_values 3).mp h) (by decide), by decide +kernel⟩

/-! ## The first real condition on remainders, at the second link -/

/-- `a ≤ 2t`, `2t ≤ b`, `s ≤ t`, with `b` at 1, `t` at 2 and `s` at 3. -/
def late : Guards := [([1, 0, -2, 0], 0), ([0, -1, 2, 0], 0), ([0, 0, -1, 1], 0)]

/-- **One link, and then the end**: `s` goes with rows only, and `t` leaves `a ≤ 2t ≤ b`. Both are out, so nothing is left to do, but the answer isn't rows. -/
theorem late_stops : shown 4 [3, 2] late =
    (.residual 2 2 [.row ([0, -1], 0), .parity ([1, 0], 0) ([0, -1], 0), .row ([0, -1], 0)], [1], [3, 2], [], [0, 1]) := by rfl

/-- **This condition is a real one**: no list of rows says what is left. So going on with rows isn't just unproved here, it is impossible. -/
theorem late_real : ¬ ∃ rs : List Row, ∀ a b : Nat, Holds rs [a, b] ↔ (run 100 4 [3, 2] (rows 4 late)).Holds [a, b] := fun ⟨rs, h⟩ => by
  refine no_rows ⟨rs, fun a b => (h a b).trans ?_⟩
  show AllHold 2 [.row ([0, -1], 0), .parity ([1, 0], 0) ([0, -1], 0), .row ([0, -1], 0)] [a, b] ↔ _
  have hb : (0 : Int) * a + (-1 * b + 0) + 0 ≤ 0 := by omega
  constructor
  · intro h
    obtain ⟨t, h1, h2⟩ := (parity_iff (d := 2) (by decide)).mp (h (.parity ([1, 0], 0) ([0, -1], 0)) (.tail _ (.head _)))
    have h1 : (1 : Int) * a + (0 * b + 0) + 0 ≤ 2 * t := h1
    have h2 : (0 : Int) * a + (-1 * b + 0) + 0 + 2 * t ≤ 0 := h2
    exact ⟨t.toNat, by omega, by omega⟩
  · rintro ⟨t, h1, h2⟩ q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hb
    rcases List.mem_cons.mp hq with rfl | hq
    · refine (parity_iff (d := 2) (by decide)).mpr ⟨t, ?_, ?_⟩
      · show (1 : Int) * a + (0 * b + 0) + 0 ≤ 2 * t; omega
      · show (0 : Int) * a + (-1 * b + 0) + 0 + 2 * t ≤ 0; omega
    · cases hq with
      | head => exact hb
      | tail _ hq => cases hq

/-- **The rows alone are too weak**: at (1, 1) they hold, and the condition doesn't. No even number lies between. -/
theorem late_points : [[0, 0], [1, 1], [1, 2], [3, 3], [3, 5]].map (lifted 4 [3, 2] late) =
    [some [0, 0, 0, 0], none, some [1, 2, 1, 0], none, some [3, 5, 2, 0]] := by decide +kernel

/-- `a ≤ 2t ≤ 3a`. -/
def loose : Guards := [([1, -2], 0), ([-3, 2], 0)]

/-- **The driver can end where rows would do.** Every `a` has such a `t`, so no row is needed at all. The driver doesn't see that: it goes by the form of
the needs, and rows are proved for that form only. Nothing false is said. -/
theorem loose_stops : (shown 2 [1] loose).1 = .residual 1 2 [.row ([-3], 0), .parity ([1], 0) ([-3], 0)] ∧
    ∀ a : Nat, (run 100 2 [1] (rows 2 loose)).Holds [a] := by
  refine ⟨by rfl, fun a => (outcome_iff _ rfl).mpr ⟨[a, (a + 1) / 2], rfl, fun r hr => ?_, rfl⟩⟩
  cases hr with
  | head => show (1 : Int) * a + (-2 * ((a + 1) / 2 : Nat) + 0) + 0 ≤ 0; omega
  | tail _ hr => cases hr with
    | head => show (-3 : Int) * a + (2 * ((a + 1) / 2 : Nat) + 0) + 0 ≤ 0; omega
    | tail _ hr => cases hr

/-! ## Two orders, one relation, other hidden numbers -/

/-- `a ≤ 2t + 3s`. -/
def either : Guards := [([1, -2, -3], 0)]

/-- **Both orders leave the same relation**, by the theorem for all orders. -/
theorem either_relation (m : Nat) : (run 100 3 [1, 2] (rows 3 either)).Holds [m] ↔ (run 100 3 [2, 1] (rows 3 either)).Holds [m] :=
  run_perm (limit := 100) (limit' := 100) (n := 3) (order := [1, 2]) (order' := [2, 1]) (rows := rows 3 either) (y := [m])
    (show [1, 2].Perm [2, 1] from .swap 2 1 []) rfl

/-- **The hidden numbers differ**, though each link finds the least one for what is there. The unknown that went last comes back first and gets 0. Both points
satisfy the guard, and neither is below the other. So a point isn't a normal form of the answer. -/
theorem either_points : lifted 3 [1, 2] either [6] = some [6, 3, 0] ∧ lifted 3 [2, 1] either [6] = some [6, 0, 2] ∧
    Holds (rows 3 either) [6, 3, 0] ∧ Holds (rows 3 either) [6, 0, 2] :=
  ⟨by decide +kernel, by decide +kernel, by unfold Holds; decide, by unfold Holds; decide⟩

/-! ## Against step M35 -/

/-- `s ≤ t`, `t + s ≤ a`, `s ≥ 1`, from step M35's tests. -/
def atLeastTwo : Guards := [([0, -1, 1], 0), ([-1, 1, 1], 0), ([0, 0, -1], 1)]

/-- **An order that step M35 refuses**: with `t` out, `s` has a 2. Here the column is scaled and the chain goes on. -/
theorem farther : (M35Chain.run 100 3 [1, 2] (rows 3 atLeastTwo)).toOption.isNone = true ∧
    shown 3 [1, 2] atLeastTwo = (.complete [([-2], 0), ([-1], 0), ([-2], 2), ([-1], 2)], [1, 2], [1, 2], [], [0]) := ⟨by rfl, by rfl⟩

/-! ## Places, absent columns and the limit -/

/-- **A wrong place ends the chain, and what was done before is kept**: a place that comes twice, one that no unknown has, and one with no unknown at all. -/
theorem places :
    shown 3 [2, 1, 2] five = (.absent 2, [3, 6], [2, 1], [2], [0]) ∧ shown 3 [2, 7, 1] five = (.absent 7, [3], [2], [7, 1], [0, 1]) ∧
    shown 1 [0, 0] [([1], -1)] = (.absent 0, [1], [0], [0], []) := ⟨by rfl, by rfl, by rfl⟩

/-- `a + 1 ≤ 2t`, and no guard has `s`. -/
def unused : Guards := [([1, -2, 0], 1)]

/-- **An unknown in no row** goes with the magnitude 1 and without a change to the rows, and comes back as 0. -/
theorem unused_out : shown 3 [2] unused = (.complete [([1, -2], 1)], [1], [2], [], [0, 1]) ∧ lifted 3 [2, 1] unused [2] = some [2, 2, 0] :=
  ⟨by rfl, by decide +kernel⟩

/-- **The limit on rows** ends the chain before the needs are made, with the number that there would be. A limit of 4 is enough for the first link here. -/
theorem limited : shown 3 [2, 1] five 3 = (.wide 2 4, [], [], [2, 1], [0, 1, 2]) ∧ (shown 3 [2, 1] five 4).1 = .wide 1 6 ∧
    (run 6 3 [2, 1] (rows 3 five)).chain.counts = [4, 6] := ⟨by rfl, by rfl, by rfl⟩

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M53Mixed.outcome_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M53Mixed.outcome_iff
/--
info: 'Cleap.Bridge.M53Mixed.lift_solution' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M53Mixed.lift_solution
/--
info: 'Cleap.Bridge.M53Mixed.same_visible' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M53Mixed.same_visible
/--
info: 'Cleap.Bridge.M53Mixed.empty_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M53Mixed.empty_iff
/--
info: 'Cleap.Bridge.M53Mixed.rowsOnly_none' does not depend on any axioms
-/
#guard_msgs in
#print axioms M53Mixed.rowsOnly_none
/--
info: 'Cleap.Bridge.M53Mixed.run_order' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M53Mixed.run_order
/--
info: 'Cleap.Bridge.M53Mixed.run_kept' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M53Mixed.run_kept
/--
info: 'Cleap.Bridge.M53Mixed.run_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M53Mixed.run_iff
/--
info: 'Cleap.Bridge.M53Mixed.run_perm' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M53Mixed.run_perm
/--
info: 'Cleap.Bridge.M53Mixed.run_absent' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M53Mixed.run_absent
/--
info: 'Cleap.Bridge.M53Mixed.run_counts' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M53Mixed.run_counts
/--
info: 'Cleap.Bridge.M53Mixed.run_extends' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M53Mixed.run_extends
/--
info: 'Cleap.Bridge.M53Mixed.derives_iff_visible' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M53Mixed.derives_iff_visible
/--
info: 'Cleap.Bridge.M53Tests.five_values' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms five_values
/--
info: 'Cleap.Bridge.M53Tests.careless_wrong' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms careless_wrong
/--
info: 'Cleap.Bridge.M53Tests.late_real' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms late_real
/--
info: 'Cleap.Bridge.M53Tests.loose_stops' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms loose_stops

end Cleap.Bridge.M53Tests
