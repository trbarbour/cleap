import Cleap.Bridge.M23Client
import Cleap.Bridge.M26Boxes
import Cleap.Bridge.M30Bound

/-!
# Cleap.Bridge.M30Tests: derivations found by program (step M30)

doc/TASK-LEAN-AFTER-562.md M30; doc/reports/REPORT-M30.md. The kernel runs the finder itself here. `scripts/m30` has the larger measurement.
-/

open Cleap.Source (Tm Val Total Derives)
open Cleap.Bridge.AbsRules (Excl)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round (Derivation check)
open Cleap.Bridge.M30Bound

namespace Cleap.Bridge.M30Tests

/-! ## The requests that step M26 left to a box or to a derivation by hand -/

/-- **The last four requests of set E**, for which step M26 has derivations by hand. The table has them for other reasons; the finder gets the
term alone. -/
theorem last_four : ∀ u ∈ M26Boxes.unbounded, Excl .nil u.term := fun u hu =>
  seek_excl (lim := {}) (List.all_eq_true.mp
    (show (M26Boxes.unbounded.all fun u => (seek {} .nil u.term).1.excludes) = true by decide +kernel) u hu)

/-- **The other 22 as well**, which step M26 excludes by searching a finite box. Nothing is searched here. -/
theorem boxes_too : ∀ b ∈ M26Boxes.boxes, Excl .nil b.term := fun b hb =>
  seek_excl (lim := {}) (List.all_eq_true.mp
    (show (M26Boxes.boxes.all fun b => (seek {} .nil b.term).1.excludes) = true by decide +kernel) b hb)

/-- The guards in another order, or the unknowns, are no obstacle. -/
theorem permuted : (M26Boxes.unbounded.all fun u =>
    (seek {} .nil (query u.unknowns u.guards.reverse)).1.excludes &&
    (seek {} .nil (query u.unknowns (u.guards.drop 1 ++ u.guards.take 1))).1.excludes &&
    (seek {} .nil (query u.unknowns (u.guards.map fun (cs, k) => (cs.reverse, k)))).1.excludes) = true := by decide +kernel

/-! ## Read in full -/

def e669 : Guards := [([0, 0, -1], 2), ([2, -1, 0], -3), ([1, -2, 2], -3), ([1, 2, -2], 3), ([-2, -2, 1], 0)]

def derivation? {n : Nat} {gs : List Con} : Reply n gs → Option Derivation
  | .excluded D _ => some D
  | _ => none

def point? {n : Nat} {gs : List Con} : Reply n gs → Option (List Nat)
  | .point y .. => some y
  | _ => none

def stop? {n : Nat} {gs : List Con} : Reply n gs → Option Stop
  | .stopped w => some w
  | _ => none

/-- **`E:669`.** The third guard says `a + 2(c - b) ≤ 3`, so `c - b` is at most 1. The fourth says `a + 3 ≤ 2(c - b)`, so it is at least 2. The rows
are named by their places among the guards. One bound on one unknown isn't enough: this needs a fact about two. -/
theorem e669_found : derivation? (seek {} .nil (query 3 e669)).1 =
    some ⟨[⟨.sum [(1, .row 2), (1, .unknown 0)], ([0, -2, 2], -3)⟩, ⟨.div 2 (.line 0), ([0, -1, 1], -1)⟩,
      ⟨.sum [(1, .unknown 0), (2, .line 1), (1, .row 3)], ([0, 0, 0], 1)⟩], .line 2⟩ := by decide +kernel

/-- **A neighbour with solutions**: with the third guard one weaker there is a point, and so a result. -/
theorem e669_neighbour :
    point? (seek {} .nil (query 3 (e669.set 2 ([1, -2, 2], -4)))).1 = some [0, 2, 4] ∧
    ∃ v, Total v ∧ Derives .nil (query 3 (e669.set 2 ([1, -2, 2], -4))) v :=
  ⟨by decide +kernel, seek_result (lim := {}) (by decide +kernel) (by decide +kernel)⟩

/-- **An unknown without an upper bound** is no obstacle, in either direction: `b` is at least `a`, and nothing else bounds it. With `2a = 3` there
is no result, and with `2a = 4` there is one. -/
theorem no_upper :
    (seek {} .nil (query 2 [([1, -1], 0), ([2, 0], -3), ([-2, 0], 3)])).1.excludes = true ∧
    point? (seek {} .nil (query 2 [([1, -1], 0), ([2, 0], -4), ([-2, 0], 4)])).1 = some [2, 2] := by decide +kernel

/-! ## A stop says nothing -/

/-- `-2a + b + 2c + 8 ≤ 0`, `a - 2b - c ≤ 0` and `-3a - b + c - 4 ≤ 0`: the generated system `A:4745`. -/
def solvable : Guards := [([-2, 1, 2], 8), ([1, -2, -1], 0), ([-3, -1, 1], -4)]

/-- `3a + 4b ≥ 8`, `3a + 2b ≤ 7` and `3b + 2 ≤ 5a`. -/
def unsolvable : Guards := [([-3, -4], 8), ([3, 2], -7), ([-5, 3], 2)]

/-- **The same stop, once with a solution and once without.** So a stop can't be read as either answer. -/
theorem stops :
    stop? (seek {} .nil (query 3 solvable)).1 = some .closed ∧ stop? (seek {} .nil (query 2 unsolvable)).1 = some .closed ∧
    (∃ v, Total v ∧ Derives .nil (query 3 solvable) v) ∧ Excl .nil (query 2 unsolvable) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · exact (M26Answer.result_iff_rows (by decide +kernel)).mpr ⟨[6, 4, 0], by decide +kernel, List.all_eq_true.mp (by decide +kernel)⟩
  · intro v hv hd
    obtain ⟨y, hl, hy⟩ := system_sol (Under.zero _) hv hd
    have hs : system (SumFibre.numIx .nil) 0 (query 2 unsolvable) = (2, [⟨1, [-3, -4], 8⟩, ⟨2, [3, 2], -7⟩, ⟨3, [-5, 3], 2⟩]) := by decide +kernel
    rw [hs] at hl hy
    match y, hl with
    | [a, b], _ =>
      simp only [Sol, List.forall_mem_cons, Con.holds, dot, decide_eq_true_eq] at hy
      have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      rcases this with rfl | rfl | rfl <;> omega

/-- **Each limit has its own reply**, and with a little more the derivation is there. -/
theorem limits :
    stop? (seek { rounds := 1 } .nil (query 3 e669)).1 = some .rounds ∧ (seek { rounds := 2 } .nil (query 3 e669)).1.excludes = true ∧
    stop? (seek { pivots := 5 } .nil (query 3 e669)).1 = some .pivots ∧
    stop? (seek { facts := 5 } .nil (query 3 e669)).1 = some .facts ∧ (seek { facts := 8 } .nil (query 3 e669)).1.excludes = true := by
  decide +kernel

/-- **The finder isn't trusted.** A wrong derivation, here with the constant of its second line one higher, becomes no exclusion, and a wrong
point no point. -/
theorem not_trusted :
    stop? (accept 3 (system (SumFibre.numIx .nil) 0 (query 3 e669)).2
      ⟨[⟨.sum [(1, .row 2), (1, .unknown 0)], ([0, -2, 2], -3)⟩, ⟨.div 2 (.line 0), ([0, -1, 1], 0)⟩,
        ⟨.sum [(1, .unknown 0), (2, .line 1), (1, .row 3)], ([0, 0, 0], 3)⟩], .line 2⟩) =
      some (.refused (some (.line 1 (.differs ([0, -1, 1], -1))))) ∧
    (tryPoint 3 (system (SumFibre.numIx .nil) 0 (query 3 e669)).2 [0, 1, 2]).isNone = true := by decide +kernel

/-! ## A requested value, on a query from the public commands -/

/-- **`oddRest` gives no even value**: the rows of the request for 0 have a derivation. For 1 there are numbers. -/
theorem odd_zero : ¬ Derives .nil M23Client.oddRest.body (.ofNat 0) ∧
    (seekValue {} .nil M23Client.oddRest.body (.ofNat 1)).1.solves = true :=
  ⟨seekValue_excl (lim := {}) (by decide +kernel) (Total.ofNat 0), by decide +kernel⟩

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M30Bound.seek_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M30Bound.seek_excl
/--
info: 'Cleap.Bridge.M30Bound.seekValue_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M30Bound.seekValue_excl
/--
info: 'Cleap.Bridge.M30Bound.seek_result' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M30Bound.seek_result
/--
info: 'Cleap.Bridge.M30Tests.last_four' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms last_four
/--
info: 'Cleap.Bridge.M30Tests.boxes_too' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms boxes_too
/--
info: 'Cleap.Bridge.M30Tests.stops' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms stops

end Cleap.Bridge.M30Tests
