import Cleap.Bridge.M51Tests
import Cleap.Bridge.M58Triple

/-!
# Cleap.Bridge.M58Tests: sums of three unknowns in the finder (step M58)

doc/TASK-LEAN-AFTER-692.md M58; doc/reports/REPORT-M58.md. The kernel runs the check and the finder here. `scripts/m58` has the larger measurement.
-/

open Cleap.Source (Tm Val Total Derives)
open Cleap.Bridge.AbsRules (Excl)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round (Derivation check checkGuards)
open Cleap.Bridge.M34Tests (rowsOf stalled drifting nested)
open Cleap.Bridge.M41Pair (directions)
open Cleap.Bridge.M51Tests (Shown)
open Cleap.Bridge.M58Triple

namespace Cleap.Bridge.M58Tests

/-- What a test reads off a reply. `none` is the stop for want of sums. -/
def shown {n : Nat} {gs : List Con} : Found n gs → Option Shown
  | .old f => some (M51Tests.shown f)
  | .objectives => none

def after (lim : Limits) (n : Nat) (s : Guards) : Option Shown := shown (seek lim .nil (query n s)).1

/-! ## What is asked -/

/-- **All triples cost far more than pairs** as the unknowns grow: 8 against 15 for three unknowns, and 280 against 91 for seven. -/
theorem counts :
    [3, 4, 5, 7].map (fun n => ((directions {} n).length, ((Choice.all 9).triples n [] []).length)) = [(15, 8), (28, 32), (45, 80), (91, 280)] ∧
    ((Choice.all 4).triples 5 [] []).length = 0 ∧ (signed [0, 1, 2]).length = 8 := by decide +kernel

/-- What a row suggests: nothing with two unknowns, one sum with three, four with four, and nothing with five. -/
theorem suggestions :
    suggested ([2, 0, -3], 1) = [] ∧ suggested ([2, 5, -3], 1) = [[(1, 0), (1, 1), (-1, 2)]] ∧ (suggested ([1, 1, 1, 1], 0)).length = 4 ∧
    suggested ([1, 1, 1, 1, 1], 0) = [] := by decide +kernel

/-! ## A bound on three unknowns -/

/-- `uD:940` of the requests of `scripts/m58`. The first and the last guard together say that `b - a - d` is at most 9 and a half, and the other two that it is at least
that. No guard says so by itself. -/
def hidden : Guards := [([-1, 2, -1, 2], -9), ([0, -3, 0, 4], 13), ([2, 1, 0, -2], 6), ([-1, 0, 1, -4], -10)]

/-- `2(b - a - d) ≤ 19`, so `b - a - d ≤ 9`, and with the other two guards `1 ≤ 0`. -/
def bounded : Derivation :=
  ⟨[⟨.sum [(1, .row 3), (1, .row 0)], ([-2, 2, 0, -2], -19)⟩, ⟨.div 2 (.line 0), ([-1, 1, 0, -1], -9)⟩,
    ⟨.sum [(2, .line 1), (1, .row 1), (1, .row 2)], ([0, 0, 0, 0], 1)⟩], .line 2⟩

/-- **With triples three lines are enough, and with pairs alone the rounds are used up.** The kernel goes through three of them here. The compiled finder has no answer
after eight. -/
theorem three_way :
    after {} 4 hidden = some (.excluded 3) ∧ after { choice := .pairs, rounds := 3 } 4 hidden = some (.stopped .rounds) ∧
    checkGuards .nil (query 4 hidden) bounded = none := by decide +kernel

theorem hidden_excl : Excl .nil (query 4 hidden) := seek_excl (lim := {}) (by decide +kernel)

/-- The suggestion comes from the sum of the first and the last guard. **The guards alone don't suggest it**, neither this sum nor its opposite. -/
theorem from_two :
    [(-1, 0), (1, 1), (-1, 3)] ∈ (joined (rowsOf 4 hidden)).flatMap suggested ∧
    ∀ d ∈ [[(-1, 0), (1, 1), (-1, 3)], [(1, 0), (-1, 1), (1, 3)]], d ∉ (hidden.flatMap suggested : List M41Pair.Direction) := by decide +kernel

/-- **The neighbour has a solution, and gets it**: the first guard is looser by 1. The derivation from before is refused there. -/
def loosened : Guards := hidden.set 0 ([-1, 2, -1, 2], -10)

theorem neighbour :
    after {} 4 loosened = some (.point [0, 26, 74, 16]) ∧ (checkGuards .nil (query 4 loosened) bounded).isSome = true := by decide +kernel

theorem neighbour_result : ∃ v, Total v ∧ Derives .nil (query 4 loosened) v := seek_result (lim := {}) (by decide +kernel) (by decide +kernel)

/-- **A bound rounded once too often is refused**: 8 instead of 9. -/
theorem over_rounded :
    (checkGuards .nil (query 4 hidden) { bounded with lines := bounded.lines.set 1 ⟨.div 2 (.line 0), ([-1, 1, 0, -1], -10)⟩ }).isSome = true := by decide +kernel

/-! ## A pair that has no room -/

/-- `uN:3970` of the same requests. -/
def crowdedOut : Guards :=
  [([-3, 3, 3, 1], -11), ([-4, -4, -4, -5], -18), ([-2, 2, -5, 4], -5), ([-4, 0, -4, -1], -8), ([0, 0, -3, 1], 7), ([-2, -4, -5, -2], 20), ([2, 4, 5, 2], -20)]

/-- **With 45 sums the pairs find an exclusion that the triples push out.** They take the room that pairs need in the next round. With 60 there is room for both. -/
theorem displaced :
    (after { choice := .pairs, objectives := 45 } 4 crowdedOut).any (fun | .excluded _ => true | _ => false) = true ∧
    after { choice := .all 9, objectives := 45 } 4 crowdedOut = none ∧ after { objectives := 45 } 4 crowdedOut = none ∧
    (after { objectives := 60 } 4 crowdedOut).any (fun | .excluded _ => true | _ => false) = true := by decide +kernel

/-! ## The answers of before -/

/-- Step M51's examples, with triples. For two unknowns there are none. -/
theorem kept :
    after {} 2 stalled = some (.excluded 5) ∧ after {} 2 nested = some (.excluded 5) ∧ after {} 3 drifting = some (.excluded 5) ∧
    after {} 3 M30Tests.solvable = some (.point [6, 3, 0]) := by decide +kernel

/-- **With pairs alone and room for them this is step M51's finder**, for up to four unknowns with 300 sums. `find_pairs` has the general statement. -/
theorem same (n : Nat) (h : n ≤ 4) (gs : List Con) :
    (find { choice := .pairs } n gs).1 = .old (M51Retire.find { evict := false } n gs).1 :=
  (find_pairs (lim := { choice := .pairs }) rfl (by
    match n, h with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide +kernel)).1

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M58Triple.rounds_good' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M58Triple.rounds_good
/--
info: 'Cleap.Bridge.M58Triple.rounds_sums' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M58Triple.rounds_sums
/--
info: 'Cleap.Bridge.M58Triple.find_pairs' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M58Triple.find_pairs
/--
info: 'Cleap.Bridge.M58Triple.find_keeps' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M58Triple.find_keeps
/--
info: 'Cleap.Bridge.M58Triple.seek_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M58Triple.seek_excl
/--
info: 'Cleap.Bridge.M58Triple.seekValue_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M58Triple.seekValue_excl
/--
info: 'Cleap.Bridge.M58Triple.seek_result' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M58Triple.seek_result

end Cleap.Bridge.M58Tests
