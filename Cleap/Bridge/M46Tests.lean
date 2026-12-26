import Cleap.Bridge.M30Tests
import Cleap.Bridge.M46Allow

/-!
# Cleap.Bridge.M46Tests: step M30's finder with an allowance for divisors (step M46)

doc/TASK-LEAN-AFTER-654.md M46; doc/reports/REPORT-M46.md. The kernel runs the finder here. `scripts/m46` has the larger measurement.
-/

open Cleap.Source (Tm Val Total Derives)
open Cleap.Bridge.AbsRules (Excl)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round (Src Row Derivation)
open Cleap.Bridge.M30Bound (Stop Reply)
open Cleap.Bridge.M30Tests (e669 solvable unsolvable)
open Cleap.Bridge.M46Allow

namespace Cleap.Bridge.M46Tests

/-- What a test reads off a reply. -/
inductive Shown where
  | excluded (D : Derivation)
  | point (y : List Nat)
  | stopped (why : Stop)
  /-- A stop after this divisor of this fact was missed. -/
  | short (fact : Src) (divisor : Nat) (why : Stop)
  deriving DecidableEq

def shown {n : Nat} {gs : List Con} : Found n gs → Shown
  | .replied (.excluded D _) => .excluded D
  | .replied (.point y ..) => .point y
  | .replied (.stopped w) => .stopped w
  | .short m w => .short m.fact m.divisor w

def ask (allowance n : Nat) (s : Guards) : Shown := shown (seek { divisors := allowance } .nil (query n s)).1
def tried (allowance n : Nat) (s : Guards) : Nat := (seek { divisors := allowance } .nil (query n s)).2.divisors

/-! ## The cuts themselves -/

/-- The divisors of a walk, and what it missed. -/
def walked (rs : List Row) (allowance : Nat) : List Nat × Option Missed :=
  let facts := rs.zipIdx.map fun (r, i) => (Src.row i, r)
  ((made facts allowance).map (·.2), (walk (fun cs c => cs ++ [c]) facts allowance []).2.2)

/-- **No row, and rows whose largest coefficient is 0 or 1, have no cut**, so nothing is missed even without an allowance. With 2 there is one. -/
theorem small_rows :
    walked [] 0 = ([], none) ∧ walked [([0, 0], 5)] 0 = ([], none) ∧ walked [([1, -1], 5)] 0 = ([], none) ∧ walked [([], 5)] 0 = ([], none) ∧
    walked [([-2, 1], 5)] 1 = ([2], none) ∧ walked [([-2, 1], 5)] 0 = ([], some ⟨.row 0, 2⟩) := by decide +kernel

/-- **An allowance that is just enough misses nothing.** Here five cuts are due, and with four the last divisor of the last row is missed. -/
theorem exact_cutoff :
    walked [([4, 0], 1), ([1, 1], 2), ([0, -3], 0)] 5 = ([2, 3, 4, 2, 3], none) ∧
    walked [([4, 0], 1), ([1, 1], 2), ([0, -3], 0)] 4 = ([2, 3, 4, 2], some ⟨.row 2, 3⟩) := by decide +kernel

/-- **A large coefficient in a sum of small rows**: `100a ≤ b` and `100b ≤ c` give `10000a ≤ c`. Among the facts it would have 9,999 cuts, and only those that were
paid for are made. -/
theorem large_sum :
    (M23Round.derive 3 (M23Round.find 3 [⟨1, [100, -1, 0], 0⟩, ⟨2, [0, 100, -1], 0⟩] [] 0) (.sum [(100, .row 0), (1, .row 1)]) |>.toOption) = some ([10000, 0, -1], 0) ∧
    walked [([10000, 0, -1], 0)] 7 = ([2, 3, 4, 5, 6, 7, 8], some ⟨.row 0, 9⟩) ∧ (M30Bound.cuts [(.row 0, ([10000, 0, -1], 0))]).length = 9999 :=
  ⟨by decide +kernel, by decide +kernel, by rw [cuts_cons, List.length_append, cutsFrom_length]; decide +kernel⟩

/-- **A coefficient of 10⁹ costs no more than the allowance**, here three cuts. -/
theorem giant_row : walked [([10 ^ 9, 1 - 10 ^ 9], 1)] 3 = ([2, 3, 4], some ⟨.row 0, 5⟩) := by decide +kernel

/-! ## The finder -/

/-- **The four guards of `E:669` need four divisors** until the derivation is there. With two it is found as well, and it is the same one. With one the reply says
what was missed. -/
theorem e669_found :
    need {} 3 (system (SumFibre.numIx .nil) 0 (query 3 e669)).2 = 4 ∧ tried 1000 3 e669 = 4 ∧
    ask 4 3 e669 = ask 1000 3 e669 ∧ ask 2 3 e669 = ask 1000 3 e669 ∧ ask 1 3 e669 = .short (.row 2) 2 .closed := by decide +kernel

/-- As an instance of `find_enough`: the reply is step M30's own, with its evidence. -/
theorem e669_same : (seek {} .nil (query 3 e669)).1 = .replied (M30Bound.seek {} .nil (query 3 e669)).1 :=
  congrArg Prod.fst (find_enough (lim := {}) (gs := (system (SumFibre.numIx .nil) 0 (query 3 e669)).2) (by decide +kernel))

/-- **The two stops are kept apart, at the exact number.** `solvable` has eight divisors. With all of them step M30's finder stops because there is no new fact. With
seven it stops for the same outer reason, and the reply names the divisor that is missing. The system has a solution, so neither says anything about it. -/
theorem reasons :
    ask 8 3 solvable = .stopped .closed ∧ tried 8 3 solvable = 8 ∧ ask 7 3 solvable = .short (.row 2) 3 .closed ∧
    (∃ v, Total v ∧ Derives .nil (query 3 solvable) v) := ⟨by decide +kernel, by decide +kernel, by decide +kernel, M30Tests.stops.2.2.1⟩

/-- **The allowance is for all rounds together.** `unsolvable` has ten divisors in its first round and thirteen in the second, where also the lines so far are divided. -/
theorem across_rounds :
    ask 23 2 unsolvable = .stopped .closed ∧ tried 1000 2 unsolvable = 23 ∧ ask 22 2 unsolvable ≠ .stopped .closed ∧
    ask 10 2 unsolvable = .short (.row 0) 3 .closed := by decide +kernel

/-! ## `2c · a = 2c · b + c` -/

/-- It has no solution, since the left side minus `2c · b` is a multiple of `2c`. -/
def family (c : Int) : Guards := [([2 * c, -2 * c], -c), ([-2 * c, 2 * c], c)]

/-- `a ≤ b` with the constant that step M30 rounds up, after dividing by `d`, and then the sum. -/
def shortProof (d q : Nat) (k m : Int) : Derivation :=
  ⟨[⟨.div d (.row 0), ([q, -q], k)⟩, ⟨.sum [(d, .line 0), (1, .row 1)], ([0, 0], m)⟩], .line 1⟩

/-- **The divisor 2 is enough for an odd `c`, and 4 for `c = 10`.** One fewer than that, and the reply is short. -/
theorem family_found :
    ask 1 2 (family 1) = .excluded (shortProof 2 1 0 1) ∧ ask 0 2 (family 1) = .short (.row 0) 2 .closed ∧
    ask 3 2 (family 10) = .excluded (shortProof 4 5 (-2) 2) ∧ ask 2 2 (family 10) = .short (.row 0) 4 .closed := by decide +kernel

theorem family_excl : Excl .nil (query 2 (family 10)) := seek_excl (lim := { divisors := 3 }) (by decide +kernel)

/-- **For `c = 10⁶` the divisors tried end at the allowance.** The evidence exists, with the divisor `2c` (`family_large`). The finder doesn't get there. -/
theorem family_short : ask 20 2 (family 1000000) = .short (.row 0) 22 .closed ∧ tried 20 2 (family 1000000) = 20 := by decide +kernel

/-- One division by a number that all coefficients share, and it is excluded. -/
theorem family_large : Excl .nil (query 2 (family 1000000)) :=
  M23Round.guards_excl (D := shortProof 2000000 1 0 1000000) (by decide +kernel)

/-- **The neighbour with a solution**, `2c · a = 2c · b + 2c`: found without any divisor. -/
theorem family_neighbour : ask 0 2 [([2000000, -2000000], -2000000), ([-2000000, 2000000], 2000000)] = .point [1, 0] := by decide +kernel

/-! ## Replay -/

/-- **The evidence is checked as before.** The same derivation with its division rounded one too far is refused, and so it is for the neighbour. -/
theorem replayed :
    M23Round.checkGuards .nil (query 2 (family 10)) (shortProof 4 5 (-2) 2) = none ∧
    M23Round.checkGuards .nil (query 2 (family 10)) (shortProof 4 5 (-1) 6) ≠ none ∧
    M23Round.checkGuards .nil (query 2 [([20, -20], -20), ([-20, 20], 20)]) (shortProof 4 5 (-2) 2) ≠ none := by decide +kernel

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M46Allow.walk_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M46Allow.walk_eq
/--
info: 'Cleap.Bridge.M46Allow.walk_missed' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M46Allow.walk_missed
/--
info: 'Cleap.Bridge.M46Allow.made_length' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M46Allow.made_length
/--
info: 'Cleap.Bridge.M46Allow.find_enough' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M46Allow.find_enough
/--
info: 'Cleap.Bridge.M46Allow.find_short' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M46Allow.find_short
/--
info: 'Cleap.Bridge.M46Allow.keep_full_all' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms M46Allow.keep_full_all
/--
info: 'Cleap.Bridge.M46Allow.seek_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M46Allow.seek_excl
/--
info: 'Cleap.Bridge.M46Allow.seekValue_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M46Allow.seekValue_excl
/--
info: 'Cleap.Bridge.M46Allow.seek_result' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M46Allow.seek_result
/--
info: 'Cleap.Bridge.M46Tests.large_sum' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms large_sum
/--
info: 'Cleap.Bridge.M46Tests.e669_same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms e669_same
/--
info: 'Cleap.Bridge.M46Tests.family_large' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms family_large

end Cleap.Bridge.M46Tests
