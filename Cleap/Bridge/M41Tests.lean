import Cleap.Bridge.M34Tests
import Cleap.Bridge.M41Pair

/-!
# Cleap.Bridge.M41Tests: a finder that also rounds sums of two unknowns (step M41)

doc/TASK-LEAN-AFTER-625.md M41; doc/reports/REPORT-M41.md. The kernel runs the check and the finder here. `scripts/m41` has the larger measurement.
-/

open Cleap.Source (Tm Val Total Derives)
open Cleap.Bridge.AbsRules (Excl)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round (Derivation checkGuards)
open Cleap.Bridge.M30Bound (Reply Work Stop)
open Cleap.Bridge.M30Tests (derivation?)
open Cleap.Bridge.M34Tests (stalled drifting nested scaled last)
open Cleap.Bridge.M41Pair

namespace Cleap.Bridge.M41Tests

/-- What a test reads off a reply: how many lines a derivation has, the point, or the reason of the stop. -/
inductive Shown where
  | excluded (lines : Nat)
  | point (y : List Nat)
  | stopped (why : Stop)
  deriving DecidableEq, Repr

def shown {n : Nat} {gs : List Con} : Reply n gs × Work → Shown
  | (.excluded D _, _) => .excluded D.lines.length
  | (.point y .., _) => .point y
  | (.stopped w, _) => .stopped w

/-- With step M34's limit on the simplex steps, step M30's finder alone. -/
def before (n : Nat) (s : Guards) : Shown := shown (M30Bound.seek { pivots := 2000 } .nil (query n s))
def after (lim : Limits) (n : Nat) (s : Guards) : Shown := shown (seek lim .nil (query n s))

/-! ## The examples of step M34 -/

/-- `3a + 4b ≥ 8`, `3a + 2b ≤ 7` and `3b + 2 ≤ 5a`. **The sum that was missing**: the last two guards say `19a + 19b ≤ 54`, so `a + b ≤ 2`. With that the
first and the last can't both hold. By hand it took five lines. -/
def rounded : Derivation :=
  ⟨[⟨.sum [(1, .row 2), (8, .row 1)], ([19, 19], -54)⟩, ⟨.div 19 (.line 0), ([1, 1], -2)⟩,
    ⟨.sum [(1, .row 2), (8, .row 0), (29, .line 1)], ([0, 0], 8)⟩], .line 2⟩

/-- **The finder has it, if it bounds sums only.** With the lower bounds as well it takes `a ≥ 2` and `b ≥ 1`, which are enough too. -/
theorem stalled_found :
    before 2 stalled = .stopped .closed ∧ derivation? (seek { lower := false } .nil (query 2 stalled)).1 = some rounded ∧
    after {} 2 stalled = .excluded 5 ∧ after { pairs := false } 2 stalled = .excluded 5 ∧
    after { pairs := false, lower := false } 2 stalled = .stopped .closed := by decide +kernel

theorem stalled_excl : Excl .nil (query 2 stalled) := seek_excl (lim := {}) (by decide +kernel)

/-- **An unknown without an upper bound**, where step M34's finder splits for ever: 5 lines, and no split. -/
theorem drifting_found : before 3 drifting = .stopped .closed ∧ after {} 3 drifting = .excluded 5 := by decide +kernel

/-- `I:8375`, which took two splits. -/
theorem nested_found : before 2 nested = .stopped .closed ∧ after {} 2 nested = .excluded 5 := by decide +kernel

/-- **The request that step M34 left open without a solution**, `E:8912` with its last guard one looser. Four rows say `4a - 4b + 1 ≤ 0`, so `a < b`. By hand
it took nine lines. The finder has this derivation (`scripts/m41`), and here only the check runs. -/
theorem last_excl : Excl .nil (query 5 last) :=
  M23Round.guards_excl (D := ⟨[
    ⟨.sum [(2, .row 2), (1, .unknown 4), (4, .unknown 3), (1, .row 0)], ([4, -4, 0, 0, 0], 1)⟩,
    ⟨.div 4 (.line 0), ([1, -1, 0, 0, 0], 1)⟩,
    ⟨.sum [(1, .row 5), (1, .row 0), (2, .line 1)], ([0, 0, 0, 0, 0], 1)⟩], .line 2⟩) (by decide +kernel)

/-! ## Neighbours with a solution -/

/-- `stalled` with the guard `i` one looser. -/
def loosened (i : Nat) : Guards := stalled.modify i fun (cs, k) => (cs, k - 1)

/-- **Two of the three have a solution, and the finder gives it.** The third has none, and step M30 stops there as well. -/
theorem neighbours :
    after {} 2 (loosened 0) = .point [1, 1] ∧ after {} 2 (loosened 1) = .point [2, 1] ∧
    before 2 (loosened 2) = .stopped .closed ∧ after {} 2 (loosened 2) = .excluded 3 := by decide +kernel

/-- `A:4745`, where step M30 stops although there is a result: **the bounds lead to a point on the way**. -/
theorem solvable_found :
    before 3 M30Tests.solvable = .stopped .closed ∧ after {} 3 M30Tests.solvable = .point [6, 3, 0] ∧
    ∃ v, Total v ∧ Derives .nil (query 3 M30Tests.solvable) v :=
  ⟨by decide +kernel, by decide +kernel, seek_result (lim := {}) (by decide +kernel) (by decide +kernel)⟩

/-- `3a + 4b ≥ 8v`, `3a + 2b ≤ 7v` and `3b + 2v ≤ 5a`, with the result `v`: **1 is excluded and 2 isn't**. Step M30 leaves 1 open. -/
theorem scaled_values :
    ¬ Derives .nil (query 3 scaled) (.ofNat 1) ∧ shown (M30Bound.seekValue {} .nil (query 3 scaled) (.ofNat 1)) = .stopped .closed ∧
    shown (seekValue {} .nil (query 3 scaled) (.ofNat 2)) = .point [2, 4, 1] :=
  ⟨seekValue_excl (lim := {}) (by decide +kernel) (Total.ofNat 1), by decide +kernel, by decide +kernel⟩

/-! ## Rounding -/

/-- **Constants are rounded up, negative ones too**: `19t ≤ 54` gives `t ≤ 2`, `19t ≤ 57` gives `t ≤ 3`, and `19t ≥ 20` gives `t ≥ 2`. -/
theorem ceilings :
    M23Round.divide 19 ([19, 19], -54) = ([1, 1], -2) ∧ M23Round.divide 19 ([19, 19], -57) = ([1, 1], -3) ∧
    M23Round.divide 19 ([-19, -19], 20) = ([-1, -1], 2) := by decide +kernel

/-- `stalled` with `3a + 2b ≤ 8`, where 2 and 1 is a solution. Now `19a + 19b ≤ 62`, so `a + b ≤ 3`. **Each of these lines is right but one**: it claims
`a + b ≤ 2`, one less than the rounding gives. -/
def overRounded : Derivation :=
  ⟨[⟨.sum [(1, .row 2), (8, .row 1)], ([19, 19], -62)⟩, ⟨.div 19 (.line 0), ([1, 1], -2)⟩,
    ⟨.sum [(1, .row 2), (8, .row 0), (29, .line 1)], ([0, 0], 8)⟩], .line 2⟩

/-- **An over-rounded bound is refused**, with the row that does follow. If it were accepted, it would exclude a request that has a result. With the right
row the last line no longer follows. -/
theorem over_rounded :
    checkGuards .nil (query 2 (loosened 1)) overRounded = some (.line 1 (.differs ([1, 1], -3))) ∧
    checkGuards .nil (query 2 (loosened 1)) { overRounded with lines := overRounded.lines.set 1 ⟨.div 19 (.line 0), ([1, 1], -3)⟩ } =
      some (.line 2 (.differs ([0, 0], -21))) ∧
    (seek {} .nil (query 2 (loosened 1))).1.solves = true := by decide +kernel

/-- **A divisor must divide both coefficients** of the sum, and the derivation of one request isn't one of another. -/
theorem wrong_lines :
    checkGuards .nil (query 2 stalled) { rounded with lines := rounded.lines.set 1 ⟨.div 2 (.line 0), ([9, 9], -27)⟩ } =
      some (.line 1 (.remainder 0 19)) ∧
    checkGuards .nil (query 2 (loosened 1)) rounded = some (.line 0 (.differs ([19, 19], -62))) := by decide +kernel

/-! ## Limits -/

/-- **A limit gives its name as the reason, and no answer.** `nested` needs 25 simplex steps, two rounds and more than 6 facts. -/
theorem limits :
    after { pivots := 25 } 2 nested = .excluded 5 ∧ after { pivots := 24 } 2 nested = .stopped .pivots ∧
    after { rounds := 1 } 2 nested = .stopped .rounds ∧ after { facts := 6 } 2 nested = .stopped .facts := by decide +kernel

/-- For `n` unknowns, `n` lower bounds and `2 * n * (n - 1)` sums in each round. -/
theorem directions_length : (List.range 9).map (fun n => (directions {} n).length) = (List.range 9).map fun n => n + 2 * n * (n - 1) := by decide +kernel

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M41Pair.find_keeps' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M41Pair.find_keeps
/--
info: 'Cleap.Bridge.M41Pair.seek_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M41Pair.seek_excl
/--
info: 'Cleap.Bridge.M41Pair.seekValue_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M41Pair.seekValue_excl
/--
info: 'Cleap.Bridge.M41Pair.seek_of_derives' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M41Pair.seek_of_derives
/--
info: 'Cleap.Bridge.M41Pair.seek_result' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M41Pair.seek_result
/--
info: 'Cleap.Bridge.M41Tests.stalled_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms stalled_excl
/--
info: 'Cleap.Bridge.M41Tests.last_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms last_excl
/--
info: 'Cleap.Bridge.M41Tests.neighbours' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms neighbours
/--
info: 'Cleap.Bridge.M41Tests.scaled_values' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms scaled_values
/--
info: 'Cleap.Bridge.M41Tests.over_rounded' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms over_rounded

end Cleap.Bridge.M41Tests
