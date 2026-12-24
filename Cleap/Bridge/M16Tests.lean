import Cleap.Bridge.M16Client
import Cleap.Bridge.M16Root

/-!
# Cleap.Bridge.M16Tests: one sum above the bounds reached from zero (step M16)

doc/TASK-LEAN-AFTER-451.md M16. The generated systems are measured outside the library, by `scripts/m16`
(`doc/reports/REPORT-M16.md`); those that the raised bounds decide are repeated here, with their evidence.
-/

open Cleap.Bridge.NegTable
open Cleap.Bridge.LeastPoint
open Cleap.Bridge.M13Sum
open Cleap.Bridge.M16Root
open Cleap.Bridge.M16Client
open Cleap.Bridge.AbsCases (pairProposer fmProposer)

namespace Cleap.Bridge.M16Tests

/-! ## Rounding up

The unknowns are in the order `a`, `u`, `v`, `w`. -/

/-- `1 ≤ 2a`, `u + v + a ≤ w`, `w + a ≤ u + v + r`, with room `r` in the last. -/
def gsR (r : Int) : List Con := [⟨1, [-2, 0, 0, 0], 1⟩, ⟨2, [1, 1, 1, -1], 0⟩, ⟨3, [1, -1, -1, 1], -r⟩]

/-- **The bounds, and a sum above them**: raising makes `a` and `w` at least 1. The last two guards say `2a ≤ 1`. -/
theorem rounded_ok : rootBound 4 (gsR 1) = [1, 0, 0, 1] ∧ rootOk 4 (gsR 1) [0, 1, 1] = true := by decide +kernel

/-- **No sum at zero, whatever the multipliers**: one half for `a` and for `w` satisfies every guard. So this isn't a proposal that was
missed: it is what rounding adds to arithmetic with fractions. -/
theorem rounded_zero (ls : List Int) : sumOk (gsR 1) (zeros 4) ls = false :=
  no_sum_of_fraction (y := [1, 0, 0, 1]) (d := 2) (by decide) (by decide) rfl ls

/-- **The half is below the bound, and every solution in numbers is above it.** -/
theorem rounded_half : ¬ LE ((rootBound 4 (gsR 1)).map (2 * ·)) [1, 0, 0, 1] ∧
    ∀ y : List Nat, y.length = 4 → Sol (gsR 1) y → LE [1, 0, 0, 1] y := by
  refine ⟨fun h => ?_, fun y hl hy => rounded_ok.1 ▸ rootBound_le hy hl⟩
  rw [rounded_ok.1] at h
  cases h with
  | cons h _ => exact absurd h (by decide)

/-- **The same proposers find a sum above the bounds and none at zero**; the search by cases uses up its budget. -/
theorem rounded_found :
    find? pairProposer 4 (gsR 1) .start = none ∧ find? fmProposer 4 (gsR 1) .start = none ∧
    find? pairProposer 4 (gsR 1) .raised = some [0, 1, 1] ∧ find? fmProposer 4 (gsR 1) .raised = some [1, 2, 2] ∧
    searchFrom 4 (gsR 1) = .undecided .spent 101 := by
  decide +kernel

/-- **From the guards to the query**: `rounded` has no result. The certificate is the list of multipliers. -/
theorem rounded_none : Cleap.Bridge.AbsRules.Excl (Inp.env rounded.input) rounded.negQuery.body :=
  rootCheck_excl (ls := [0, 1, 1]) (by decide +kernel)

/-- With the guard on `w` as an equation, `u + v + a = w`, which is two constraints. -/
theorem equation :
    let gs : List Con := [⟨1, [-2, 0, 0, 0], 1⟩, ⟨2, [1, 1, 1, -1], 0⟩, ⟨2, [-1, -1, -1, 1], 0⟩, ⟨3, [1, -1, -1, 1], -1⟩]
    rootOk 4 gs [0, 1, 0, 1] = true ∧ rootOk 4 gs [0, 0, 1, 1] = false ∧ sumOk gs (zeros 4) [0, 1, 0, 1] = false := by
  decide +kernel

/-! ## What must stay possible -/

/-- With room for 2 there is a solution, the bound itself. -/
theorem roomy_sol : Sol (gsR 2) [1, 0, 0, 1] ∧ rootBound 4 (gsR 2) = [1, 0, 0, 1] := by
  refine ⟨?_, by decide +kernel⟩
  unfold Sol; decide

/-- **So no multipliers are accepted.** -/
theorem roomy_kept (ls : List Int) : rootOk 4 (gsR 2) ls = false := rootOk_of_sol roomy_sol.1 rfl ls

/-- **A bound that is too high would exclude it.** At `a = 2` the same sum is a contradiction, although `a = 1` is a solution. No
certificate can ask for that: it is a list of multipliers, and `rootOk` computes the bound from the guards. -/
theorem excessive :
    sumOk (gsR 2) [2, 0, 0, 1] [0, 1, 1] = true ∧ rootOk 4 (gsR 2) [0, 1, 1] = false ∧
    find? pairProposer 4 (gsR 2) .raised = none := by
  decide +kernel

/-- **The bound isn't kept from another system**: without the first guard nothing is raised, zero is a solution, and the certificate of
the full system is refused; so it is with the first guard weakened to `0 ≤ 2a`. -/
theorem recomputed :
    rootBound 4 ((gsR 1).drop 1) = zeros 4 ∧ rootOk 4 ((gsR 1).drop 1) [1, 1] = false ∧
    rootOk 4 ((gsR 1).set 0 ⟨1, [-2, 0, 0, 0], 0⟩) [0, 1, 1] = false := by
  decide +kernel

/-- **What the check refuses**: other multipliers, a short list, a long one, a negative one, another number of unknowns. -/
theorem malformed :
    [[0, 1, 0], [0, 0, 1], [0, 2, 1], [1, 1, 1], [0, 1], [0, 1, 1, 0], [-1, 1, 1], []].all (fun ls => !rootOk 4 (gsR 1) ls) = true ∧
    rootOk 3 (gsR 1) [0, 1, 1] = false ∧ rootOk 5 (gsR 1) [0, 1, 1] = false := by
  decide +kernel

/-! ## Where raising doesn't help

`control` and `halves` of `M13Client`: `1 ≤ a + b` can be repaired by raising either, so nothing is raised, and one half for each
satisfies the guards. They need the split. -/

/-- `1 ≤ a + b`, `a ≤ c`, `a + c ≤ 1`, `b ≤ d`, `b + d ≤ 1`. -/
def gsC : List Con :=
  [⟨1, [-1, -1, 0, 0], 1⟩, ⟨2, [1, 0, -1, 0], 0⟩, ⟨3, [1, 0, 1, 0], -1⟩, ⟨4, [0, 1, 0, -1], 0⟩, ⟨5, [0, 1, 0, 1], -1⟩]

/-- `1 ≤ a + b`, `u + v + a ≤ w`, `w + a ≤ u + v + 1`, and the last two with `b`. -/
def gsH : List Con :=
  [⟨1, [-1, -1, 0, 0, 0], 1⟩, ⟨2, [1, 0, 1, 1, -1], 0⟩, ⟨3, [1, 0, -1, -1, 1], -1⟩, ⟨4, [0, 1, 1, 1, -1], 0⟩,
    ⟨5, [0, 1, -1, -1, 1], -1⟩]

theorem unraised : rootBound 4 gsC = zeros 4 ∧ rootBound 5 gsH = zeros 5 := by decide +kernel

/-- **No multipliers refute either at the root**, raised or not. -/
theorem halves_open (ls : List Int) : rootOk 4 gsC ls = false ∧ rootOk 5 gsH ls = false := by
  unfold rootOk
  rw [unraised.1, unraised.2]
  exact ⟨no_sum_of_fraction (y := [1, 1, 1, 1]) (d := 2) (by decide) (by decide) rfl ls,
    no_sum_of_fraction (y := [1, 1, 0, 0, 1]) (d := 2) (by decide) (by decide) rfl ls⟩

/-! ## The generated systems

Every system of the sets A, B, C and E that stays open at zero, with pairs and with elimination up to 5,000 rows, and that one sum
refutes above the raised bounds. `scripts/m16/witness.py` prints the table. -/

/-- What there is at zero. -/
inductive AtZero where
  /-- Multipliers that refute there too, and that the limited proposers miss. -/
  | missed (multipliers : List Int)
  /-- A solution in fractions, over a common denominator. -/
  | none (numerators : List Nat) (denominator : Nat)

structure Found where
  name : String
  unknowns : Nat
  guards : List Con
  multipliers : List Int
  zero : AtZero

def found : List Found := [
  ⟨"A:5577", 3, [⟨1, [-1, 1, 1], -6⟩, ⟨2, [2, -2, 1], 1⟩, ⟨3, [0, 2, -3], 6⟩],
    [2, 1, 0], .none [0, 9, 14] 4⟩,
  ⟨"E:2752", 5, [⟨1, [2, 2, -1, 2, 1], -3⟩, ⟨2, [1, -1, 2, -1, 1], -2⟩, ⟨3, [0, -2, -2, 0, -2], -3⟩, ⟨4, [1, -2, -1,
    -2, -1], -3⟩, ⟨5, [2, 0, 0, 2, -1], 3⟩, ⟨6, [2, 1, 1, -2, 0], 1⟩, ⟨7, [-1, -1, -1, 1, 1], 0⟩],
    [1, 1, 0, 0, 0, 0, 0], .missed [1, 1, 0, 0, 3, 0, 1]⟩,
  ⟨"E:4048", 5, [⟨1, [-2, 1, 2, -1, 1], -3⟩, ⟨2, [-1, -2, 1, 2, 1], -1⟩, ⟨3, [2, 1, -1, -2, -1], -1⟩, ⟨4, [-1, -1, -1,
    2, 2], -2⟩, ⟨5, [2, -1, 1, 1, -2], -3⟩, ⟨6, [-1, 0, 2, 1, 2], 0⟩, ⟨7, [0, 1, 0, 2, -1], 2⟩],
    [0, 0, 1, 0, 0, 2, 0], .missed [0, 0, 1, 0, 0, 2, 3]⟩,
  ⟨"E:5504", 5, [⟨1, [-2, -1, 2, 1, 1], 2⟩, ⟨2, [2, 2, -1, -1, 0], -3⟩, ⟨3, [0, 0, -1, 1, -2], -2⟩, ⟨4, [-1, 1, -2, 2,
    2], 1⟩, ⟨5, [-2, -1, -1, 1, 1], -3⟩, ⟨6, [-1, 0, 2, 0, 2], 3⟩, ⟨7, [2, -2, 0, 0, 2], 2⟩],
    [1, 1, 0, 0, 0, 0, 0], .missed [0, 4, 0, 14, 0, 16, 11]⟩,
  ⟨"E:7020", 5, [⟨1, [1, -1, 1, -2, 1], 1⟩, ⟨2, [-1, 2, -1, -1, 1], -1⟩, ⟨3, [2, 2, -1, 2, 1], -2⟩, ⟨4, [1, 2, -1, -2,
    1], -1⟩, ⟨5, [2, 0, 0, 2, -1], 1⟩, ⟨6, [-2, -2, -2, 1, -2], 0⟩, ⟨7, [1, 1, 0, -2, -1], 2⟩],
    [1, 0, 1, 0, 0, 0, 0], .missed [2, 0, 0, 1, 3, 0, 0]⟩,
  ⟨"E:8340", 4, [⟨1, [0, 0, 0, -2], 3⟩, ⟨2, [2, -2, 0, -2], 0⟩, ⟨3, [2, -1, 0, 2], -1⟩, ⟨4, [-2, 0, 0, 2], -1⟩, ⟨5,
    [2, -1, -2, 0], 1⟩, ⟨6, [1, 2, 1, -2], 1⟩, ⟨7, [1, 1, -2, 1], -2⟩],
    [0, 0, 1, 0, 0, 1, 0], .missed [7, 0, 4, 5, 0, 2, 0]⟩,
  ⟨"E:8532", 5, [⟨1, [-1, 2, 1, -2, -1], -3⟩, ⟨2, [-2, 2, -1, 2, -2], -3⟩, ⟨3, [-1, 0, 0, -1, 0], 2⟩, ⟨4, [1, 0, -2,
    0, 1], 3⟩, ⟨5, [2, -1, 2, -1, 1], 0⟩, ⟨6, [-1, -2, 2, 0, 0], -3⟩],
    [0, 1, 0, 0, 2, 0], .missed [0, 16, 14, 17, 18, 7]⟩,
  ⟨"E:9616", 3, [⟨1, [-2, 1, 0], 1⟩, ⟨2, [1, 1, -2], -1⟩, ⟨3, [1, -1, -2], 0⟩, ⟨4, [-1, 2, -1], -1⟩, ⟨5, [2, -2, 2],
    -1⟩],
    [0, 0, 0, 2, 1], .none [4, 2, 1] 6⟩,
  ⟨"E:4521", 5, [⟨1, [-1, 2, 0, 2, 1], 2⟩, ⟨2, [-1, -1, 2, 2, -2], -3⟩, ⟨3, [0, -1, -1, 1, 0], 1⟩, ⟨4, [2, 0, -1, 2,
    2], 1⟩, ⟨5, [-1, -1, -1, -1, 0], -2⟩, ⟨6, [1, 2, 1, -1, -1], -2⟩],
    [1, 0, 0, 0, 0, 1], .missed [1, 1, 1, 1, 0, 0]⟩,
  ⟨"E:5405", 5, [⟨1, [-2, -1, -2, 0, 0], -3⟩, ⟨2, [1, -1, 2, -2, -1], 0⟩, ⟨3, [1, 1, -1, 2, 2], -3⟩, ⟨4, [-2, 1, -2,
    1, 0], 1⟩, ⟨5, [-2, 2, -2, 1, 0], -1⟩, ⟨6, [2, -1, -2, 0, -2], 1⟩, ⟨7, [1, 2, 2, 2, -2], 3⟩],
    [0, 1, 1, 0, 0, 0, 0], .missed [0, 0, 2, 1, 0, 0, 2]⟩,
  ⟨"E:690", 5, [⟨1, [-2, 1, 2, 1, -1], 0⟩, ⟨2, [2, 0, 0, 2, -2], 1⟩, ⟨3, [2, 1, 1, -2, 1], -2⟩, ⟨4, [2, 2, -1, 2, -1],
    -1⟩, ⟨5, [1, 1, -1, -1, 2], -3⟩, ⟨6, [-1, -1, 2, 1, 0], 3⟩, ⟨7, [2, -2, 0, 0, -2], 3⟩],
    [0, 0, 0, 0, 1, 1, 0], .missed [0, 1, 0, 0, 1, 1, 0]⟩,
  ⟨"E:822", 5, [⟨1, [-1, 0, 0, 0, -2], 1⟩, ⟨2, [2, -2, -1, 2, 0], 2⟩, ⟨3, [2, 0, 1, -2, 1], 1⟩, ⟨4, [-1, 1, 1, 2, 0],
    -2⟩, ⟨5, [-2, -1, 1, -1, 1], 3⟩, ⟨6, [2, -2, -1, -2, 1], 0⟩, ⟨7, [-1, 2, -1, 2, 2], -1⟩],
    [0, 1, 0, 2, 0, 0, 0], .missed [91, 29, 58, 0, 24, 6, 47]⟩,
  ⟨"E:1834", 5, [⟨1, [1, -2, -2, 2, 2], 3⟩, ⟨2, [-1, -2, 0, -2, 2], 1⟩, ⟨3, [1, -2, 1, 1, 0], 3⟩, ⟨4, [0, 2, 1, -2,
    0], -2⟩, ⟨5, [1, 1, 2, 2, -2], -1⟩, ⟨6, [1, -1, -1, 2, 1], 2⟩, ⟨7, [-2, 1, 2, -1, -2], -1⟩],
    [0, 0, 0, 1, 0, 1, 0], .missed [0, 0, 0, 1, 0, 3, 1]⟩,
  ⟨"E:3230", 3, [⟨1, [-1, -1, 2], -2⟩, ⟨2, [-2, 2, -2], 1⟩, ⟨3, [1, 2, -2], 1⟩, ⟨4, [1, -2, 0], 2⟩, ⟨5, [-2, -1, -1],
    -2⟩, ⟨6, [-1, -2, -1], 0⟩],
    [4, 0, 3, 1, 0, 0], .none [0, 2, 3] 2⟩,
  ⟨"E:5702", 4, [⟨1, [0, -2, -1, -1], -3⟩, ⟨2, [-2, 0, -1, -2], 1⟩, ⟨3, [-1, 1, 1, -1], 3⟩, ⟨4, [-2, -2, 2, 1], 2⟩,
    ⟨5, [0, 1, 2, -1], -3⟩, ⟨6, [0, 1, -2, 2], 3⟩],
    [0, 0, 0, 0, 1, 1], .none [9, 0, 3, 0] 2⟩,
  ⟨"E:5918", 5, [⟨1, [1, 2, 0, -1, 0], -1⟩, ⟨2, [-1, 2, 1, 0, 0], 2⟩, ⟨3, [1, 2, 2, -2, 1], 0⟩, ⟨4, [2, -1, -2, 2,
    -1], -1⟩, ⟨5, [0, -1, 1, -1, -2], 0⟩, ⟨6, [1, 1, -2, 1, 1], 3⟩],
    [0, 0, 1, 1, 0, 0], .missed [0, 3, 1, 1, 0, 0]⟩,
  ⟨"E:6086", 5, [⟨1, [0, 2, -2, 1, 2], 1⟩, ⟨2, [-2, -2, -1, 2, 0], 1⟩, ⟨3, [2, -2, -2, -2, 1], -1⟩, ⟨4, [0, 0, 1, -1,
    2], 1⟩, ⟨5, [1, 1, -2, -2, 1], -2⟩, ⟨6, [2, -1, 1, 0, 0], -1⟩, ⟨7, [-2, 0, 1, 1, -2], 1⟩],
    [1, 0, 0, 0, 0, 2, 0], .missed [1, 0, 0, 1, 0, 1, 0]⟩,
  ⟨"E:7434", 4, [⟨1, [-1, -2, 2, 0], -1⟩, ⟨2, [0, 1, -2, 0], 1⟩, ⟨3, [1, 2, 1, -1], -1⟩, ⟨4, [-2, 1, 2, 2], 0⟩],
    [0, 0, 2, 1], .none [1, 0, 1, 0] 2⟩,
  ⟨"E:9834", 4, [⟨1, [1, 2, -2, 1], -1⟩, ⟨2, [-1, -1, 1, -1], 3⟩, ⟨3, [2, 2, -1, -1], -2⟩, ⟨4, [1, -2, 2, 1], 0⟩, ⟨5,
    [2, 2, 0, -2], 2⟩, ⟨6, [-2, 1, 1, 0], 0⟩, ⟨7, [-2, -2, 0, -1], 3⟩],
    [1, 0, 0, 1, 0, 0, 0], .missed [0, 0, 0, 2, 1, 2, 0]⟩,
  ⟨"E:459", 4, [⟨1, [-1, 0, -2, 2], -3⟩, ⟨2, [1, 2, 0, 1], -1⟩, ⟨3, [2, -1, -1, -2], 1⟩, ⟨4, [-2, -2, 2, -2], 0⟩, ⟨5,
    [1, -1, -1, -1], 1⟩, ⟨6, [2, 1, -2, 2], 3⟩],
    [0, 2, 0, 1, 0, 0], .missed [0, 1, 0, 2, 0, 2]⟩,
  ⟨"E:4679", 3, [⟨1, [-1, -1, 2], -1⟩, ⟨2, [1, 2, -2], 1⟩, ⟨3, [0, 2, 0], -1⟩, ⟨4, [2, 1, -2], 1⟩, ⟨5, [0, 0, -1],
    -2⟩],
    [4, 0, 1, 2, 0], .none [0, 0, 1] 2⟩]


/-- The evidence for one system: the sum above the bounds, the same sum refused at zero, and what there is at zero. -/
def Found.ok (f : Found) : Bool :=
  rootOk f.unknowns f.guards f.multipliers && !sumOk f.guards (zeros f.unknowns) f.multipliers &&
    match f.zero with
    | .missed ls => sumOk f.guards (zeros f.unknowns) ls
    | .none y d => decide (0 < d) && y.length == f.unknowns && f.guards.all fun c => decide (dot c.cs y + (d : Int) * c.k ≤ 0)

theorem found_ok : found.all Found.ok = true := by decide +kernel

/-- **None of them has a solution.** -/
theorem found_none {f : Found} (hf : f ∈ found) {y : List Nat} (hl : y.length = f.unknowns) : ¬ Sol f.guards y := by
  have h := List.all_eq_true.mp found_ok f hf
  unfold Found.ok at h
  exact rootOk_sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1 hl

/-- **For those with a solution in fractions no multipliers refute at zero.** -/
theorem found_beyond {f : Found} (hf : f ∈ found) {y : List Nat} {d : Nat} (hz : f.zero = .none y d) (ls : List Int) :
    sumOk f.guards (zeros f.unknowns) ls = false := by
  have h := List.all_eq_true.mp found_ok f hf
  unfold Found.ok at h
  rw [hz] at h
  have h := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2
  have h' := Bool.and_eq_true_iff.mp h.1
  exact no_sum_of_fraction (Int.natCast_pos.mpr (of_decide_eq_true h'.1))
    (fun c hc => of_decide_eq_true (List.all_eq_true.mp h.2 c hc)) (eq_of_beq h'.2) ls

/-- **The six that need rounding, among the twenty-one.** For the other fifteen a sum at zero exists and was missed. -/
theorem found_split : found.length = 21 ∧
    (found.filter fun f => f.zero matches .none ..).map (·.name) =
      ["A:5577", "E:9616", "E:3230", "E:5702", "E:7434", "E:4679"] := by
  decide +kernel

/-! ## The reply of the table

As before this step: no rule reads the raised bounds. -/

/--
info: unanswered: no certificate of absence found (the absence search returned nothing; its knowledge of the table is not supplied)
searches of the table not exact at this input: guardsClash, freeN (checker: libXVChecker); not finding a certificate does not mean the input has a result
reason: undecided: the first 100 ways to raise the private unknowns gave no answer (101 cases left open)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show rounded.replyAny (Request.any rounded.input) runR

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M16Root.rootCheck_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms rootCheck_excl
/--
info: 'Cleap.Bridge.M16Root.rootOk_of_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms rootOk_of_zero
/--
info: 'Cleap.Bridge.M16Root.no_sum_above' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms no_sum_above
/--
info: 'Cleap.Bridge.M16Tests.found_none' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms found_none
/--
info: 'Cleap.Bridge.M16Tests.rounded_none' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms rounded_none

end Cleap.Bridge.M16Tests
