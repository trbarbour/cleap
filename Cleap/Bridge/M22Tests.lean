import Cleap.Bridge.M14Tests
import Cleap.Bridge.M22Pivot

/-!
# Cleap.Bridge.M22Tests: which unknown an elimination removes first (step M22)

doc/TASK-LEAN-PARALLEL-478.md, M22. The generated systems are measured outside the library, by `scripts/m22` (`doc/reports/REPORT-M22.md`). Those
that show something are here, by their name there.
-/

open Cleap.Source (Total Derives Tm Var Val)
open Cleap.Bridge
open Cleap.Bridge.AbsCases (Row FMRow fmStep natCtx lets pairProposer firstOk checkX)
open Cleap.Bridge.M14Find
open Cleap.Bridge.M22Pivot

namespace Cleap.Bridge.M22Tests

/-- Guards `Σ c · x + k ≤ 0`. -/
def guards (s : List (List Int × Int)) : List Row := s.map fun (cs, k) => ⟨cs, some k, .le⟩

def at500 : Budget := ⟨500, 500, 10 ^ 9⟩
def at501 : Budget := ⟨500, 501, 10 ^ 9⟩

/-- The order that a run took, and the combinations of each step. -/
def taken (p : Pivot) (b : Budget) (n : Nat) (rows : List Row) : List (Nat × Nat) := (marks p b n rows).map fun m => (m.pivot, m.combos)

/-! ## The choice -/

/-- **A tie goes to the first in the old order**: each unknown leaves the same number of rows. -/
theorem tie : let rs := startRows 3 (guards [([1, 1, 1], -5), ([-1, -1, -1], 6)])
    [0, 1, 2].map (nextRows rs) = [4, 4, 4] ∧ fewest rs 0 [1, 2] = 0 ∧ fewest rs 2 [1, 0] = 2 := by decide +kernel

/-- A smaller count wins over an earlier place, and among two of the least the earlier one is taken. The rows `0 ≤ y` are counted: without them
the second unknown would leave no row that has it. -/
theorem counts : let rs := startRows 3 (guards [([1, 1, 0], -5), ([1, 0, 1], 6), ([-1, 0, 0], 2)])
    [0, 1, 2].map (nextRows rs) = [6, 5, 5] ∧ fewest rs 0 [1, 2] = 1 := by decide +kernel

/-- **No positive coefficient**: the step combines nothing, and the rows with the unknown are gone. -/
theorem no_positive : let rs := startRows 2 (guards [([-1, 2], 1), ([-2, -1], 3), ([0, 1], -4)])
    combosAt 0 rs = 0 ∧ nextRows rs 0 = 2 ∧ fewest rs 0 [1] = 0 ∧ taken fewest at500 2 (guards [([-1, 2], 1), ([-2, -1], 3), ([0, 1], -4)]) =
      [(0, 0), (1, 1)] := by decide +kernel

/-- **No negative coefficient**: with the rows `0 ≤ y` this can't happen (`nonneg_stays`), so the rows are given without them. Again nothing
is combined. -/
theorem no_negative : let rs : List FMRow := [⟨[2, 1], 3, [1, 0]⟩, ⟨[1, -1], 1, [0, 1]⟩]
    combosAt 0 rs = 0 ∧ nextRows rs 0 = 0 ∧ fewest rs 0 [1] = 0 ∧
      stepsBy fewest at500 2 [0, 1] rs ⟨0, 2, 3⟩ = .done [] ⟨0, 2, 3⟩ := by decide +kernel

/-- **The choice is only one step ahead.** In A:19033 the unknown 2 leaves 9 rows and the others 10, but then the old order needs 8
combinations in all and the new one 18. -/
def misled : List Row := guards [([1, -3, 1], -6), ([-3, 1, -2], -4), ([-3, -2, -1], 2), ([2, -3, 0], 7), ([-2, 1, 1], -1)]

theorem misled_costs : [0, 1, 2].map (nextRows (startRows 3 misled)) = [10, 10, 9] ∧
    taken given at500 3 misled = [(0, 8), (1, 0), (2, 0)] ∧ taken fewest at500 3 misled = [(2, 6), (0, 12), (1, 0)] ∧
    (elimSharp at500 3 misled).used.combos = 8 ∧ (elimFewest at500 3 misled).used.combos = 18 := by decide +kernel

/-! ## The budget -/

/-- E:9137, which has a sum. -/
def exact : List Row := guards [([2, 2, 1, 1, -2], -3), ([1, 2, 2, 1, -2], 2), ([1, 2, -1, -2, 1], 2), ([0, -1, -2, 1, 1], -3), ([2, 0, 2, -2, 1], 3), ([-1, -2, 2, -1, -1], -1), ([1, 1, 2, -2, -2], -2)]

/-- **An exact limit**: the last of five steps needs one combination, the 501st. The old order would need 1,803 after three steps. -/
theorem threshold : elimFewest at500 5 exact = .stopped .combos (some 2) 501 ⟨500, 411, 4020⟩ ∧
    (answer (elimFewest at501) 5 exact matches .sum _ ⟨501, 411, 4020⟩) = true ∧
    elimSharp at500 5 exact = .stopped .combos (some 3) 1803 ⟨120, 93, 174⟩ := by decide +kernel

/-- **Nothing allowed, one row too many, one number too large.** -/
theorem limits : elimFewest ⟨0, 0, 0⟩ 3 misled = .stopped .rows none 8 ⟨0, 0, 0⟩ ∧
    elimFewest ⟨8, 500, 10 ^ 9⟩ 3 misled = .stopped .rows (some 2) 9 ⟨0, 8, 7⟩ ∧
    elimFewest ⟨500, 500, 6⟩ 3 misled = .stopped .size none 7 ⟨0, 8, 0⟩ ∧
    (elimFewest ⟨13, 18, 48⟩ 3 misled).used = ⟨18, 13, 48⟩ := by decide +kernel

/-! ## Pairs first -/

/-- **A pair is found as before**: the elimination isn't asked, whatever its order. -/
theorem pair_first : [elimSharp at500, elimFewest at500, orRetry (elimSharp at500) (elimFewest at500)].map (fun Q => answer Q 4 M14Tests.two) =
    List.replicate 3 (.pair [1, 1]) := by decide +kernel

/-- **An equation keeps its place and its sign**: the first guard is the equation, and the last one has no known constant. -/
theorem equation_sum : (answer (elimFewest at500) 3 M14Tests.equation).vector = some [-1, 1, 1, 0] := by decide +kernel

/-! ## A second attempt -/

/-- Three guards of A:12256. -/
def twoWays : List Row := guards [([2, 0], -2), ([2, -3], 8), ([-2, 1], -1)]

/-- **The order can change the multipliers.** Both pass. Asked second, the new order leaves the old ones alone. -/
theorem other_vector : (elimSharp at500 2 twoWays).vectors = [[8, 4, 12]] ∧ (elimFewest at500 2 twoWays).vectors = [[4, 2, 6]] ∧
    [[8, 4, 12], [4, 2, 6]].map (rowsOk 2 twoWays) = [true, true] ∧
    (orRetry (elimSharp at500) (elimFewest at500) 2 twoWays).vectors = [[8, 4, 12]] := by decide +kernel

/-- E:926. Its guards have no sum that either order knows of. -/
def lost : List Row := guards [([-2, 0, -1, 2, -1], -3), ([1, -1, 1, 2, 2], -3), ([-1, -1, 0, -1, 2], -2), ([2, 2, 2, 1, -2], 1), ([1, -2, 1, 1, -2], 1), ([-1, 1, 1, 1, 2], -2), ([-2, -1, 0, 1, -2], 3)]

/-- **The one system of the sets that only the old order ends on.** The new order stops, before 694 combinations where the old one ends after
180. With the new order asked second the old reply stays. -/
theorem lost_and_kept : answer (elimSharp at500) 5 lost = .noSum 0 ⟨180, 83, 152⟩ ∧
    answer (elimFewest at500) 5 lost = .stopped .combos (some 1) 694 ⟨82, 59, 36⟩ ∧
    answer (orRetry (elimSharp at500) (elimFewest at500)) 5 lost = .noSum 0 ⟨180, 83, 152⟩ ∧
    charged (elimSharp at500) (elimFewest at500) 5 lost = 180 := by decide +kernel

/-! ## A system that the new order closes -/

/-- E:8309, open in the command: the old order stops at the unknown 3, which needs 9,094 combinations. -/
def solvedGuards : List (List Int × Int) := [([-2, 0, 2, -2, 1], -2), ([2, 1, -1, -1, -2], -3), ([1, -1, 1, 1, 2], 1), ([-1, 0, 0, 2, -1], 3), ([-1, 0, 2, -2, 1], 2), ([1, -2, 0, -2, 0], 3)]

theorem solved : (elimSharp at500 5 (guards solvedGuards) matches .stopped .combos ..) = true ∧
    answer (elimFewest at500) 5 (guards solvedGuards) = .sum [0, 4, 4, 6, 6, 0] ⟨12, 11, 22⟩ ∧
    answer (orRetry (elimSharp at500) (elimFewest at500)) 5 (guards solvedGuards) = .sum [0, 4, 4, 6, 6, 0] ⟨12, 11, 22⟩ ∧
    charged (elimSharp at500) (elimFewest at500) 5 (guards solvedGuards) = 258 := by decide +kernel

def unknown (j : Nat) : Var (natCtx 5 []) .nat := match j with
  | 0 => .here | 1 => .there .here | 2 => .there (.there .here) | 3 => .there (.there (.there .here)) | _ => .there (.there (.there (.there .here)))

/-- The same as a program: five unknowns, the guards, and the innermost unknown as the result. -/
def query : Tm [] .nat :=
  lets 5 (solvedGuards.foldr (fun (cs, k) e => .guard (.atom .le ((cs.zipIdx.filter (·.1 ≠ 0)).map fun (c, j) => (c, unknown j)) k) e) (.var .here))

/-- **It has no result**, by the rule `freeN` and the multipliers that were found. -/
theorem query_none (v : Val .nat) (hv : Total v) : ¬ Derives .nil query v :=
  (AbsCases.checkX_sound (c := .freeN 5 [0, 4, 4, 6, 6, 0]) (by decide +kernel)).excl v hv

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M22Pivot.fewest_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M22Pivot.fewest_spec
/-- info: 'Cleap.Bridge.M22Pivot.stepsBy_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms M22Pivot.stepsBy_eq
/-- info: 'Cleap.Bridge.M22Pivot.orderBy_perm' depends on axioms: [propext] -/
#guard_msgs in
#print axioms M22Pivot.orderBy_perm
/-- info: 'Cleap.Bridge.M22Pivot.elimBy_used' depends on axioms: [propext] -/
#guard_msgs in
#print axioms M22Pivot.elimBy_used
/-- info: 'Cleap.Bridge.M22Pivot.elimBy_given' depends on axioms: [propext] -/
#guard_msgs in
#print axioms M22Pivot.elimBy_given
/-- info: 'Cleap.Bridge.M22Pivot.elimBy_done' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M22Pivot.elimBy_done
/-- info: 'Cleap.Bridge.M22Pivot.after_faithful' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M22Pivot.after_faithful
/-- info: 'Cleap.Bridge.M22Pivot.elimBy_vectors' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M22Pivot.elimBy_vectors
/-- info: 'Cleap.Bridge.M22Pivot.nonneg_stays' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M22Pivot.nonneg_stays
/-- info: 'Cleap.Bridge.M22Pivot.orRetry_keep' depends on axioms: [propext] -/
#guard_msgs in
#print axioms M22Pivot.orRetry_keep
/-- info: 'Cleap.Bridge.M22Pivot.orRetry_second' depends on axioms: [propext] -/
#guard_msgs in
#print axioms M22Pivot.orRetry_second
/-- info: 'Cleap.Bridge.M22Pivot.charged_le' depends on axioms: [propext] -/
#guard_msgs in
#print axioms M22Pivot.charged_le
/-- info: 'Cleap.Bridge.M22Tests.query_none' depends on axioms: [propext] -/
#guard_msgs in
#print axioms M22Tests.query_none

end Cleap.Bridge.M22Tests
