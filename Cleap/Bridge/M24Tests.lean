import Cleap.Bridge.M14Tests
import Cleap.Bridge.M24Early

/-!
# Cleap.Bridge.M24Tests: a sum of guards that is seen before the elimination ends (step M24)

doc/TASK-LEAN-PARALLEL-501.md, M24. The generated systems are measured outside the library, by `scripts/m24` (`doc/reports/REPORT-M24.md`). Those
that show something are here, by their name there.
-/

open Cleap.Source (Total Derives Tm Var Val)
open Cleap.Bridge
open Cleap.Bridge.AbsCases (Row FMRow fmStep natCtx lets checkX)
open Cleap.Bridge.M14Find
open Cleap.Bridge.M24Early

namespace Cleap.Bridge.M24Tests

/-- Guards `Σ c · x + k ≤ 0`. -/
def guards (s : List (List Int × Int)) : List Row := s.map fun (cs, k) => ⟨cs, some k, .le⟩

def upTo (k : Nat) : Budget := ⟨k, k, 10 ^ 9⟩

/-- Remembering, with the test and the scans of `finder`. -/
def remembering (b : Budget) : Fallback := fun n => elimHeld nonneg 2 (List.range n) b n

/-- The test that asks for no unknown. -/
def strict (b : Budget) : Fallback := fun n => elimEarly zeros 0 (List.range n) b n

/-! ## The two systems of the review -/

def e690Guards : List (List Int × Int) := [([-2, 1, 2, 1, -1], 0), ([2, 0, 0, 2, -2], 1), ([2, 1, 1, -2, 1], -2), ([2, 2, -1, 2, -1], -1), ([1, 1, -1, -1, 2], -3), ([-1, -1, 2, 1, 0], 3), ([2, -2, 0, 0, -2], 3)]
def e690 : List Row := guards e690Guards
def e3288 : List Row := guards [([1, -2, 1, 0, 2], -1), ([-1, -2, 0, 2, 1], 1), ([-2, -2, 0, -2, 0], 1), ([2, 1, 2, -2, 2], 2), ([1, 1, -2, 1, 2], -3), ([0, 1, 2, 0, -1], -2), ([-1, -2, -1, 1, 1], 3)]

/-- **The review's multipliers refute the guards as they were drawn**, and so do their halves. -/
theorem review_vectors : [[0, 2, 4, 0, 0, 4, 0], [0, 1, 2, 0, 0, 2, 0]].map (rowsOk 5 e690) = [true, true] ∧
    [[0, 0, 0, 2, 0, 6, 4], [0, 0, 0, 1, 0, 3, 2]].map (rowsOk 5 e3288) = [true, true] := by decide +kernel

/-- **E:690 at 500**: the old elimination stops before its fourth step. A row without unknowns is there after the third, and one without a negative
coefficient after the second. -/
theorem seen_690 : answer (elimSharp (upTo 500)) 5 e690 = .stopped .combos (some 3) 7322 ⟨242, 191, 256⟩ ∧
    answer (strict (upTo 500)) 5 e690 = .sum [0, 1, 2, 0, 0, 2, 0] ⟨242, 191, 256⟩ ∧
    answer (finder (upTo 500)) 5 e690 = .sum [0, 1, 2, 0, 0, 2, 0] ⟨57, 48, 46⟩ ∧
    answer (remembering (upTo 500)) 5 e690 = .sum [0, 1, 2, 0, 0, 2, 0] ⟨242, 191, 256⟩ := by decide +kernel

/-- **E:3288 at 500**: in the old order no row is without unknowns before the stop, so only the weaker test sees something. -/
theorem seen_3288 : answer (elimSharp (upTo 500)) 5 e3288 = .stopped .combos (some 3) 9754 ⟨250, 213, 396⟩ ∧
    answer (strict (upTo 500)) 5 e3288 = .stopped .combos (some 3) 9754 ⟨250, 213, 396⟩ ∧
    answer (finder (upTo 500)) 5 e3288 = .sum [0, 0, 0, 1, 0, 3, 2] ⟨42, 34, 19⟩ := by decide +kernel

/-- **A candidate exactly at the limit**: the step that makes it needs the 57th combination, and at 57 the next step stops. One less, and the step
that would make it isn't taken. -/
theorem at_the_limit : answer (finder ⟨500, 57, 10 ^ 9⟩) 5 e690 = .sum [0, 1, 2, 0, 0, 2, 0] ⟨57, 48, 46⟩ ∧
    answer (remembering ⟨500, 57, 10 ^ 9⟩) 5 e690 = .sum [0, 1, 2, 0, 0, 2, 0] ⟨57, 48, 46⟩ ∧
    answer (elimSharp ⟨500, 57, 10 ^ 9⟩) 5 e690 = .stopped .combos (some 2) 242 ⟨57, 48, 46⟩ ∧
    answer (finder ⟨500, 56, 10 ^ 9⟩) 5 e690 = answer (elimSharp ⟨500, 56, 10 ^ 9⟩) 5 e690 ∧
    (answer (finder ⟨500, 56, 10 ^ 9⟩) 5 e690 matches .stopped .combos (some 1) 57 _) = true := by decide +kernel

/-- The same for the rows and for the size of a number. -/
theorem other_limits : (answer (finder ⟨48, 57, 46⟩) 5 e690).vector = some [0, 1, 2, 0, 0, 2, 0] ∧
    (answer (finder ⟨47, 57, 46⟩) 5 e690 matches .stopped .rows (some 1) 48 _) = true ∧
    (answer (finder ⟨48, 57, 45⟩) 5 e690 matches .stopped .size (some 1) 46 _) = true := by decide +kernel

/-! ## What is no candidate -/

/-- **A positive constant isn't enough**: `-y + 1 ≤ 0` holds for `y = 1`. The scan passes over the row, and so would the check. -/
theorem negative_coefficient : nonneg [-1] = false ∧ scan nonneg 1 (guards [([-1], 1)]) (startRows 1 (guards [([-1], 1)])) = none ∧
    rowsOk 1 (guards [([-1], 1)]) [1] = false := by decide +kernel

/-- **Malformed multipliers are refused, and the search goes on**: too few, too many, and a negative one for `≤`. The rows claim `1 ≤ 0`. -/
theorem malformed : let rows := guards [([1], -1), ([-1], 2)]
    let bad : List FMRow := [⟨[0], 1, [1]⟩, ⟨[0], 1, [1, 1, 0]⟩, ⟨[0], 1, [-1, -1]⟩]
    scan nonneg 1 rows bad = none ∧ scan nonneg 1 rows (bad ++ [⟨[0], 1, [1, 1]⟩]) = some [1, 1] := by decide +kernel

/-- **Why the scan asks the check itself**: with a wrong test and no check, a wrong candidate would be returned and the sum behind it lost. With the
check the wrong test does no harm. -/
theorem unchecked_loses : let rows := (guards [([1, 0], 1), ([-1, 0], 2)])
    look (fun _ => true) (fun _ => true) [⟨[-1, 0], 2, [0, 1]⟩, ⟨[1, 0], 1, [1, 0]⟩] = some [0, 1] ∧ rowsOk 2 rows [0, 1] = false ∧
    look (fun _ => true) (rowsOk 2 rows) [⟨[-1, 0], 2, [0, 1]⟩, ⟨[1, 0], 1, [1, 0]⟩] = some [1, 0] := by decide +kernel

/-! ## Bounds and equations -/

/-- `b ≤ 0`, `a ≤ 0`, `c + 1 ≤ a + b`: a sum of three guards. -/
def small : List Row := guards [([0, 1, 0], 0), ([1, 0, 0], 0), ([-1, -1, 1], 1)]

/-- **What a bound `0 ≤ y` does**: after two steps the row is `c + 1 ≤ 0`. The strict test waits until `c` is combined with its bound. The
multipliers are the same, since a bound has none. -/
theorem before_the_bound : answer (finder (upTo 500)) 3 small = .sum [1, 1, 1] ⟨4, 6, 1⟩ ∧ answer (strict (upTo 500)) 3 small = .sum [1, 1, 1] ⟨5, 6, 1⟩ ∧
    answer (elimSharp (upTo 500)) 3 small = .sum [1, 1, 1] ⟨5, 6, 1⟩ := by decide +kernel

/-- `b = 0`, `c + 3 ≤ a + b`, `a ≤ 0`. -/
def signed : List Row := [⟨[0, -1, 0], some 0, .eq⟩, ⟨[-1, -1, 1], some 3, .le⟩, ⟨[1, 0, 0], some 0, .le⟩]

/-- **An equation may have a negative multiplier.** It gives two rows, and what they make is one entry, in the guard's place. For `≤` the same
vector is refused. -/
theorem signed_equation : answer (finder (upTo 500)) 3 signed = .sum [-1, 1, 1] ⟨5, 7, 3⟩ ∧
    rowsOk 3 (signed.map fun r => { r with rel := .le }) [-1, 1, 1] = false ∧
    (answer (finder (upTo 500)) 3 M14Tests.equation).vector = some [-1, 1, 1, 0] := by decide +kernel

/-! ## Old replies -/

/-- **A pair is found as before**, by each way. -/
theorem pair_first : [elimSharp (upTo 500), finder (upTo 500), remembering (upTo 500), finder ⟨0, 0, 0⟩].map (fun Q => answer Q 4 M14Tests.two) =
    List.replicate 4 (.pair [1, 1]) := by decide +kernel

/-- **A certain end stays**: M13's control, which only fractions satisfy. -/
theorem miss_stays : (Reply.ended (answer (elimSharp (upTo 500)) 4 M14Tests.fractions)) = true ∧
    answer (finder (upTo 500)) 4 M14Tests.fractions = answer (elimSharp (upTo 500)) 4 M14Tests.fractions ∧
    answer (remembering (upTo 500)) 4 M14Tests.fractions = answer (elimSharp (upTo 500)) 4 M14Tests.fractions := by decide +kernel

/-- E:671. -/
def twoWays : List Row := guards [([-1, -1, 2, -2, 0], 3), ([0, -2, 1, -1, -1], 2), ([1, 1, 2, 1, 1], -2), ([-1, 2, 1, 2, 0], 1)]

/-- **Returning at once can change the multipliers, remembering can't.** -/
theorem other_vector : (answer (elimSharp (upTo 500)) 5 twoWays).vector = some [3, 9, 9, 6] ∧
    (answer (finder (upTo 500)) 5 twoWays).vector = some [3, 3, 5, 2] ∧
    answer (remembering (upTo 500)) 5 twoWays = answer (elimSharp (upTo 500)) 5 twoWays := by decide +kernel

/-! ## Any order of the unknowns -/

/-- The unknowns in the reversed order: the scan sees another sum. -/
theorem reversed : let js := [4, 3, 2, 1, 0]
    (answer (elimIn js (upTo 200)) 5 e690 matches .stopped ..) = true ∧
    (answer (elimEarly nonneg 2 js (upTo 200)) 5 e690).vector.isSome = true ∧
    (answer (elimHeld nonneg 2 js (upTo 200)) 5 e690).vector.isSome = true := by decide +kernel

/-! ## A program -/

def unknown (j : Nat) : Var (natCtx 5 []) .nat := match j with
  | 0 => .here | 1 => .there .here | 2 => .there (.there .here) | 3 => .there (.there (.there .here)) | _ => .there (.there (.there (.there .here)))

/-- E:690 as a program: five unknowns, the guards, and the innermost unknown as the result. -/
def query : Tm [] .nat :=
  lets 5 (e690Guards.foldr (fun (cs, k) e => .guard (.atom .le ((cs.zipIdx.filter (·.1 ≠ 0)).map fun (c, j) => (c, unknown j)) k) e) (.var .here))

/-- **It has no result**, by the rule `freeN` as it is and the multipliers that were seen. -/
theorem query_none (v : Val .nat) (hv : Total v) : ¬ Derives .nil query v :=
  (AbsCases.checkX_sound (c := .freeN 5 [0, 1, 2, 0, 0, 2, 0]) (by decide +kernel)).excl v hv

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M24Early.backed_ok' depends on axioms: [propext] -/
#guard_msgs in
#print axioms M24Early.backed_ok
/-- info: 'Cleap.Bridge.M24Early.step_backed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M24Early.step_backed
/-- info: 'Cleap.Bridge.M24Early.combine_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M24Early.combine_lin
/-- info: 'Cleap.Bridge.M24Early.stays' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M24Early.stays
/-- info: 'Cleap.Bridge.M24Early.done_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M24Early.done_ok
/-- info: 'Cleap.Bridge.M24Early.scan_first' depends on axioms: [propext] -/
#guard_msgs in
#print axioms M24Early.scan_first
/-- info: 'Cleap.Bridge.M24Early.held_reply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M24Early.held_reply
/-- info: 'Cleap.Bridge.M24Early.held_used' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M24Early.held_used
/-- info: 'Cleap.Bridge.M24Early.early_used' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M24Early.early_used
/-- info: 'Cleap.Bridge.M24Early.early_reply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M24Early.early_reply
/-- info: 'Cleap.Bridge.M24Early.same_success' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M24Early.same_success
/-- info: 'Cleap.Bridge.M24Early.nonneg_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M24Early.nonneg_first
/-- info: 'Cleap.Bridge.M24Early.skip_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M24Early.skip_two
/-- info: 'Cleap.Bridge.M24Early.finder_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M24Early.finder_spec
/-- info: 'Cleap.Bridge.M24Early.finder_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M24Early.finder_two
/-- info: 'Cleap.Bridge.M24Early.elimIn_range' depends on axioms: [propext] -/
#guard_msgs in
#print axioms M24Early.elimIn_range
/-- info: 'Cleap.Bridge.M24Tests.query_none' depends on axioms: [propext] -/
#guard_msgs in
#print axioms query_none

end Cleap.Bridge.M24Tests
