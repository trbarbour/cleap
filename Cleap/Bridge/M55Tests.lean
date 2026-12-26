import Cleap.Bridge.M21Client
import Cleap.Bridge.M55Shared

/-!
# Cleap.Bridge.M55Tests: one exclusion for all remainders (step M55)

doc/TASK-LEAN-AFTER-654.md M55; doc/reports/REPORT-M55.md. A guard is its coefficients, in the order of the unknowns, and its constant. The hidden unknown
`t` is the last one, and a case is the remainders of the others.
-/

open Cleap.Bridge.AbsRules (Excl)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round (Src Derivation)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range (Parts value)
open Cleap.Bridge.M36Even hiding Stop
open Cleap.Bridge.M45Lazy hiding Reply Stop
open Cleap.Bridge.M55Shared

namespace Cleap.Bridge.M55Tests

def rows (n : Nat) (s : Guards) : List Row := rowsOf (system (numIx .nil) 0 (query n s)).2

/-- A reply without its proofs. -/
inductive Said where
  | point (y : List Nat)
  | shared (D : Derivation)
  | cases (remainders : List (List Nat))
  | stopped (why : Halt)
  deriving DecidableEq, Repr

/-- What the search says, with the number of cases it looked at. -/
def said (d n : Nat) (qs : List Need) (lim : Limits := {}) : Said × Nat :=
  let (r, w) := settle lim d n qs
  (match r with
    | .point y .. => .point y
    | .shared D _ => .shared D
    | .cases es _ => .cases (es.map (·.remainders))
    | .stopped why => .stopped why, w.after.cases)

/-- One line that adds up rows, and nothing else. -/
def sum (parts : List (Int × Src)) (says : Row) : Derivation := ⟨[⟨.sum parts, says⟩], .line 0⟩

/-! ## One sum for all cases, about the original term -/

/-- `a ≤ 2t`, `2t ≤ b`, `b + 1 ≤ a`. -/
def between : Guards := [([1, 0, -2], 0), ([0, -1, 2], 0), ([-1, 1, 0], 1)]

def betweenParts : Parts := ⟨[([-1, 1], 1)], [([1, 0], 0)], [([0, -1], 0)]⟩

theorem between_parts : takeOut 2 3 2 (rows 3 between) = .ok betweenParts := by rfl

theorem between_needs : needs 2 betweenParts = [.row ([-1, 1], 1), .row ([0, -1], 0), .parity ([1, 0], 0) ([0, -1], 0)] := by rfl

/-- **The multipliers 1, 0, 1 serve all four cases**: the coefficients add up to 0, and the constant is at least 1 for all remainders. -/
theorem between_combo : weigh 2 (needs 2 betweenParts) [1, 0, 1] = none ∧
    (classes 2 2).map (fun c => combine [1, 0, 1] ((needs 2 betweenParts).map (small 2 c))) = [([0, 0], 1), ([0, 0], 1), ([0, 0], 1), ([0, 0], 2)] := by
  decide +kernel

/-- The search finds the same sum, and looks at no case. -/
theorem between_said : said 2 2 (needs 2 betweenParts) = (.shared (sum [(1, .row 2), (1, .row 0)] ([0, 0], 1)), 0) := by decide +kernel

/-- **The original term has no value.** -/
theorem between_excl : Excl .nil (query 3 between) :=
  term_shared (d := 2) (i := 2) (m := 2) (p := betweenParts) (by rfl) (D := sum [(1, .row 2), (1, .row 0)] ([0, 0], 1)) (by decide +kernel)

/-- `2 - s ≤ 3t ≤ 0` and `s ≤ 1`, where `s` is the sum of 60 unknowns. -/
def many : List Need :=
  [.parity (List.replicate 60 (-1), 2) (List.replicate 60 0, 0), .row (List.replicate 60 1, -1)]

/-- **`3 ^ 60` cases, and one line.** No case is made. -/
theorem many_shared : shared 3 60 many (sum [(1, .row 0), (1, .row 1)] (List.replicate 60 0, 1)) = true := by decide +kernel

theorem many_none (y : List Nat) : ¬ AllHold 3 many y := shared_sound many_shared y

/-! ## Rounding that all remainders share -/

/-- `2a + 1 ≤ 4t ≤ 2a + 1`: odd, and a multiple of 4. -/
def odd : List Need := [.parity ([2], 1) ([-2], -1)]

/-- **The constant 1 may be rounded up to 2 in every case**, since `2a` is even and 4 is. Without that the constants add up to 0, which excludes nothing. -/
theorem odd_rounded : grain 4 [2] = 2 ∧ up 4 ([2], 1) = 2 ∧ up 4 ([-2], -1) = 0 ∧ weigh 4 odd [1] = none ∧ (1 : Int) + -1 = 0 := by decide +kernel

/-- `a ≤ 2t ≤ a - 1`. -/
def close : List Need := [.parity ([1], 0) ([-1], 1)]

/-- The least constant of each bound by itself, over all cases, added up. -/
def separate (d n : Nat) (l u : Row) : Int :=
  let least (r : Row) : Int := ((classes d n).map fun c => ceil d (value r c)).foldl min (ceil d r.2)
  least l + least u

/-- **The remainders of the two bounds hang together.** For an even `a` the constants are 0 and 1, and for an odd one 1 and 0. The sum is 1 in both cases,
and the affine bound says so. The least of each by itself is 0, and these add up to 0. -/
theorem correlated : (classes 2 1).map (fun c => (small 2 c (.parity ([1], 0) ([-1], 1))).2) = [1, 1] ∧ weigh 2 close [1] = none ∧
    separate 2 1 ([1], 0) ([-1], 1) = 0 := by decide +kernel

/-! ## Refused, rightly -/

/-- `a ≤ 2t ≤ b`, `b ≤ a`. -/
def equal : List Need := [.row ([-1, 1], 0), .parity ([1, 0], 0) ([0, -1], 0)]

/-- **A least constant of zero excludes nothing**: with `a = b = 0` there is a solution. -/
theorem zero_minimum : weigh 2 equal [1, 1] = some (.bound 0) ∧ AllHold 2 equal [0, 0] := by decide +kernel

/-- `a + b ≤ 0`. -/
def corner : List Need := [.row ([1, 1], 0)]

/-- **One corner is enough to refuse.** The multiplier 1 excludes three of the four cases. In the first one the constant is 0, and there is the solution. -/
theorem one_corner : (classes 2 2).map (fun c => (small 2 c (.row ([1, 1], 0))).2) = [0, 1, 1, 1] ∧ weigh 2 corner [1] = some (.bound 0) ∧
    (said 2 2 corner).1 = .point [0, 0] := by decide +kernel

/-- `2 ≤ a`. -/
def large : List Need := [.row ([-1], 2)]

/-- **The coefficients must be looked at too.** The constant is at least 1 for both remainders, and still `a = 2` is a solution: the quotient counts as well. -/
theorem coefficients_count : 0 < boxLow 2 (combine [1] (large.map (loose 2))) ∧ weigh 2 large [1] = some (.leftover 0 (-1)) ∧ AllHold 2 large [2] := by decide +kernel

/-- The divisor 0 is refused, and so are no multipliers. -/
theorem nothing : weigh 0 odd [1] = some .divisorZero ∧ weigh 2 close [] = some (.bound 0) ∧ shared 0 1 odd (sum [(1, .row 0)] ([0], 1)) = false := by
  decide +kernel

/-! ## One derivation isn't always there -/

/-- `a + 3 ≤ 2t ≤ 3 - a`. -/
def tight : List Need := [.parity ([1], 3) ([1], -3)]

/-- **The same step in every case, and still not one for all.** In both cases the one row says `2z + 1 ≤ 0`. But for an even `a` that needs the rounding of
`a + 3`, and for an odd one it needs the 4 itself. The loose row is `2a ≤ 0`, which 0 satisfies. So no derivation about loose rows can work, and the cases are needed. -/
theorem same_steps : (classes 2 1).map (fun c => tight.map (small 2 c)) = [[([2], 1)], [([2], 1)]] ∧ tight.map (loose 2) = [([2], 0)] ∧
    (∀ D, shared 2 1 tight D = false) ∧ said 2 1 tight = (.cases [[0], [1]], 2) :=
  ⟨by decide +kernel, by decide +kernel, fun D => no_shared (y := [0]) (by unfold Sol; decide +kernel) D, by decide +kernel⟩

/-- `a ≤ 2t ≤ a` and `a = 2b + 1`, from step M45's tests. -/
def clash : List Need := [.row ([1, -2], -1), .row ([-1, 2], 1), .row ([-1, 0], 0), .parity ([1, 0], 0) ([-1, 0], 0)]

/-- **Even and odd have different reasons**, so all four cases are needed. With a limit of three there is no answer. -/
theorem clash_cases : (∀ D, shared 2 2 clash D = false) ∧ said 2 2 clash = (.cases (classes 2 2), 4) ∧
    said 2 2 clash { cases := 3 } = (.stopped .cases, 3) :=
  ⟨fun D => no_shared (y := [1, 0]) (by unfold Sol; decide +kernel) D, by decide +kernel, by decide +kernel⟩

/-- The entries that the search gives. -/
def entries : List Entry := match (settle {} 2 2 clash).1 with
  | .cases es _ => es
  | _ => []

/-- **A case that comes twice in place of another is still refused** there, by step M45's check. One derivation for all names no case, so it can't have this
fault. -/
theorem duplicated : check 2 2 clash entries = none ∧ (entries.set 3 (entries.getD 0 ⟨[], ⟨[], .row 0⟩⟩)).length = 2 ^ 2 ∧
    check 2 2 clash (entries.set 3 (entries.getD 0 ⟨[], ⟨[], .row 0⟩⟩)) = some (.missing [1, 1]) := by decide +kernel

/-! ## Divisions -/

/-- `2a ≤ 2b + 1`, `2b + 1 ≤ 2a` and `a ≤ 5t ≤ a`. -/
def halves : List Need := [.row ([2, -2], -1), .row ([-2, 2], 1), .parity ([1, 0], 0) ([-1, 0], 0)]

/-- **A derivation with a division for all cases**: `2(b - a) + 1 ≤ 0` is divided by 2 and gives `b - a + 1 ≤ 0`, and the other row gives
`a - b ≤ 0`. The sum of the rows as they are is no contradiction. -/
theorem divided : shared 5 2 halves ⟨[⟨.div 2 (.row 1), ([-1, 1], 1)⟩, ⟨.div 2 (.row 0), ([1, -1], 0)⟩, ⟨.sum [(1, .line 0), (1, .line 1)], ([0, 0], 1)⟩], .line 2⟩ =
    true ∧ weigh 5 halves [1, 1, 0] = some (.bound 0) := by decide +kernel

/-- **What a division loses.** With the divisor 3 and the remainder 2, the bound for `2a - 1 ≤ 0` is reached: 3 = 3 · 1. After a division by 2 it isn't:
the case has the constant 1 still, and the bound is 2, where 3 would be right. -/
theorem division_loses : value (loose 3 (.row ([2], -1))) [2] = 3 * (small 3 [2] (.row ([2], -1))).2 ∧
    value (M23Round.divide 2 (loose 3 (.row ([2], -1)))) [2] = 2 ∧ 3 * M23Round.ceil (small 3 [2] (.row ([2], -1))).2 2 = 3 := by decide +kernel

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M55Shared.loose_holds' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M55Shared.loose_holds
/--
info: 'Cleap.Bridge.M55Shared.constant_bound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M55Shared.constant_bound
/--
info: 'Cleap.Bridge.M55Shared.boxLow_le' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M55Shared.boxLow_le
/--
info: 'Cleap.Bridge.M55Shared.boxLow_reached' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M55Shared.boxLow_reached
/--
info: 'Cleap.Bridge.M55Shared.boxLow_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M55Shared.boxLow_eq
/--
info: 'Cleap.Bridge.M55Shared.combo_case' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M55Shared.combo_case
/--
info: 'Cleap.Bridge.M55Shared.combo_cases' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M55Shared.combo_cases
/--
info: 'Cleap.Bridge.M55Shared.combo_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M55Shared.combo_sound
/--
info: 'Cleap.Bridge.M55Shared.shared_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M55Shared.shared_sound
/--
info: 'Cleap.Bridge.M55Shared.shared_cases' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M55Shared.shared_cases
/--
info: 'Cleap.Bridge.M55Shared.no_shared' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M55Shared.no_shared
/--
info: 'Cleap.Bridge.M55Shared.below_plus' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M55Shared.below_plus
/--
info: 'Cleap.Bridge.M55Shared.below_div' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M55Shared.below_div
/--
info: 'Cleap.Bridge.M55Shared.below_end' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M55Shared.below_end
/--
info: 'Cleap.Bridge.M55Shared.settle_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M55Shared.settle_sound
/--
info: 'Cleap.Bridge.M55Shared.rows_shared' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M55Shared.rows_shared
/--
info: 'Cleap.Bridge.M55Shared.term_shared' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M55Shared.term_shared
/--
info: 'Cleap.Bridge.M55Tests.between_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms between_excl
/--
info: 'Cleap.Bridge.M55Tests.many_none' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms many_none
/--
info: 'Cleap.Bridge.M55Tests.same_steps' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms same_steps

end Cleap.Bridge.M55Tests
