import Cleap.Bridge.M21Client
import Cleap.Bridge.M60Redundant

/-!
# Cleap.Bridge.M60Tests: conditions on remainders that say nothing new (step M60)

doc/TASK-LEAN-AFTER-692.md M60; doc/reports/REPORT-M60.md. A guard is its coefficients, in the order of the unknowns, and its constant. The hidden unknown
`t` is the last one.
-/

open Cleap.Source (Total Derives)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round (Src Derivation)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range hiding split split_iff project_iff Stop Reply
open Cleap.Bridge.M36Even hiding Stop
open Cleap.Bridge.M44Scale
open Cleap.Bridge.M60Redundant

namespace Cleap.Bridge.M60Tests

def rows (n : Nat) (s : Guards) : List Row := rowsOf (system (numIx .nil) 0 (query n s)).2

inductive Said where
  | redundant (w : Reason)
  | needed (y : List Nat)
  | stopped (why : Halt)
  deriving DecidableEq, Repr

/-- The reply of the search, without its proofs. -/
def said (d n : Nat) (rs : List Row) (l u : Row) (lim : Limits := {}) : Said :=
  match settle lim d n rs l u with
  | .redundant w _ => .redundant w
  | .needed y .. => .needed y
  | .stopped why => .stopped why

/-- What is left when the last unknown is taken out, before and after the search. -/
def left (n : Nat) (s : Guards) : Option (List Need × List Need) :=
  (takeOutAny n (n - 1) (rows n s)).toOption.map fun l => (l.needs, slimLeft {} (n - 1) l)

/-- One line that adds up rows, and nothing else. -/
def sum (parts : List (Int × Src)) (says : Row) : Derivation := ⟨[⟨.sum parts, says⟩], .line 0⟩

/-! ## The brief's example, `a ≤ 2t ≤ 3a` -/

def triple : Guards := [([1, -2], 0), ([-3, 2], 0)]

/-- **The condition goes, and a row is all that is left.** -/
theorem triple_left : left 2 triple = some ([.row ([-3], 0), .parity ([1], 0) ([-3], 0)], [.row ([-3], 0)]) := by decide +kernel

/-- **The width test doesn't cover it**: at `a = 0` the width is 0, and the rows allow that. So no derivation shows that the width is 1. The multiple `2 · a` does. -/
theorem triple_reasons :
    value (widthRow 2 ([1], 0) ([-3], 0)) [0] = 1 ∧
    (∀ D, (Reason.check 2 1 [([-3], 0)] ([1], 0) ([-3], 0) (.width D)).isSome = true) ∧
    Reason.check 2 1 [([-3], 0)] ([1], 0) ([-3], 0) (.multiple ([1], 0) (sum [(1, .row 0)] ([1], 1)) (sum [(1, .row 0)] ([1], 1))) = none := by
  refine ⟨by decide +kernel, fun D => ?_, by decide +kernel⟩
  cases h : Reason.check 2 1 [([-3], 0)] ([1], 0) ([-3], 0) (.width D) with
  | some _ => rfl
  | none =>
    have := follows (y := [0]) (Option.map_eq_none_iff.mp h) (by decide +kernel)
    exact absurd this (by decide +kernel)

/-- **All values of the term**: every number, 0 among them. -/
theorem triple_values (m : Nat) : Derives .nil (query 2 triple) (.ofNat m) := by
  have hn : (system (numIx .nil) 0 (query 2 triple)).1 = 2 := by decide +kernel
  have hl : takeOutAny (system (numIx .nil) 0 (query 2 triple)).1 1 (rows 2 triple) = .ok ⟨2, ⟨[], [([1], 0)], [([-3], 0)]⟩⟩ := by rfl
  refine (derives_iff_slim (i := 0) (k := 1) (by decide +kernel) hl (found {} 2 1 [([-3], 0)]) (Total.ofNat m) (PairSound.num?_ofNat m)).mpr ⟨[], by rw [hn]; rfl, ?_⟩
  have hs : slim 2 1 (found {} 2 1 [([-3], 0)]) (Left.needs ⟨2, ⟨[], [([1], 0)], [([-3], 0)]⟩⟩) = [.row ([-3], 0)] := by decide +kernel
  show AllHold 2 (slim 2 1 _ _) [m]
  rw [hs]
  intro q hq
  cases List.mem_singleton.mp hq
  show (-3 : Int) * m + 0 + 0 ≤ 0
  omega

/-! ## Widths -/

/-- `a ≤ 3t ≤ a + w`. -/
def widths (w : Int) : Guards := [([1, -3], 0), ([-1, 3], -w)]

/-- **With `w = 2` the condition goes, and with less it stays.** For `w = 1` the numbers 3t would have to be 1 or 2 at `a = 1`. -/
theorem widths_left :
    left 2 (widths 2) = some ([.row ([-1], -2), .parity ([1], 0) ([-1], -2)], [.row ([-1], -2)]) ∧
    left 2 (widths 1) = some ([.row ([-1], -1), .parity ([1], 0) ([-1], -1)], [.row ([-1], -1), .parity ([1], 0) ([-1], -1)]) ∧
    said 3 1 [([-1], -1)] ([1], 0) ([-1], -1) = .needed [1] := by decide +kernel

/-- **An interval of one odd number has no even number**, `a ≤ 2t ≤ a` at 1. No evidence is accepted for it. -/
theorem single (w : Reason) : (w.check 2 1 [([-1], 0)] ([1], 0) ([-1], 0)).isSome = true :=
  no_reason (y := [1]) (by decide +kernel) (by decide +kernel) w

/-- The width test on its own, for `w = 2`. The same evidence is refused for `w = 1`. -/
theorem width_evidence :
    Reason.check 3 1 [([-1], -2)] ([1], 0) ([-1], -2) (.width (sum [(1, .row 0)] ([0], 1))) = none ∧
    Reason.check 3 1 [([-1], -1)] ([1], 0) ([-1], -1) (.width (sum [(1, .row 0)] ([0], 1))) = some (.width (.line 0 (.differs ([0], 0)))) := by
  decide +kernel

/-! ## Several bounds together -/

/-- `a ≤ 2t`, `b ≤ 2t`, `2t ≤ 3a`, `2t ≤ b + 1`. -/
def competing : Guards := [([1, 0, -2], 0), ([0, 1, -2], 0), ([-3, 0, 2], 0), ([0, -1, 2], -1)]

/-- **Two of the four conditions go.** That `a ≤ 2t ≤ 3a` and `b ≤ 2t ≤ b + 1` can be met says nothing of the two crossed pairs. -/
theorem competing_left : left 3 competing = some
    ([.row ([-3, 0], 0), .row ([0, -1], -1), .parity ([1, 0], 0) ([-3, 0], 0), .parity ([1, 0], 0) ([0, -1], -1), .parity ([0, 1], 0) ([-3, 0], 0),
        .parity ([0, 1], 0) ([0, -1], -1)],
      [.row ([-3, 0], 0), .row ([0, -1], -1), .parity ([1, 0], 0) ([0, -1], -1), .parity ([0, 1], 0) ([-3, 0], 0)]) := by decide +kernel

/-- Both that stay are needed beside the rows. -/
theorem competing_needed :
    said 2 2 [([-3, 0], 0), ([0, -1], -1)] ([1, 0], 0) ([0, -1], -1) = .needed [1, 0] ∧
    said 2 2 [([-3, 0], 0), ([0, -1], -1)] ([0, 1], 0) ([-3, 0], 0) = .needed [0, 1] := by decide +kernel

/-- **One number satisfies all four bounds**, wherever the needs that stay hold. -/
theorem competing_witness {l : Left} (h : takeOutAny 3 2 (rows 3 competing) = .ok l) {y : List Nat} (hy : AllHold l.magnitude (slimLeft {} 2 l) y) :
    Holds (rows 3 competing) (insertAt 2 (l.witness y) y) := (slim_witness h hy).1

/-! ## What the premises may be -/

/-- **Two equal conditions may not justify each other.** Each of them follows from the other, but without both the numbers 1 and 1 would pass, for
`a ≤ 2t ≤ b`. In `slim` only rows are premises, so both stay. -/
theorem no_circle :
    let c : Need := .parity ([1, 0], 0) ([0, -1], 0)
    let qs : List Need := [.row ([0, -1], 0), .row ([1, -1], 0), c, c]
    (∀ y, c.Holds 2 y → c.Holds 2 y) ∧ ¬ AllHold 2 qs [1, 1] ∧ AllHold 2 [.row ([0, -1], 0), .row ([1, -1], 0)] [1, 1] ∧
    slim 2 2 (found {} 2 2 (rowsIn qs)) qs = qs := ⟨fun _ h => h, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **The row of the upper bound is needed**, for natural numbers. `-3 ≤ 2t ≤ -3` has no solution. But no natural `q` satisfies the two rows of the exact test, so
without the row `3 ≤ 0` that test would drop the condition. It refuses instead. -/
theorem upper_needed :
    ¬ (Need.parity ([], -3) ([], 3)).Holds 2 [] ∧
    M23Round.check 1 (consOf (gapRows 2 [] ([], -3) ([], 3))) (sum [(1, .row 0)] ([2], 2)) = none ∧
    Reason.check 2 0 [] ([], -3) ([], 3) (.gap (sum [(1, .row 0)] ([2], 2))) = some .noUpper ∧
    said 2 0 [] ([], -3) ([], 3) = .stopped .noUpper := by decide +kernel

/-- **Rows without a solution make every condition redundant.** Then it isn't the condition that is weak. -/
theorem vacuous : (match said 2 1 [([-1], 0), ([1], 1)] ([1], 0) ([-1], 0) with | .redundant _ => true | _ => false) = true := by decide +kernel

/-! ## Evidence and stops -/

/-- **Bad evidence changes nothing**: a derivation for another condition, a multiple that is too large, the divisor 0. -/
theorem refused :
    slim 2 1 (fun _ _ => some (.gap (sum [] ([0, 0], 1)))) [.row ([-3], 0), .parity ([1], 0) ([-3], 0)] = [.row ([-3], 0), .parity ([1], 0) ([-3], 0)] ∧
    Reason.check 2 1 [([-3], 0)] ([1], 0) ([-3], 0) (.multiple ([2], 0) (sum [(1, .row 0)] ([3], 1)) (sum [(1, .row 0)] ([-1], 1))) =
      some (.above (.last (.leftover 0 (-1)))) ∧
    Reason.check 0 1 [] ([], 0) ([], 0) (.width (sum [] ([0], 0))) = some .divisorZero := by decide +kernel

/-- **A limit keeps the condition**, and says so. -/
theorem limited :
    said 2 1 [([-3], 0)] ([1], 0) ([-3], 0) { size := 1 } = .stopped (.tooLarge 3) ∧
    said 2 1 [([-3], 0)] ([1], 0) ([-3], 0) { one := { rounds := 0 } } = .stopped (.finder .rounds) := by decide +kernel

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M60Redundant.redundant_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M60Redundant.redundant_iff
/--
info: 'Cleap.Bridge.M60Redundant.check_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M60Redundant.check_sound
/--
info: 'Cleap.Bridge.M60Redundant.width_sharp' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M60Redundant.width_sharp
/--
info: 'Cleap.Bridge.M60Redundant.slim_witness' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M60Redundant.slim_witness
/--
info: 'Cleap.Bridge.M60Redundant.derives_iff_slim' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M60Redundant.derives_iff_slim
/--
info: 'Cleap.Bridge.M60Tests.triple_values' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms triple_values

end Cleap.Bridge.M60Tests
