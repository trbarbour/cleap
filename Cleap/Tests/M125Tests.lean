import Cleap.Bridge.M125Lazy
import Cleap.Bridge.M42Tests

/-!
# Cleap.Tests.M125Tests: names that are asked for late (step M125)

doc/TASK-LEAN-AFTER-976.md M125; doc/reports/REPORT-M125.md. A row `(cs, k)` says `cs · x + k ≤ 0`, here for the unknowns `a`, `b` and `c`. Rows are counted from 0. The kernel runs step M53
and all edits here.
-/

open Cleap.Source (Tm)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M125Lazy
open Cleap.Bridge

namespace Cleap.Tests.M125Tests

/-- What a test sees: whether the names were asked for, and the places if they were. -/
inductive Shown where
  | quiet
  /-- "No solution", and nobody has asked why. -/
  | unasked
  | asked (places : List Nat)
  deriving DecidableEq, Repr

variable {limit n : Nat} {order : List Nat} {rows : List Row}

def shown : State limit n order rows → Shown
  | .quiet _ => .quiet
  | .unasked _ => .unasked
  | .asked a => .asked a.places

/-- The states along some edits, the first one included. -/
def states (step : {rows : List Row} → (e : Edit) → State limit n order rows → State limit n order (e.on rows)) : List Edit → {rows : List Row} → State limit n order rows → List Shown
  | [], _, st => [shown st]
  | e :: es, _, st => shown st :: states step es (step e st)

def lazily (rows : List Row) (es : List Edit) : List Shown := states State.turn es (State.start 100 3 [1, 2] rows)
def eagerly (rows : List Row) (es : List Edit) : List Shown := states eager es (State.start 100 3 [1, 2] rows).forced

/-- `a + 3 ≤ b`. -/
def low : Row := ([1, -1, 0], 3)
/-- `2b ≤ 5c`, which the contradiction doesn't need. -/
def side : Row := ([0, 2, -5], 0)
/-- `3b ≤ 2a + 2c`. -/
def mid : Row := ([-2, 3, -2], 0)
/-- `c ≤ 4`. -/
def high : Row := ([0, 0, 1], -4)

/-- Step M109's system: `3a + 9 ≤ 3b ≤ 2a + 2c ≤ 2a + 8`. -/
def system : List Row := [low, side, mid, high]

/-! ## Edits that need no names -/

/-- **Nobody asks**: a row more, a stronger row, a multiple of a row, the same row again, and a row that came later and goes. -/
theorem never_asked : lazily system [.add ([0, 0, 1], -5), .put 0 ([1, -1, 0], 4), .put 2 ([-4, 6, -4], 0), .put 3 high, .put 4 ([0, 0, 1], 0), .drop 4] =
    [.unasked, .unasked, .unasked, .unasked, .unasked, .unasked, .unasked] := by decide +kernel

/-! ## Unused edits -/

/-- **An unused row changes, and goes.** The first of these edits asks, because the kept outcome doesn't say what is unused. The answer stays, and the places move up. -/
theorem unused : lazily system [.put 1 ([0, 2, -5], -20), .drop 1] = [.unasked, .asked [0, 2, 3], .asked [0, 1, 2]] ∧
    eagerly system [.put 1 ([0, 2, -5], -20), .drop 1] = [.asked [0, 2, 3], .asked [0, 2, 3], .asked [0, 1, 2]] := by decide +kernel

/-! ## Removed parents -/

/-- **A named row goes**, and there is a solution. When it comes back at the end, there is a new run, and its place is the new one. -/
theorem parent_gone : lazily system [.drop 2, .add mid] = [.unasked, .quiet, .unasked] ∧ eagerly system [.drop 2, .add mid] = [.asked [0, 2, 3], .quiet, .asked [0, 3, 2]] := by
  decide +kernel

/-- **With a copy of the named row the contradiction is there**, but the evidence goes with the row that it names. So step M53 runs again. -/
theorem copy_left : lazily (system ++ [mid]) [.drop 2] = [.unasked, .unasked] := by decide +kernel

/-! ## Changed coefficients -/

/-- `3b ≤ 2a + 2c` becomes `3b ≤ a + 2c`: stronger, so nobody asks. It becomes `3b ≤ 4a + 2c`: weaker, and there is a solution. The unused `2b ≤ 5c` becomes `b ≤ 5c`: that asks, and the
answer stays. -/
theorem coefficients : lazily system [.put 2 ([-1, 3, -2], 0)] = [.unasked, .unasked] ∧ lazily system [.put 2 ([-4, 3, -2], 0)] = [.unasked, .quiet] ∧
    lazily system [.put 1 ([0, 1, -5], 0)] = [.unasked, .asked [0, 2, 3]] := by decide +kernel

/-- **Two weak steps.** The row gets stronger, and then weaker, but not weaker than in the run. It is compared with the row of the run, so nobody asks. -/
theorem up_and_down : lazily system [.put 0 ([1, -1, 0], 9), .put 0 ([1, -1, 0], 5), .put 0 low] = [.unasked, .unasked, .unasked, .unasked] := by decide +kernel

/-! ## Explanations -/

/-- The places, and what is known after the question. -/
def explained (st : State limit n order rows) : Option (List Nat) × Shown := (st.explain.2, shown st.explain.1)

/-- **An explanation gives the places and keeps them.** Where there is a solution there is none. -/
theorem explanation : explained (State.start 100 3 [1, 2] system) = (some [0, 2, 3], .asked [0, 2, 3]) ∧ explained (State.start 100 3 [1, 2] [low, side, mid]) = (none, .quiet) := by
  decide +kernel

/-! ## Known without a new run -/

/-- With at most 5 rows on the way. -/
def tight (rows : List Row) (es : List Edit) : List Shown := states State.turn es (State.start 5 3 [1, 2] rows)

/-- **The evidence knows more than a new run**, which stops at the limit of rows. The rows are the same at the end. -/
theorem beyond_limit : tight system [.add ([0, 1, -1], 0), .add ([1, 0, 1], -7)] = [.unasked, .unasked, .unasked] ∧
    tight (system ++ [([0, 1, -1], 0), ([1, 0, 1], -7)]) [] = [.quiet] := by decide +kernel

/-! ## A client on the original term -/

/-- The system without the row that isn't needed. -/
def request : Guards := [low, mid, high]

/-- **The term has no value**, by evidence that was found for another one, with one row more. -/
theorem client : AbsRules.Excl .nil (query 3 request) := M89Stop.excl_of_rows (by
  rw [show (LeastPoint.system (numIx .nil) 0 (query 3 request)).1 = 3 by decide +kernel, show rowsOf (LeastPoint.system (numIx .nil) 0 (query 3 request)).2 = request by decide +kernel]
  exact ((State.start 100 3 [1, 2] system).turn (.drop 1)).sound (by decide +kernel))

end Cleap.Tests.M125Tests

/-- info: 'Cleap.Bridge.M125Lazy.serves_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M125Lazy.serves_ok

/-- info: 'Cleap.Bridge.M125Lazy.Asked.excl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M125Lazy.Asked.excl

/-- info: 'Cleap.Bridge.M125Lazy.shows_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M125Lazy.shows_eq

/-- info: 'Cleap.Bridge.M125Lazy.ask_turn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M125Lazy.ask_turn

/-- info: 'Cleap.Bridge.M125Lazy.turn_forced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M125Lazy.turn_forced

/-- info: 'Cleap.Bridge.M125Lazy.through_forced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M125Lazy.through_forced

/-- info: 'Cleap.Bridge.M125Lazy.State.sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M125Lazy.State.sound

/-- info: 'Cleap.Bridge.M125Lazy.State.finds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M125Lazy.State.finds

/-- info: 'Cleap.Bridge.M125Lazy.State.excl_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M125Lazy.State.excl_term

/-- info: 'Cleap.Tests.M125Tests.client' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Tests.M125Tests.client
