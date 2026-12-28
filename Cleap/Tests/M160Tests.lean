import Cleap.Bridge.M160Replay
import Cleap.Bridge.M42Tests

/-!
# Cleap.Tests.M160Tests: a derivation for every "no solution" that is kept (step M160)

doc/TASK-LEAN-AFTER-1201.md M160; doc/reports/REPORT-M160.md. A row `(cs, k)` says `cs · x + k ≤ 0`. Rows are counted from 0. The kernel runs step M53, all edits and all derivations here.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round (check Derivation)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range (consOf)
open Cleap.Bridge.M53Mixed (run)
open Cleap.Bridge.M125Lazy (Edit shows)
open Cleap.Bridge.M142Edits (ofOutcome)
open Cleap.Bridge.M160Replay
open Cleap.Bridge

namespace Cleap.Tests.M160Tests

/-- What a test sees: what is known, and the places of the rows that it is about. -/
inductive Seen where
  | quiet
  | names (ps : List Nat)
  | proof (ps : List Nat)
  /-- A row about another number of unknowns. -/
  | refused
  deriving DecidableEq, Repr

variable {limit n : Nat} {order : List Nat} {rows : List Row}

def seen : State limit n order rows → Seen
  | .quiet _ => .quiet
  | .names a => .names (a.needed.map (·.1))
  | .proof p => .proof (p.needed.map (·.1))

/-- The state after each edit, and the lines of the derivation if there is one to show. An edit comes with whether someone asks. -/
def go (way : Way) : List (Bool × Edit) → {rows : List Row} → Wide n rows → State limit n order rows → List (Seen × Option Nat)
  | [], _, _, _ => []
  | (w, e) :: es, _, hw, st => if he : EditWide n e then
      let (st, d) := turn way w e (hw.on he) st
      (seen st, d.map (·.1.lines.length)) :: go way es (hw.on he) st
    else [(.refused, none)]

/-- From the start on, where someone asks if `asked` says so. -/
def along (way : Way) (n : Nat) (order : List Nat) (rows : List Row) (asked : Bool) (es : List (Bool × Edit)) (limit : Nat := 100) : List (Seen × Option Nat) :=
  if hw : Wide n rows then
    let (st, d) := start way asked limit n order rows hw
    (seen st, d.map (·.1.lines.length)) :: go way es hw st
  else [(.refused, none)]

/-! ## Names that outlive the search -/

/-- `a + b ≥ 5` and `a + b ≤ 0`, the first one times two. -/
def sums : List Row := [([-2, -2], 10), ([1, 1], 0)]

/-- The first row gets weaker, `a + b ≥ 4`. Then it is `2a + b ≥ 8`, times three. Then it is as before. -/
def there : List (Bool × Edit) := [(true, .put 0 ([-2, -2], 8)), (true, .put 0 ([-6, -3], 24)), (true, .put 0 ([-2, -2], 8))]

/-- **Step M151's lost derivation comes back**, at the third moment. In both ways it has four lines: the row divided by 3, twice that with `2b ≥ 0` added (`4a + 4b ≥ 16`), half of that, which is the old row, and the sum with the other row. -/
theorem back : along .kept 2 [1] sums true there = [(.proof [0, 1], some 1), (.proof [0, 1], some 1), (.proof [0, 1], some 4), (.proof [0, 1], some 1)] ∧
    along .rebuilt 2 [1] sums true there = [(.names [0, 1], some 1), (.names [0, 1], some 1), (.names [0, 1], some 4), (.names [0, 1], some 1)] := by decide +kernel

/-- **A new search shows nothing there.** The search on the old rows does. -/
theorem old_rows : shows (run 100 2 [1] [([-6, -3], 24), ([1, 1], 0)]) = false ∧ shows (run 100 2 [1] [([-2, -2], 8), ([1, 1], 0)]) = true := by decide +kernel

/-- **Nobody has asked before.** The names are enough. -/
theorem first_question : along .kept 2 [1] sums false [(false, .put 0 ([-2, -2], 8)), (false, .put 0 ([-2, -2], 10)), (true, .put 0 ([-6, -3], 30))] =
    [(.names [0, 1], none), (.names [0, 1], none), (.names [0, 1], none), (.proof [0, 1], some 4)] := by decide +kernel

/-! ## Beside a condition on remainders -/

/-- `2b + 2c ≤ 1`, `a + 2b ≥ 2` and `2a + 2b ≤ 2c + 1`, from step M142's tests. -/
def uneven : List Row := [([0, 2, 2], -1), ([-1, -2, 0], 2), ([2, 2, -2], -1)]

/-- **Step M142 has no derivation for these rows**, though the search shows that there is no solution. Now there is one. -/
theorem beside_one : (ofOutcome (run 100 3 [1, 2] uneven)).isNone = true ∧ along .kept 3 [1, 2] uneven true [] = [(.proof [2, 0, 1], some 5)] ∧
    along .rebuilt 3 [1, 2] uneven true [] = [(.names [0, 1, 2], some 5)] := by decide +kernel

/-! ## Other rows that serve -/

/-- `a + 5 ≤ b`, `2b ≤ 5c`, `3b ≤ 2a + 2c` and `c ≤ 4`. -/
def system : List Row := [([1, -1, 0], 5), ([0, 2, -5], 0), ([-2, 3, -2], 0), ([0, 0, 1], -4)]

/-- **Rows with other numbers that say as much**: the first times two and with `c`, and the last one times three and with `a`. The second row isn't named, and goes. -/
theorem recast : along .kept 3 [1, 2] system true [(true, .put 0 ([2, -2, 1], 10)), (true, .put 3 ([1, 0, 3], -12)), (true, .drop 1)] = [(.proof [0, 2, 3], some 2), (.proof [0, 2, 3], some 4),
    (.proof [0, 2, 3], some 6), (.proof [0, 1, 2], some 6)] := by decide +kernel

/-- **A kept derivation knows more than the names.** The row `a + b ≥ 5` is written as `6a + 3b ≥ 24`, and then the other one gets weaker, `a + b ≤ 1`. The derivation still holds. The names go, because the weaker row doesn't say as much as the old one, and a new search shows nothing. -/
theorem mixed_rows : along .kept 2 [1] sums true [(true, .put 0 ([-2, -2], 8)), (true, .put 0 ([-6, -3], 24)), (true, .put 1 ([1, 1], -1))] =
      [(.proof [0, 1], some 1), (.proof [0, 1], some 1), (.proof [0, 1], some 4), (.proof [0, 1], some 4)] ∧
    along .rebuilt 2 [1] sums true [(true, .put 0 ([-2, -2], 8)), (true, .put 0 ([-6, -3], 24)), (true, .put 1 ([1, 1], -1))] =
      [(.names [0, 1], some 1), (.names [0, 1], some 1), (.names [0, 1], some 4), (.quiet, none)] := by decide +kernel

/-- **A row that can't hold needs no other**, and no line. -/
theorem alone : along .kept 2 [1] sums true [(true, .put 1 ([1, 1], 3))] = [(.proof [0, 1], some 1), (.proof [0, 1], some 0)] := by decide +kernel

/-! ## What is refused -/

/-- **The old derivation isn't one for the new rows.** Step M23's check refuses it, so the lines that make the old row are needed. -/
theorem old_refused : (check 2 (consOf [([-6, -3], 24), ([1, 1], 0)]) ⟨[⟨.sum [(1, .row 0), (2, .row 1)], ([0, 0], 8)⟩], .line 0⟩).isSome = true ∧
    check 2 (consOf [([-2, -2], 8), ([1, 1], 0)]) ⟨[⟨.sum [(1, .row 0), (2, .row 1)], ([0, 0], 8)⟩], .line 0⟩ = none := by decide +kernel

/-- **Too weak, or a named row that goes: nothing stays**, and a new run finds a solution. -/
theorem lost : along .kept 2 [1] sums true [(true, .put 0 ([-2, -2], 0))] = [(.proof [0, 1], some 1), (.quiet, none)] ∧
    along .kept 2 [1] sums true [(true, .drop 1)] = [(.proof [0, 1], some 1), (.quiet, none)] ∧
    along .rebuilt 2 [1] sums true [(true, .drop 1)] = [(.names [0, 1], some 1), (.quiet, none)] := by decide +kernel

/-- **A row about another number of unknowns doesn't get in.** -/
theorem narrow : along .kept 2 [1] sums true [(true, .add ([1], 0))] = [(.proof [0, 1], some 1), (.refused, none)] := by decide +kernel

/-! ## A client on the original term -/

/-- `6a + 3b ≥ 24` and `a + b ≤ 0`. -/
def request : M21Client.Guards := [([-6, -3], 24), ([1, 1], 0)]

/-- The derivation after the two edits. -/
def shown : Option (M114Keep.Good 2 request) :=
  (turn .kept true (.put 0 ([-6, -3], 24)) (by decide +kernel) (turn .kept false (.put 0 ([-2, -2], 8)) (by decide +kernel) (start .kept false 100 2 [1] sums (by decide +kernel)).1).1).2

/-- **The term has no value, by step M23's check of that derivation alone.** The search on these rows doesn't find it with this order. -/
theorem client : AbsRules.Excl .nil (M21Client.query 2 request) := by
  have h : ∃ d, shown = some d := Option.isSome_iff_exists.mp (by decide +kernel)
  obtain ⟨d, -⟩ := h
  refine M89Stop.excl_of_rows ?_
  rw [show (LeastPoint.system (SumFibre.numIx .nil) 0 (M21Client.query 2 request)).1 = 2 by decide +kernel,
    show rowsOf (LeastPoint.system (SumFibre.numIx .nil) 0 (M21Client.query 2 request)).2 = request by decide +kernel]
  exact fun _ _ hz => M23Round.check_sound d.2 (M29Range.consOf_holds.mpr hz)

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M160Replay.always' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M160Replay.always

/-- info: 'Cleap.Bridge.M160Replay.evidence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M160Replay.evidence

/-- info: 'Cleap.Bridge.M160Replay.State.excl_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M160Replay.State.excl_term

/-- info: 'Cleap.Bridge.M160Replay.State.finds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M160Replay.State.finds

/-- info: 'Cleap.Bridge.M160Fewer.named_show' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M160Fewer.named_show

/-- info: 'Cleap.Tests.M160Tests.client' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms client

end Cleap.Tests.M160Tests
