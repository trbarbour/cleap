import Cleap.Bridge.M169Rescue
import Cleap.Bridge.M42Tests

/-!
# Cleap.Tests.M169Tests: evidence that is worked out only where it would be lost (step M169)

doc/TASK-LEAN-AFTER-1258.md M169; doc/reports/REPORT-M169.md. A row `(cs, k)` says `cs · x + k ≤ 0`. Rows are counted from 0. The kernel runs step M53, all edits and all derivations here.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round (check Derivation)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range (consOf)
open Cleap.Bridge.M53Mixed (run)
open Cleap.Bridge.M125Lazy (Edit shows)
open Cleap.Bridge.M160Replay (Way Wide EditWide State start)
open Cleap.Bridge.M169Rescue
open Cleap.Bridge

namespace Cleap.Tests.M169Tests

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
def go (w : When) : List (Bool × Edit) → {rows : List Row} → Wide n rows → State limit n order rows → List (Seen × Option Nat)
  | [], _, _, _ => []
  | (asked, e) :: es, _, hw, st => if he : EditWide n e then
      let (st, d) := turn w asked e hw (hw.on he) st
      (seen st, d.map (·.1.lines.length)) :: go w es (hw.on he) st
    else [(.refused, none)]

/-- From the start on, where someone asks if `asked` says so. -/
def along (w : When) (n : Nat) (order : List Nat) (rows : List Row) (asked : Bool) (es : List (Bool × Edit)) (limit : Nat := 100) : List (Seen × Option Nat) :=
  if hw : Wide n rows then
    let (st, d) := start .kept asked limit n order rows hw
    (seen st, d.map (·.1.lines.length)) :: go w es hw st
  else [(.refused, none)]

/-! ## Names that go before anyone asks -/

/-- `a + b ≥ 5` and `a + b ≤ 0`, the first one times two. -/
def sums : List Row := [([-2, -2], 10), ([1, 1], 0)]

/-- The first row becomes `2a + b ≥ 10`, times three. The second one gets weaker, `a + b ≤ 1`. Nobody asks before that. -/
def weaker : List (Bool × Edit) := [(false, .put 0 ([-6, -3], 30)), (true, .put 1 ([1, 1], -1))]

/-- **Step M160 loses this contradiction**, because it had only names. Here a derivation is worked out from them, and it holds for the weaker row. -/
theorem names_go : along .never 2 [1] sums false weaker = [(.names [0, 1], none), (.names [0, 1], none), (.quiet, none)] ∧
    along .before 2 [1] sums false weaker = [(.names [0, 1], none), (.names [0, 1], none), (.proof [0, 1], some 4)] ∧
    along .after 2 [1] sums false weaker = [(.names [0, 1], none), (.names [0, 1], none), (.proof [0, 1], some 4)] := by decide +kernel

/-- **A new search shows nothing there.** -/
theorem search_fails : shows (run 100 2 [1] [([-6, -3], 30), ([1, 1], -1)]) = false := by decide +kernel

/-! ## A derivation that goes -/

/-- A generated stream, `held-52` of `recast`: three rows are written with other numbers, and then one gets weaker. -/
def written : List Row := [([0, -1, 0, 0, -2], 2), ([0, -3, 0, -2, 0], -2), ([0, 0, 1, 2, 1], 0), ([0, 1, -3, 0, 1], -5), ([0, -3, 0, 0, -3], -1), ([0, -1, -3, 0, -2], -9),
  ([0, 2, 0, 2, 0], 0), ([2, 0, 2, 0, -2], 2), ([3, 0, 0, -1, 2], -7)]

def rewrites : List (Bool × Edit) := [(true, .put 3 ([1, 1, -2, 1, 2], -5)), (true, .put 5 ([0, 0, -3, 1, -1], -9)), (true, .put 7 ([5, 0, 4, 0, -3], 5)), (true, .put 2 ([0, 0, 1, 2, 1], -1))]

/-- **Someone asks each time, and step M160 still loses the last one.** Here it is known. -/
theorem held : (along .never 5 [1, 2, 3, 4] written true rewrites 200).getLast? = some (.quiet, none) ∧
    (along .before 5 [1, 2, 3, 4] written true rewrites 200).getLast? = some (.proof [2, 7], some 4) := by decide +kernel

/-- The state after some edits, and what is made of it if the next one is `less` in place `i`: by the derivation about the old rows alone, and by the whole of `rescue`. -/
def sources (i : Nat) (less : Row) : List (Bool × Edit) → {rows : List Row} → Wide n rows → State limit n order rows → Option (Bool × Bool)
  | [], _, hw, st => if h : EditWide n (.put i less) then
      some (((anew limit order (support st) (support_ok st)).bind (·.renew i less (hw.on h))).isSome, (rescue st hw (.put i less) (hw.on h)).isSome) else none
  | (asked, e) :: es, _, hw, st => if h : EditWide n e then sources i less es (hw.on h) (turn .never asked e hw (hw.on h) st).1 else none

/-- **Here the old rows aren't enough**: a derivation about the same rows as they stood just before the edit is needed. -/
theorem second_source : sources 2 ([0, 0, 1, 2, 1], -1) (rewrites.take 3) (by decide +kernel) (start .kept true 200 5 [1, 2, 3, 4] written (by decide +kernel)).1 = some (false, true) := by decide +kernel

/-! ## What stays lost -/

/-- **A named row goes, or one gets too weak.** A new run finds a solution. -/
theorem gone : along .before 2 [1] sums false [(true, .drop 1)] = [(.names [0, 1], none), (.quiet, none)] ∧
    along .before 2 [1] sums true [(true, .drop 1)] = [(.proof [0, 1], some 1), (.quiet, none)] ∧
    along .before 2 [1] sums true [(true, .put 0 ([-2, -2], 0))] = [(.proof [0, 1], some 1), (.quiet, none)] := by decide +kernel

/-- **A row about another number of unknowns doesn't get in.** -/
theorem narrow : along .before 2 [1] sums true [(true, .put 1 ([1], 0))] = [(.proof [0, 1], some 1), (.refused, none)] := by decide +kernel

/-! ## No memory -/

/-- `2b + 2c ≤ 1`, `a + 2b ≥ 2` and `2a + 2b ≤ 2c + 1`, from step M142's tests. -/
def uneven : List Row := [([0, 2, 2], -1), ([-1, -2, 0], 2), ([2, 2, -2], -1)]

/-- **One run, and a derivation beside a condition on remainders**, where step M142 has none. -/
theorem one_run : (M142Edits.ofOutcome (run 100 3 [1, 2] uneven)).isNone = true ∧ (once true 100 3 [1, 2] uneven (by decide +kernel)).2.map (·.1.lines.length) = some 5 := by decide +kernel

/-- Rows with a solution have none, and nobody gets one without asking. -/
theorem one_run_none : (once true 100 2 [1] [([-2, -2], 10)] (by decide +kernel)).2.isNone = true ∧ (once false 100 2 [1] sums (by decide +kernel)).2.isNone = true := by decide +kernel

/-! ## A client on the original term -/

/-- `6a + 3b ≥ 30` and `a + b ≤ 1`. -/
def request : M21Client.Guards := [([-6, -3], 30), ([1, 1], -1)]

/-- The derivation after the two edits. Nobody has asked before. -/
def shown : Option (M114Keep.Good 2 request) :=
  (turn .before true (.put 1 ([1, 1], -1)) (by decide +kernel) (by decide +kernel)
    (turn .before false (.put 0 ([-6, -3], 30)) (by decide +kernel) (by decide +kernel) (start .kept false 100 2 [1] sums (by decide +kernel)).1).1).2

/-- **The term has no value, by step M23's check of that derivation alone.** The search on these rows doesn't find it with this order. -/
theorem client : AbsRules.Excl .nil (M21Client.query 2 request) := by
  have h : ∃ d, shown = some d := Option.isSome_iff_exists.mp (by decide +kernel)
  obtain ⟨d, -⟩ := h
  refine M89Stop.excl_of_rows ?_
  rw [show (LeastPoint.system (SumFibre.numIx .nil) 0 (M21Client.query 2 request)).1 = 2 by decide +kernel,
    show rowsOf (LeastPoint.system (SumFibre.numIx .nil) 0 (M21Client.query 2 request)).2 = request by decide +kernel]
  exact fun _ _ hz => M23Round.check_sound d.2 (M29Range.consOf_holds.mpr hz)

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M169Rescue.always' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M169Rescue.always

/-- info: 'Cleap.Bridge.M169Rescue.knows_more' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M169Rescue.knows_more

/-- info: 'Cleap.Bridge.M169Rescue.asks_nothing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M169Rescue.asks_nothing

/-- info: 'Cleap.Bridge.M169Rescue.anew_names' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M169Rescue.anew_names

/-- info: 'Cleap.Bridge.M169Rescue.once_always' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M169Rescue.once_always

/-- info: 'Cleap.Tests.M169Tests.client' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms client

end Cleap.Tests.M169Tests
