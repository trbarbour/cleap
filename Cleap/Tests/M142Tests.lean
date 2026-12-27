import Cleap.Bridge.M142Edits
import Cleap.Bridge.M130Seed
import Cleap.Bridge.M42Tests

/-!
# Cleap.Tests.M142Tests: "no solution" through edits, with a derivation when someone asks (step M142)

doc/TASK-LEAN-AFTER-1033.md M142; doc/reports/REPORT-M142.md. A row `(cs, k)` says `cs · x + k ≤ 0`, here for the unknowns `a`, `b` and `c`. Rows are counted from 0. The kernel runs step M53,
all edits and all derivations here.
-/

open Cleap.Source (Tm)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round (Src Rule Line Derivation check)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range (consOf)
open Cleap.Bridge.M114Keep (Good)
open Cleap.Bridge.M125Lazy (Edit)
open Cleap.Bridge.M142Edits
open Cleap.Bridge

namespace Cleap.Tests.M142Tests

/-- What a test sees: what is known, and the places of the rows that the names and the derivation are about. -/
inductive Seen where
  | quiet
  | bare
  | names (ps : List Nat)
  | how (ps : List Nat)
  | both (ps qs : List Nat)
  deriving DecidableEq, Repr

variable {limit n : Nat} {order : List Nat} {rows : List Row}

def seen : State limit n order rows → Seen
  | .quiet _ => .quiet
  | .bare _ => .bare
  | .known (.names a) => .names a.places
  | .known (.how s) => .how s.places
  | .known (.both a s) => .both a.places s.places

/-- The state after each edit, and the lines of the derivation if there is one to show. An edit comes with whether someone asks. -/
def go (keep : Keep) : List (Bool × Edit) → {rows : List Row} → State limit n order rows → List (Seen × Option Nat)
  | [], _, _ => []
  | (w, e) :: es, _, st => let (st, d) := turn keep w e st; (seen st, d.map (·.1.lines.length)) :: go keep es st

/-- From the start, where nobody asks. -/
def along (keep : Keep) (rows : List Row) (es : List (Bool × Edit)) (limit : Nat := 100) : List (Seen × Option Nat) := go keep es (start keep false limit 3 [1, 2] rows).1

/-- `a + 5 ≤ b`. -/
def low : Row := ([1, -1, 0], 5)
/-- `2b ≤ 5c`, which the contradiction doesn't need. -/
def side : Row := ([0, 2, -5], 0)
/-- `3b ≤ 2a + 2c`. -/
def mid : Row := ([-2, 3, -2], 0)
/-- `c ≤ 4`. -/
def high : Row := ([0, 0, 1], -4)

/-- `3a + 15 ≤ 3b ≤ 2a + 2c ≤ 2a + 8`. -/
def system : List Row := [low, side, mid, high]

/-! ## The four edits of the same row -/

/-- **`a + 5 ≤ b` gets weaker, goes, comes back stronger at the end, and is itself again.** Someone asks after the first edit and after the last. The named rows are always the ones that are needed, and the
derivation has 2 lines: the sum, and its division. -/
theorem same_place : [Keep.fresh, .names, .how, .both].map (fun k => along k system [(true, .put 0 ([1, -1, 0], 4)), (false, .drop 0), (false, .add ([2, -2, 0], 11)), (true, .put 3 low)]) =
    [[(.bare, some 2), (.quiet, none), (.bare, none), (.bare, some 2)],
     [(.names [0, 2, 3], some 2), (.quiet, none), (.names [3, 1, 2], none), (.names [3, 1, 2], some 2)],
     [(.how [0, 2, 3], some 2), (.quiet, none), (.how [3, 1, 2], none), (.how [3, 1, 2], some 2)],
     [(.both [0, 2, 3] [0, 2, 3], some 2), (.quiet, none), (.names [3, 1, 2], none), (.both [3, 1, 2] [3, 1, 2], some 2)]] := by decide +kernel

/-- **A row that isn't needed can become another one and go**, and places move up. A multiple of a named row changes nothing for the names. -/
theorem unused : [Keep.fresh, .names, .how, .both].map (fun k => along k system [(true, .put 1 ([0, 2, -5], -9)), (false, .put 2 ([-4, 6, -4], 0)), (true, .drop 1)]) =
    [[(.bare, some 2), (.bare, none), (.bare, some 2)], [(.names [0, 2, 3], some 2), (.names [0, 2, 3], none), (.names [0, 1, 2], some 2)],
     [(.how [0, 2, 3], some 2), (.how [0, 2, 3], none), (.how [0, 1, 2], some 2)],
     [(.both [0, 2, 3] [0, 2, 3], some 2), (.names [0, 2, 3], none), (.both [0, 1, 2] [0, 1, 2], some 2)]] := by decide +kernel

/-- **Too weak.** With `a + 2 ≤ b` there is a solution. Nobody keeps a wrong "no solution", and there is nothing to show. -/
theorem too_weak : [Keep.fresh, .names, .how, .both].map (fun k => along k system [(true, .put 0 ([1, -1, 0], 2))]) = List.replicate 4 [(.quiet, none)] := by decide +kernel

/-! ## Where a new run stops -/

/-- Two rows more than step M53 may have on its way, if it may have five. Nobody needs them. -/
def more : List (Bool × Edit) := [(true, .add ([0, 1, -1], 0)), (true, .add ([1, 0, 1], -7))]

/-- **A weaker row: the derivation knows it, the names don't.** With 5 for the limit a new run stops, so without the derivation the answer is lost. -/
theorem weaker : [Keep.fresh, .names, .how, .both].map (fun k => (along k system (more ++ [(true, .put 0 ([1, -1, 0], 4))]) 5).drop 2) =
    [[(.quiet, none)], [(.quiet, none)], [(.how [0, 2, 3], some 2)], [(.how [0, 2, 3], some 2)]] := by decide +kernel

/-- **A row times two: the names know it, the derivation doesn't.** -/
theorem multiple : [Keep.fresh, .names, .how, .both].map (fun k => (along k system (more ++ [(true, .put 0 ([2, -2, 0], 10))]) 5).drop 2) =
    [[(.quiet, none)], [(.names [0, 2, 3], some 2)], [(.quiet, none)], [(.both [0, 2, 3] [0, 2, 3], some 2)]] := by decide +kernel

/-- **Nobody has asked before**: then `both` is no better than the names. -/
theorem not_asked : [Keep.fresh, .names, .how, .both].map (fun k => (along k system ((more.map fun e => (false, e.2)) ++ [(true, .put 0 ([1, -1, 0], 4))]) 5).drop 2) =
    [[(.quiet, none)], [(.quiet, none)], [(.how [0, 2, 3], some 2)], [(.quiet, none)]] := by decide +kernel

/-! ## No solution, and no derivation -/

/-- What is known, and the lines of the derivation if there is one, for all four ways, someone asking each time. -/
def all (n : Nat) (order : List Nat) (rows : List Row) (es : List (Bool × Edit)) : List (List (Seen × Option Nat)) :=
  [Keep.fresh, .names, .how, .both].map fun k => let (st, d) := start k true 100 n order rows; (seen st, d.map (·.1.lines.length)) :: go k es st

/-- `2b + 2c ≤ 1`, `a + 2b ≥ 2` and `2a + 2b ≤ 2c + 1`. -/
def uneven : List Row := [([0, 2, 2], -1), ([-1, -2, 0], 2), ([2, 2, -2], -1)]

/-- **The contradiction stands beside a condition on remainders**, also for the named rows alone. All rows are named. So there is nothing to replay, and every way says so. -/
theorem no_derivation : all 3 [1, 2] uneven [] = [[(.bare, none)], [(.names [2, 1, 0], none)], [(.names [2, 1, 0], none)], [(.names [2, 1, 0], none)]] := by decide +kernel

/-- `a + b ≥ 4` and `a + b ≤ 0`. Then the first row becomes `2a + b ≥ 8`. -/
def sums : List Row := [([-2, -2], 8), ([1, 1], 0)]

/-- **Only `b` is taken out, and `a ≥ 8` and `a ≤ 0` are left.** No row by itself says no, so step M53 finds nothing. The names stay, but no derivation comes from them any more. The derivation from before stays, because the new
row says more than the old one. -/
theorem names_only : all 2 [1] sums [(true, .put 0 ([-2, -1], 8))] =
    [[(.bare, some 1), (.quiet, none)], [(.names [0, 1], some 1), (.names [0, 1], none)], [(.how [0, 1], some 1), (.how [0, 1], some 1)],
     [(.both [0, 1] [0, 1], some 1), (.both [0, 1] [0, 1], some 1)]] := by decide +kernel

/-! ## Step M130's seeds -/

/-- The derivation that step M51's search finds with room for so many facts, if none is retired. -/
def searched (facts n : Nat) (rows : List Row) : Option (Short n rows) :=
  match (M51Retire.rounds { facts, dominance := false, evict := false } n (consOf rows) 8 2000 (M51Retire.initial (consOf rows))).found with
  | .replied (.excluded D ok) => some (.of D ok)
  | _ => none

/-- What is seen of it: the places, and the lines of the derivation for all rows. -/
def places {n : Nat} {rows : List Row} (s : Option (Short n rows)) : Option (List Nat × Nat) := s.map fun s => (s.places, s.shown.1.lines.length)

/-- `2a = 1`. -/
def half : List Row := [([-2], 1), ([2], -1)]

/-- **The seed `0 ≤ 0` costs step M51 the answer**, because it takes the last free place. The derivation that was found before is still one for the edited system. -/
theorem seed : places (searched 3 1 half) = some ([1, 0], 2) ∧ places (searched 3 1 (half ++ [([0], 0)])) = none ∧
    places ((searched 3 1 half).bind (·.turn (.add ([0], 0)))) = some ([1, 0], 2) := by decide +kernel

/-- `2b ≥ 1` and `2a = 1`. -/
def beside : List Row := [([0, -2], 1), ([-2, 0], 1), ([2, 0], -1)]

/-- **The seed `b ≥ 1` says something new**, about an unknown that has nothing to do with it. It is the same, and also when the first row goes afterwards. -/
theorem seed_beside : places (searched 4 2 beside) = some ([2, 1], 2) ∧ places (searched 4 2 (beside ++ [([0, -1], 1)])) = none ∧
    places (((searched 4 2 beside).bind (·.turn (.add ([0, -1], 1)))).bind (·.turn (.drop 0))) = some ([1, 0], 2) := by decide +kernel

/-- **Step M53 has no places that a seed could take.** It finds both again, with all unknowns in the order. With `a` left over it doesn't: `2a = 1` has no row by itself that can't hold. -/
theorem seed_again : [[0, 1], [1, 0], [1]].map (fun order => ((start .fresh true 100 2 order beside).1.gone, (start .fresh true 100 2 order (beside ++ [([0, -1], 1)])).1.gone)) =
    [(true, true), (true, true), (false, false)] := by decide +kernel

/-! ## What isn't accepted -/

/-- The derivation of `system`. -/
def why : Option (Short 3 system) := ofOutcome (M53Mixed.run 100 3 [1, 2] system)

/-- **The old derivation is refused where a named row is too weak**: its last row holds now, with every unknown 0 -/
theorem refused : (why.map fun s => check 3 (consOf (system.set 0 ([1, -1, 0], 2))) (M99Keep.replay 3 (consOf (system.set 0 ([1, -1, 0], 2))) (M99Keep.at_ s.places) s.kept.how)) =
    some (some (.last (.holds (-60)))) := by decide +kernel

/-- **When a named row goes, the derivation goes**, even if a copy is still there. A row that isn't named may go. -/
theorem copy_left : why.map (·.places) = some [0, 2, 3] ∧ (why.bind (·.turn (.drop 2))).isNone = true ∧ (why.bind (·.turn (.drop 1))).map (·.places) = some [0, 1, 2] := by decide +kernel

/-- **Without a contradiction there is no derivation.** -/
theorem nothing : (ofOutcome (M53Mixed.run 100 3 [1, 2] [low, side, mid])).isNone = true := by decide +kernel

/-! ## A client on the original term -/

/-- The system without the row that isn't needed, and with a weaker first row. -/
def request : Guards := [([1, -1, 0], 4), mid, high]

/-- What is known after the two edits. The derivation was made for `system`, and nothing has run since. -/
def after : State 100 3 [1, 2] request := (turn .how true (.put 0 ([1, -1, 0], 4)) (turn .how false (.drop 1) (start .how false 100 3 [1, 2] system).1).1).1

/-- **The term has no value**, by a derivation that was found for another one. -/
theorem client : AbsRules.Excl .nil (query 3 request) := M89Stop.excl_of_rows (by
  rw [show (LeastPoint.system (numIx .nil) 0 (query 3 request)).1 = 3 by decide +kernel, show rowsOf (LeastPoint.system (numIx .nil) 0 (query 3 request)).2 = request by decide +kernel]
  exact after.sound (by decide +kernel))

end Cleap.Tests.M142Tests

/-- info: 'Cleap.Bridge.M142Edits.Short.shown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M142Edits.Short.shown

/-- info: 'Cleap.Bridge.M142Edits.Short.excl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M142Edits.Short.excl

/-- info: 'Cleap.Bridge.M142Edits.Short.turn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M142Edits.Short.turn

/-- info: 'Cleap.Bridge.M142Edits.turn_other' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M142Edits.turn_other

/-- info: 'Cleap.Bridge.M142Edits.turn_level' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M142Edits.turn_level

/-- info: 'Cleap.Bridge.M142Edits.ofOutcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M142Edits.ofOutcome

/-- info: 'Cleap.Bridge.M142Edits.prove' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M142Edits.prove

/-- info: 'Cleap.Bridge.M142Edits.both_stays' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M142Edits.both_stays

/-- info: 'Cleap.Bridge.M142Edits.State.sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M142Edits.State.sound

/-- info: 'Cleap.Bridge.M142Edits.State.finds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M142Edits.State.finds

/-- info: 'Cleap.Bridge.M142Edits.fresh_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M142Edits.fresh_same

/-- info: 'Cleap.Bridge.M142Edits.turn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M142Edits.turn

/-- info: 'Cleap.Bridge.M142Edits.State.excl_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M142Edits.State.excl_term

/-- info: 'Cleap.Tests.M142Tests.client' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Tests.M142Tests.client
