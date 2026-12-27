import Cleap.Bridge.M151Names
import Cleap.Bridge.M42Tests

/-!
# Cleap.Tests.M151Tests: names read off a derivation through edits (step M151)

doc/TASK-LEAN-AFTER-1147.md M151; doc/reports/REPORT-M151.md. A row `(cs, k)` says `cs · x + k ≤ 0`. Rows are counted from 0. The kernel runs step M53, all edits and all derivations here.
-/

open Cleap.Source (Tm)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round (check)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range (consOf)
open Cleap.Bridge.M53Mixed (run)
open Cleap.Bridge.M114Keep (Good)
open Cleap.Bridge.M125Lazy (Edit shows)
open Cleap.Bridge.M142Edits (Keep Short ofOutcome)
open Cleap.Bridge.M151Names
open Cleap.Bridge

namespace Cleap.Tests.M151Tests

/-- What a test sees: what is known, and the places of the rows that the names and the derivation are about. -/
inductive Seen where
  | quiet
  | bare
  | outcome
  | names (ps : List Nat)
  | how (ps : List Nat)
  | both (ps qs : List Nat)
  deriving DecidableEq, Repr

variable {limit n : Nat} {order : List Nat} {rows : List Row}

def seen : State limit n order rows → Seen
  | .quiet _ => .quiet
  | .known (.outcome _) => .outcome
  | .known (.names a) => .names a.places
  | .known (.both a s) => .both a.places s.places

/-- The same for step M142's states. -/
def seen142 : M142Edits.State limit n order rows → Seen
  | .quiet _ => .quiet
  | .bare _ => .bare
  | .known (.names a) => .names a.places
  | .known (.how s) => .how s.places
  | .known (.both a s) => .both a.places s.places

def count (d : Option (Good n rows)) : Option Nat := d.map (·.1.lines.length)

/-- The state after each edit, and the lines of the derivation if there is one to show. An edit comes with whether someone asks. -/
def go (way : Way) : List (Bool × Edit) → {rows : List Row} → State limit n order rows → List (Seen × Option Nat)
  | [], _, _ => []
  | (w, e) :: es, _, st => let (st, d) := turn way w e st; (seen st, count d) :: go way es st

def go142 (keep : Keep) : List (Bool × Edit) → {rows : List Row} → M142Edits.State limit n order rows → List (Seen × Option Nat)
  | [], _, _ => []
  | (w, e) :: es, _, st => let (st, d) := M142Edits.turn keep w e st; (seen142 st, count d) :: go142 keep es st

/-- From the start on, where someone asks if `asked` says so. -/
def along (way : Way) (n : Nat) (order : List Nat) (rows : List Row) (asked : Bool) (es : List (Bool × Edit)) (limit : Nat := 100) : List (Seen × Option Nat) :=
  let (st, d) := start way asked limit n order rows; (seen st, count d) :: go way es st

/-- Step M142's `both`. -/
def before (n : Nat) (order : List Nat) (rows : List Row) (asked : Bool) (es : List (Bool × Edit)) (limit : Nat := 100) : List (Seen × Option Nat) :=
  let (st, d) := M142Edits.start .both asked limit n order rows; (seen142 st, count d) :: go142 .both es st

/-- Names at once, from step M109. -/
def early : Way := ⟨false, false⟩
def late : Way := ⟨true, false⟩
/-- Names at once, and from the derivation if there is one. -/
def shared : Way := ⟨false, true⟩

/-! ## Names that come back -/

/-- `a + b ≥ 5` and `a + b ≤ 0`, the first one times two. -/
def sums : List Row := [([-2, -2], 10), ([1, 1], 0)]

/-- The first row gets weaker, `a + b ≥ 4`. Then it is `2a + b ≥ 8`, times three. Then it is as before. -/
def there : List (Bool × Edit) := [(true, .put 0 ([-2, -2], 8)), (true, .put 0 ([-6, -3], 24)), (true, .put 0 ([-2, -2], 8))]

/-- **The smallest answer that step M142 loses this way.** The weaker row takes the names, and the next one the derivation. With the names read off the derivation, "no solution" stays, though there is
no derivation for it. When the row is itself again, there is one. -/
theorem lost : before 2 [1] sums true there = [(.both [0, 1] [0, 1], some 1), (.how [0, 1], some 1), (.quiet, none), (.both [0, 1] [0, 1], some 1)] ∧
    along early 2 [1] sums true there = [(.both [0, 1] [0, 1], some 1), (.both [0, 1] [0, 1], some 1), (.names [0, 1], none), (.both [0, 1] [0, 1], some 1)] := by decide +kernel

/-- **A new search finds nothing there**, neither on all rows nor on the named ones, which are all rows here. `b` is taken out, and `a ≥ 8` and `a ≤ 0` are left. -/
theorem search_fails : shows (run 100 2 [1] [([-6, -3], 24), ([1, 1], 0)]) = false ∧ (ofOutcome (run 100 2 [1] [([-6, -3], 24), ([1, 1], 0)])).isNone = true := by decide +kernel

/-- **It is true that there is no solution**: three times the second row and the first one can't both hold. -/
theorem still_none (z : List Nat) (hl : z.length = 2) : ¬ Holds [([-6, -3], 24), ([1, 1], 0)] z :=
  (turn early true (.put 0 ([-6, -3], 24)) (turn early true (.put 0 ([-2, -2], 8)) (start early true 100 2 [1] sums).1).1).1.sound (by decide +kernel) z hl

/-- **Too weak for both**: nothing is kept that isn't true. `a + b ≥ 0` and `a + b ≤ 0` have a solution. -/
theorem too_weak : along early 2 [1] sums true [(true, .put 0 ([-2, -2], 8)), (true, .put 0 ([-2, -2], 0))] =
    [(.both [0, 1] [0, 1], some 1), (.both [0, 1] [0, 1], some 1), (.quiet, none)] := by decide +kernel

/-- **When a named row goes, all goes**, also the names from the derivation. -/
theorem gone : along early 2 [1] sums true [(true, .put 0 ([-2, -2], 8)), (true, .drop 1)] = [(.both [0, 1] [0, 1], some 1), (.both [0, 1] [0, 1], some 1), (.quiet, none)] := by
  decide +kernel

/-- **If nobody asked before the weaker row, there is no derivation to read from**, and a new search finds the names. -/
theorem nobody_asked : along early 2 [1] sums false [(false, .put 0 ([-2, -2], 8)), (true, .put 0 ([-6, -3], 24))] =
    [(.names [0, 1], none), (.names [0, 1], none), (.names [0, 1], none)] := by decide +kernel

/-! ## Only stronger rows -/

/-- `a + 5 ≤ b`, `2b ≤ 5c`, `3b ≤ 2a + 2c` and `c ≤ 4`. -/
def system : List Row := [([1, -1, 0], 5), ([0, 2, -5], 0), ([-2, 3, -2], 0), ([0, 0, 1], -4)]

/-- Rows get stronger, one more comes, and one is written down times two. -/
def rising (asked : Bool) : List (Bool × Edit) := [(false, .put 0 ([1, -1, 0], 6)), (false, .add ([1, 0, 0], -3)), (false, .put 2 ([-4, 6, -4], 1)), (asked, .put 3 ([0, 0, 1], -3))]

/-- **The outcome is kept as long as nobody asks.** Then the names or the derivation come from it, about the rows of the moment. -/
theorem outcome_kept : along late 3 [1, 2] system false (rising false) = List.replicate 5 (.outcome, none) ∧
    (along late 3 [1, 2] system false (rising true)).getLast? = some (.both [0, 2, 3] [0, 2, 3], some 2) ∧
    along early 3 [1, 2] system false (rising false) = List.replicate 5 (.names [0, 2, 3], none) := by decide +kernel

/-- **A weaker row wants the names**, and here also takes them. -/
theorem outcome_weaker : along late 3 [1, 2] system false [(false, .put 1 ([0, 2, -5], -1)), (false, .put 0 ([1, -1, 0], 4))] =
    [(.outcome, none), (.names [0, 2, 3], none), (.outcome, none)] := by decide +kernel

/-! ## Names from the first derivation -/

/-- **With `shared` the names are the derivation's rows from the start.** Here they are the same ones as step M109's, and without a question nothing is shared. -/
theorem shared_names : along shared 3 [1, 2] system true [(false, .drop 1)] = [(.both [0, 2, 3] [0, 2, 3], some 2), (.both [0, 1, 2] [0, 1, 2], none)] ∧
    along shared 3 [1, 2] system false [] = [(.names [0, 2, 3], none)] := by decide +kernel

/-! ## What the derivation's rows are -/

/-- **The old row is named, not the new one**, so that the row may come back to where it was. Here the first row gets stronger and then falls back. -/
theorem old_rows : ((ofOutcome (run 100 2 [1] sums)).bind (·.turn (.put 0 ([-2, -2], 12)))).map (fun s => (names s).needed) = some [(0, ([-2, -2], 10)), (1, ([1, 1], 0))] := by decide +kernel

/-! ## A client on the original term -/

/-- `6a + 3b ≥ 24` and `a + b ≤ 0`. -/
def request : Guards := [([-6, -3], 24), ([1, 1], 0)]

/-- **The term has no value.** Step M53 doesn't find that with this order, and there is no derivation. It is known from a derivation about other rows. -/
theorem client : AbsRules.Excl .nil (query 2 request) := M89Stop.excl_of_rows (by
  rw [show (LeastPoint.system (numIx .nil) 0 (query 2 request)).1 = 2 by decide +kernel, show rowsOf (LeastPoint.system (numIx .nil) 0 (query 2 request)).2 = request by decide +kernel]
  exact still_none)

end Cleap.Tests.M151Tests

/-- info: 'Cleap.Bridge.M151Names.serves_tighter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M151Names.serves_tighter

/-- info: 'Cleap.Bridge.M151Names.names' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M151Names.names

/-- info: 'Cleap.Bridge.M151Names.names_places' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M151Names.names_places

/-- info: 'Cleap.Bridge.M151Names.names_stay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M151Names.names_stay

/-- info: 'Cleap.Bridge.M151Names.onto' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Cleap.Bridge.M151Names.onto

/-- info: 'Cleap.Bridge.M151Names.both_stays' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M151Names.both_stays

/-- info: 'Cleap.Bridge.M151Names.turn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M151Names.turn

/-- info: 'Cleap.Bridge.M151Names.State.sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M151Names.State.sound

/-- info: 'Cleap.Bridge.M151Names.State.finds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M151Names.State.finds

/-- info: 'Cleap.Bridge.M151Names.asks_nothing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M151Names.asks_nothing

/-- info: 'Cleap.Bridge.M151Names.turn_forced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M151Names.turn_forced

/-- info: 'Cleap.Bridge.M151Names.State.excl_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M151Names.State.excl_term

/-- info: 'Cleap.Tests.M151Tests.client' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Tests.M151Tests.client
