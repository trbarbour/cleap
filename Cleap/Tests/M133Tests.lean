import Cleap.Bridge.M42Tests
import Cleap.Bridge.M133First
import Cleap.Bridge.M89Stop

/-!
# Cleap.Tests.M133Tests: is a divided row new, asked before or after its line of the archive is made (step M133)

doc/TASK-LEAN-AFTER-1017.md M133; doc/reports/REPORT-M133.md. A row `(cs, k)` says `cs · x + k ≤ 0`, here for the unknowns `a` and `b`. Guards are counted from 0. The kernel runs the
search here.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round (Row Line Src divide)
open Cleap.Bridge.M30Bound (implied)
open Cleap.Bridge.M46Allow (cut largest)
open Cleap.Bridge.M51Retire hiding rounds
open Cleap.Bridge.M119Retry (Edit edited leave)
open Cleap.Bridge.M133First
open Cleap.Bridge

namespace Cleap.Tests.M133Tests

def con (r : Row) : Con := ⟨0, r.1, r.2⟩

/-- `2a ≤ 2b + 1`. Divided by 2 it is `a ≤ b`. -/
def up : Row := ([2, -2], -1)
/-- `2b + 1 ≤ 2a`. Divided by 2 it is `b + 1 ≤ a`. -/
def down : Row := ([-2, 2], 1)
/-- `a ≤ b`. -/
def half : Row := ([1, -1], 0)

def rows (st : State) : List Row := st.facts.map (·.row)

/-- All divisions of the active facts once. -/
def once (o : Order) (gs : List Con) (lim : Limits := {}) (st : State := initial gs) : State := pass o lim 2 gs (st.facts.map Fact.pair) st

/-- How many divisions a round has. -/
def size (facts : List (Src × Row)) : Nat := (facts.map fun f => largest f.2 - 1).sum

/-- The lines that are made for one division: those of the archive again, and the new ones. -/
def made (gs : List Con) (st : State) (s : Src) (r : Row) (d : Nat) : Option Nat := (propose 2 gs st.lines (cut s r d).1 fun _ => d).map (·.1.length)

/-! ## One division -/

/-- **A row that isn't new.** After one round the archive has a line for `a ≤ b`. Dividing the guard again makes two lines, the old one and the same once more, and throws them away. `look`
makes none. -/
theorem again : rows (once .line [con up]) = [up, half] ∧ (once .line [con up]).lines.length = 1 ∧ made [con up] (once .line [con up]) (.row 0) up 2 = some 2 ∧
    old (once .line [con up]) (divide 2 up) = true ∧ (∀ o : Order, divideBy o {} 2 [con up] (.row 0) up 2 (once .line [con up]) = once .line [con up]) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, fun o => ?_⟩
  cases o <;> decide +kernel

/-- `3a ≤ 2b + 1` has to be rounded before it is divided by 2. That takes two lines. -/
theorem rounded : made [con ([3, -2], -1)] (initial [con ([3, -2], -1)]) (.row 0) ([3, -2], -1) 2 = some 2 := by decide +kernel

/-- **A new row** is made in each order, and nothing is saved. -/
theorem fresh : ∀ o : Order, divideBy o {} 2 [con up] (.row 0) up 2 (initial [con up]) = once .line [con up] := by intro o; cases o <;> decide +kernel

/-! ## Rounds without divisions, and with many for nothing -/

/-- `a ≤ b` and `b ≤ 3`: every coefficient is 1 or 0. -/
def units : List Con := [con half, con ([0, 1], -3)]

/-- **Nothing to divide, nothing to save.** -/
theorem no_division : size ((initial units).facts.map Fact.pair) = 0 ∧ ∀ o : Order, once o units = initial units := by
  refine ⟨by decide +kernel, fun o => ?_⟩; cases o <;> decide +kernel

/-- `12a + 12b ≤ 0` says as much as each of its divided rows. -/
def dozen : List Con := [con ([12, 12], 0)]

/-- **Eleven divisions for nothing**, in each order with the same end. -/
theorem all_vain : size ((initial dozen).facts.map Fact.pair) = 11 ∧ ∀ o : Order, once o dozen = initial dozen := by
  refine ⟨by decide +kernel, fun o => ?_⟩; cases o <;> decide +kernel

/-! ## The limits -/

/-- `4a ≤ 4b + 3` and `3a + 5b ≤ 8`. -/
def four : List Con := [con ([4, -4], -3), con ([3, 5], -8)]

/-- **With evictions** the same facts go, and the counters are the same. -/
theorem eviction : (once .line four { facts := 3, dominance := false }).evicted = 4 ∧
    ∀ o : Order, once o four { facts := 3, dominance := false } = once .line four { facts := 3, dominance := false } := by
  refine ⟨by decide +kernel, fun o => ?_⟩; cases o <;> decide +kernel

/-- **No room**, and that is noted in each order. A row that isn't new needs no room, and nothing is noted for it. -/
theorem no_room : (once .line four { facts := 2, evict := false }).full = true ∧ (once .line dozen { facts := 1, evict := false }).full = false ∧
    ∀ o : Order, once o four { facts := 2, evict := false } = once .line four { facts := 2, evict := false } ∧
      once o dozen { facts := 1, evict := false } = initial dozen := by
  refine ⟨by decide +kernel, by decide +kernel, fun o => ?_⟩; cases o <;> decide +kernel

/-- **The limit of the archive** counts the lines that are kept, not the ones thrown away: with no room for a line `spent` is noted for a new row only. -/
theorem no_archive : (once .line four { archive := 0 }).spent = true ∧ (once .line dozen { archive := 0 }).spent = false ∧
    ∀ o : Order, once o four { archive := 0 } = once .line four { archive := 0 } ∧ once o dozen { archive := 0 } = initial dozen := by
  refine ⟨by decide +kernel, by decide +kernel, fun o => ?_⟩; cases o <;> decide +kernel

/-! ## What would be wrong -/

/-- **A wrong use**: the question is asked of the facts at the start of the round. -/
def early (gs : List Con) : List (Src × Row × Nat) → State → State
  | [], st => st
  | (s, r, d) :: more, st => early gs more (if old (initial gs) (divide d r) then st else match propose 2 gs st.lines (cut s r d).1 fun _ => d with
    | none => st
    | some (lines, s', q) => place {} st lines s' q)

/-- **What came in the same round has to be seen.** `2a ≤ 2b + 1` twice gives `a ≤ b` once. With the facts from the start it has two lines, and the second pushes out the first. -/
theorem start_facts : (once .look [con up, con up]).lines.length = 1 ∧ (early [con up, con up] [(.row 0, up, 2), (.row 1, up, 2)] (initial [con up, con up])).lines.length = 2 := by
  decide +kernel

/-- **The fact has to be the one in the archive** (`Saved` in `divideBy_same`). Here guard 0 is `2a ≤ 2b + 1`, and the division is asked for with the row of another guard. `line` goes by
the guard and `look` by the row. -/
theorem other_row :
    let r : Row := ([0, 12], 0)
    let st := initial [con up, con r]
    old st (divide 2 r) = true ∧ divideBy .look {} 2 [con up, con r] (.row 0) r 2 st = st ∧ rows (divideBy .line {} 2 [con up, con r] (.row 0) r 2 st) = [up, r, half] := by decide +kernel

/-! ## After an edit -/

/-- `2a ≤ 2b + 1`, and `2b ≤ 5`. -/
def before : List Con := [con up, con ([0, 2], -5)]
/-- The first is replaced by `2b + 1 ≤ 2a`. -/
def replace : Edit := .put 0 (con down)
def after : State := edited replace 2 before (once .line before)

/-- **From the edited state** the division of `2b ≤ 5` is for nothing, since its line was kept, and the one of the new guard isn't. -/
theorem replaced : rows after = [([0, 2], -5), ([0, 1], -2), down] ∧ after.lines.length = 1 ∧ old after (divide 2 ([0, 2], -5)) = true ∧ old after (divide 2 down) = false ∧
    ∀ o : Order, rows (once o (replace.on before) {} after) = [([0, 2], -5), ([0, 1], -2), down, ([-1, 1], 1)] := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, fun o => ?_⟩; cases o <;> decide +kernel

/-! ## A client on the original term -/

/-- `2a ≤ 2b + 1`, `2b + 1 ≤ 2a + 4`, `a ≤ 9`: there is a result. -/
def start_ : Guards := [up, ([-2, 2], -3), ([1, 0], -9)]
/-- Then the second becomes `2b + 1 ≤ 2a`. Only fractions fit. -/
def tighter : Edit := .put 1 (con down)

/-- The search goes on after the edit, and looks first. -/
def resumed : M133First.Done 2 (tighter.on (start_.map con)) := rounds .look {} 2 _ 8 2000 [] (edited tighter 2 (start_.map con) (once .look (start_.map con)))

theorem resumed_excludes : resumed.done.found.excludes = true := by decide +kernel

/-- **The edited term has no total value.** -/
theorem client : Cleap.Bridge.AbsRules.Excl .nil (query 2 [up, down, ([1, 0], -9)]) := M89Stop.excl_of_rows fun z _ hz =>
  Found.unsolvable resumed_excludes z fun c hc => by
    rw [show M25Box.rowsOf (system (numIx .nil) 0 (query 2 [up, down, ([1, 0], -9)])).2 = [up, down, ([1, 0], -9)] by decide +kernel] at hz
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (show c ∈ [up, down, ([1, 0], -9)].map con from hc)
    exact decide_eq_true (hz r hr)

end Cleap.Tests.M133Tests

/-- info: 'Cleap.Bridge.M133First.divideBy_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M133First.divideBy_same

/-- info: 'Cleap.Bridge.M133First.vain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M133First.vain

/-- info: 'Cleap.Bridge.M133First.pass_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M133First.pass_spec

/-- info: 'Cleap.Bridge.M133First.rounds_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M133First.rounds_same

/-- info: 'Cleap.Bridge.M133First.orders_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M133First.orders_same

/-- info: 'Cleap.Bridge.M133First.resume_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M133First.resume_same

/-- info: 'Cleap.Bridge.M133First.leave_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M133First.leave_same

/-- info: 'Cleap.Tests.M133Tests.client' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Tests.M133Tests.client
