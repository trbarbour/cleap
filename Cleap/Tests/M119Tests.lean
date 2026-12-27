import Cleap.Bridge.M42Tests
import Cleap.Bridge.M119Retry
import Cleap.Bridge.M89Stop

/-!
# Cleap.Tests.M119Tests: which divisions stay done after a deletion (step M119)

doc/TASK-LEAN-AFTER-976.md M119; doc/reports/REPORT-M119.md. A row `(cs, k)` says `cs · x + k ≤ 0`, here for the unknowns `a` and `b`. Guards are counted from 0. The kernel runs the
search here.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round (Row Line Src check firstWrong divide)
open Cleap.Bridge.M30Bound (Stop implied)
open Cleap.Bridge.M46Allow (cut)
open Cleap.Bridge.M51Retire hiding rounds
open Cleap.Bridge.M119Retry
open Cleap.Bridge

namespace Cleap.Tests.M119Tests

def con (r : Row) : Con := ⟨0, r.1, r.2⟩

/-- `2a ≤ 2b + 1`. Divided by 2 it is `a ≤ b`. -/
def up : Row := ([2, -2], -1)
/-- `2b + 1 ≤ 2a`. Divided by 2 it is `b + 1 ≤ a`. -/
def down : Row := ([-2, 2], 1)
/-- `a ≤ b`. -/
def half : Row := ([1, -1], 0)

/-- What a table says: rows, and for each the divisors with the row that makes the division superfluous. -/
def shown (t : Table) : List (Row × List (Nat × Row)) := t.map fun g => (g.row, g.tried.map fun a => (a.divisor, a.by_))

/-- All divisions of the active facts once. -/
def once (gs : List Con) (st : State) (t : Table) (rule : Rule := .exact) (lim : Limits := {}) : Work := divideAll rule lim 2 gs (st.facts.map Fact.pair) ⟨st, t, 0, 0, 0⟩

/-- The rows of the active facts. -/
def rows (st : State) : List Row := st.facts.map (·.row)

/-! ## What the table holds -/

/-- `2a ≤ 2b + 1` twice. -/
def twice : List Con := [con up, con up]

def first_ : Work := once twice (initial twice) []

/-- **The second copy is not divided**: the table goes by what a fact says. -/
theorem copies : shown first_.table = [(up, [(2, half)])] ∧ (first_.looked, first_.skipped) = (1, 1) ∧ rows first_.st = [up, up, half] := by decide +kernel

/-- **A second pass looks at nothing**, and changes nothing. -/
theorem again : (once twice first_.st first_.table).looked = 0 ∧ (once twice first_.st first_.table).st = first_.st := by decide +kernel

/-! ## The divided fact goes, or the one that came out -/

/-- **Without the divided facts the attempt stands.** -/
theorem premise_gone : rows (leave 0 (leave 0 first_.st)) = [half] ∧ shown (settle .named (leave 0 (leave 0 first_.st)).facts first_.table) = [(up, [(2, half)])] := by
  decide +kernel

/-- **Without the row that came out it falls**, by both rules. -/
theorem result_gone : rows (leave 2 first_.st) = [up, up] ∧ shown (settle .named (leave 2 first_.st).facts first_.table) = [(up, [])] ∧
    shown (settle .exact (leave 2 first_.st).facts first_.table) = [(up, [])] := by decide +kernel

/-- **The table as it was would now be wrong**: it leaves the division out, and `a ≤ b` doesn't come back. With the settled one it does. -/
theorem stale : rows (once twice (leave 2 first_.st) first_.table).st = [up, up] ∧
    rows (once twice (leave 2 first_.st) (settle .exact (leave 2 first_.st).facts first_.table)).st = [up, up, half] := by decide +kernel

/-- `2a ≤ 2b + 1`, `a ≤ b` and `a + 1 ≤ b`. -/
def covered : List Con := [con up, con half, con ([1, -1], 1)]

def covering : Work := once covered (initial covered) []

/-- **Another fact says as much**: `a ≤ b` was noted and goes, and `a + 1 ≤ b` is there. Only the exact rule sees it. -/
theorem rules_differ :
    shown covering.table = [(([1, -1], 1), []), (half, []), (up, [(2, half)])] ∧
    shown (settle .named (leave 1 covering.st).facts covering.table) = [(([1, -1], 1), []), (half, []), (up, [])] ∧
    shown (settle .exact (leave 1 covering.st).facts covering.table) = shown covering.table ∧ shown (settle .clear (leave 1 covering.st).facts covering.table) = [] :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## Dominance and eviction -/

/-- `2a ≤ 2b + 1` and `3a + 1 ≤ 3b`, which gives `a + 1 ≤ b`. -/
def stronger : List Con := [con up, con ([3, -3], 1)]
def pushed : Work := once stronger (initial stronger) []

/-- **Dominance hurts no attempt.** `a + 1 ≤ b` pushes out `a ≤ b`, which came from the first guard. The attempt stands by the new row, though the noted one is gone. -/
theorem dominance : rows pushed.st = [up, ([3, -3], 1), ([1, -1], 1)] ∧
    shown pushed.table = [(([3, -3], 1), [(3, ([1, -1], 1)), (2, ([1, -2], 1))]), (up, [(2, half)])] ∧ pushed.lost = 0 ∧ (settle .exact pushed.st.facts pushed.table).size = pushed.table.size := by decide +kernel

/-- `4a ≤ 4b + 3` and `3a + 5b ≤ 8`. -/
def four : List Con := [con ([4, -4], -3), con ([3, 5], -8)]
def crowded : Work := once four (initial four) [] .exact { facts := 3, dominance := false }

/-- **An eviction can take what makes a division superfluous.** With room for one fact more than the guards each new one takes the place of the last, and attempts fall. -/
theorem eviction : crowded.st.evicted = 4 ∧ rows crowded.st = [([4, -4], -3), ([3, 5], -8), ([0, 1], -1)] ∧ crowded.lost = 5 ∧ 
    shown crowded.table = [(([3, 5], -8), [(5, ([0, 1], -1)), (4, ([1, 1], -2))]), (([4, -4], -3), [])] := by decide +kernel

/-- No room, and nothing is noted: the division is looked at again next time. -/
theorem no_room : shown (once [con up] (initial [con up]) [] .exact { facts := 1, evict := false }).table = [(up, [])] ∧
    (once [con up] (initial [con up]) [] .exact { facts := 1, evict := false }).st.full = true := by decide +kernel

/-! ## The place of a guard is used again -/

/-- `2a ≤ 2b + 1`, and `2b ≤ 5`. -/
def before : List Con := [con up, con ([0, 2], -5)]
/-- The first is replaced by `2b + 1 ≤ 2a`. -/
def replace : Edit := .put 0 (con down)

def done : Work := once before (initial before) []
def after : State := edited replace 2 before done.st

/-- The guard at place 0 was divided by 2, and what came out went with it. The other one keeps its line, which has another number now. -/
theorem replaced : rows done.st = [up, ([0, 2], -5), half, ([0, 1], -2)] ∧ rows after = [([0, 2], -5), ([0, 1], -2), down] ∧
    after.lines.map (·.says) = [([0, 1], -2)] ∧ after.facts.map (·.src) = [.row 1, .line 0, .row 0] := by decide +kernel

/-- **A table under places would be wrong**: "place 0 was divided by 2" is said of `2a ≤ 2b + 1`. For the guard that is there now the division gives a new fact, `b + 1 ≤ a`. -/
theorem place_reused : (after.add {} 2 (replace.on before) (cut (.row 0) down 2).1 fun _ => 2) ≠ after ∧ after.facts.any (fun f => implied (divide 2 down) f.row) = false ∧
    rows (once (replace.on before) after (settle .exact after.facts done.table)).st = [([0, 2], -5), ([0, 1], -2), down, ([-1, 1], 1)] := by decide +kernel

/-- **What is left of the table**: the division of `2b ≤ 5`. It is the only one that isn't made again. -/
theorem kept : shown (settle .exact after.facts done.table) = [(([0, 2], -5), [(2, ([0, 1], -2))]), (up, [])] ∧
    (let w := once (replace.on before) after (settle .exact after.facts done.table); (w.looked, w.skipped)) = (1, 1) := by decide +kernel

/-! ## The archive -/

/-- `a + b ≤ 3` and `2a ≤ 2b + 1`, their sum `3a ≤ b + 4`, and what comes from it. -/
def archive : List Line := [⟨.div 2 (.row 1), half⟩, ⟨.sum [(1, .row 0), (1, .row 1)], ([3, -1], -4)⟩, ⟨.sum [(1, .line 1), (1, .line 0)], ([4, -2], -4)⟩, ⟨.div 2 (.line 2), ([2, -1], -2)⟩,
  ⟨.sum [(2, .line 0)], ([2, -2], 0)⟩]
def sums : List Con := [con ([1, 1], -3), con up]

theorem archive_ok : firstWrong 2 sums archive 0 archive = none := by decide +kernel

/-- **Without the first guard the lines that use it go**, also by way of others, and the two that don't are kept. -/
theorem replayed : replay (.drop 0) 2 ((Edit.drop 0).on sums) archive [] [] = ([⟨.div 2 (.row 0), half⟩, ⟨.sum [(2, .line 0)], ([2, -2], 0)⟩], [some (.line 0), none, none, none, some (.line 1)]) ∧
    replay (.drop 1) 2 ((Edit.drop 1).on sums) archive [] [] = ([], [none, none, none, none, none]) := by decide +kernel

/-- A guard that a fact had pushed out comes back when that fact goes. -/
theorem guard_back :
    let gs := [con ([1, 0], -1), con ([2, 0], -1)]
    let w := once gs (initial gs) []
    rows w.st = [([2, 0], -1), ([1, 0], 0)] ∧ rows (edited (.drop 1) 2 gs w.st) = [([1, 0], -1)] := by decide +kernel

/-! ## A client on the original term -/

/-- `2a ≤ 2b + 1`, `2b + 1 ≤ 2a + 4`, `a ≤ 9`: there is a result. -/
def start_ : Guards := [up, ([-2, 2], -3), ([1, 0], -9)]
/-- Then the second becomes `2b + 1 ≤ 2a`. Only fractions fit. -/
def tighter : Edit := .put 1 (con down)

/-- The search goes on after the edit, with the attempts that stand. -/
def resumed : M119Retry.Done 2 (tighter.on (start_.map con)) :=
  let w := once (start_.map con) (initial (start_.map con)) []
  resume .exact {} 2 (start_.map con) tighter w.st w.table 2000

theorem resumed_excludes : resumed.done.found.excludes = true := by decide +kernel

/-- **The edited term has no total value.** -/
theorem client : Cleap.Bridge.AbsRules.Excl .nil (query 2 [up, down, ([1, 0], -9)]) := M89Stop.excl_of_rows fun z _ hz =>
  Found.unsolvable resumed_excludes z fun c hc => by
    rw [show M25Box.rowsOf (system (numIx .nil) 0 (query 2 [up, down, ([1, 0], -9)])).2 = [up, down, ([1, 0], -9)] by decide +kernel] at hz
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (show c ∈ [up, down, ([1, 0], -9)].map con from hc)
    exact decide_eq_true (hz r hr)

end Cleap.Tests.M119Tests

/-- info: 'Cleap.Bridge.M119Retry.cut_gives' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M119Retry.cut_gives

/-- info: 'Cleap.Bridge.M119Retry.stands_premise' does not depend on any axioms -/
#guard_msgs in
#print axioms Cleap.Bridge.M119Retry.stands_premise

/-- info: 'Cleap.Bridge.M119Retry.stands_without' does not depend on any axioms -/
#guard_msgs in
#print axioms Cleap.Bridge.M119Retry.stands_without

/-- info: 'Cleap.Bridge.M119Retry.stands_over' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M119Retry.stands_over

/-- info: 'Cleap.Bridge.M119Retry.settle_stands' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M119Retry.settle_stands

/-- info: 'Cleap.Bridge.M119Retry.exact_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M119Retry.exact_iff

/-- info: 'Cleap.Bridge.M119Retry.divideAll_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M119Retry.divideAll_spec

/-- info: 'Cleap.Bridge.M119Retry.rounds_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M119Retry.rounds_same

/-- info: 'Cleap.Bridge.M119Retry.replay_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M119Retry.replay_ok

/-- info: 'Cleap.Bridge.M119Retry.replay_lost' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M119Retry.replay_lost

/-- info: 'Cleap.Bridge.M119Retry.edit_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M119Retry.edit_good

/-- info: 'Cleap.Bridge.M119Retry.resume_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M119Retry.resume_same

/-- info: 'Cleap.Bridge.M119Retry.leave_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M119Retry.leave_same

/-- info: 'Cleap.Tests.M119Tests.client' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Tests.M119Tests.client
