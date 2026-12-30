import Cleap.Bridge.LU3Client
import Cleap.Bridge.M148Client
import Cleap.Bridge.M2Client
import Cleap.Bridge.M7Client
import Cleap.Bridge.M13Client
import Cleap.Bridge.NegFind
import Cleap.Tests.M115Tests

/-!
# Cleap.Tests.M167ATests: `#logic_neg_find (changing := x)` (step M167A)

doc/trace/M167A.md; doc/reports/REPORT-M167A.md. The replies without a named input are in `Cleap.Tests.NegFindTests`, unchanged. `scripts/m167a` compares many replies with step M167's record.
-/

open Cleap.Bridge Cleap.Bridge.NegTable Cleap.Bridge.NegFind
open Cleap.Bridge.LU3Client Cleap.Bridge.M148Client Cleap.Bridge.M2Client Cleap.Bridge.M13Client

namespace Cleap.Tests.M167ATests

/-! ## The desk of step LU3, where Wednesday needs 10 hours -/

/--
info: no result at this input, since these can't hold together:
  guard 25: 6 ≤ aMon + bMon + cMon
  guard 26: 4 ≤ aTue + bTue + cTue
  guard 27: 10 ≤ aWed + bWed + cWed
  guard 28: 5 ≤ aThu + bThu + cThu
  guard 30: bMon + bTue + bWed + bThu ≤ 8
  guard 31: cMon + cTue + cWed + cThu ≤ 8
  guard 32: 3·aMon + 3·aTue + 3·aWed + 3·aThu + 2·bMon + 2·bTue + 2·bWed + 2·bThu + 2·cMon + 2·cTue + 2·cWed + 2·cThu ≤ 52
budget: exactly 7 more is enough (59)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := budget) ({ base with needWed := 10 } : Desk).plan

/-! ## Shifts of two hours that cost 5: 7 hours take four -/

/--
info: no result at this input, since these can't hold together:
  guard 1: 7 ≤ 2·s
  guard 2: 5·s ≤ 18
budget: exactly 2 more is enough (20)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := budget) shifts.replyAny (Request.any (shifts.input 7 18)) ⟨0, defaultSchedule, 2⟩

/--
info: no result at this input, since these can't hold together:
  guard 1: 7 ≤ 2·s
  guard 2: 5·s ≤ 18
need: exactly 1 less is enough (6)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := need) shifts.replyAny (Request.any (shifts.input 7 18)) ⟨0, defaultSchedule, 2⟩

/-! ## No number helps, and no change is needed -/

/--
info: no result at this input, since these can't hold together:
  guard 2: 2·a ≤ 2·b + 1
  guard 2: 2·b + 1 ≤ 2·a
lo: no number helps while the other inputs stay as they are
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := lo) M7Client.parity.replyAny (Request.any (M7Client.parity.input 0)) ⟨0, defaultSchedule, 2⟩

/--
info: has a result: 1, with y = 1
lo: no change is needed
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := lo) between.replyAny (Request.any (between.input 1 3)) full

/-! ## Numbers of any size cost nothing: today's, and the distance -/

/--
info: no result at this input, since these can't hold together:
  guard 1: 1000000000000000000000000000000 ≤ y
  guard 2: y ≤ 3
hi: exactly 999999999999999999999999999997 more is enough (1000000000000000000000000000000)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := hi) between.replyAny (Request.any (between.input (10 ^ 30) 3)) full

/-! ## A requested value, which is kept (step M188A), and where the amount isn't said -/

/--
info: this value is excluded, since these can't hold together:
  guard 2: y ≤ 3
  the requested value: 4 ≤ y
hi, for the result 4: exactly 1 more is enough (4)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := hi) between.reply at13v4 full

/--
info: asked the query's table, as `#logic_neg_show` does, since an input isn't defined:
unattainable: no valuation of the domain has this input
cuts of the round, beside the outcome: budget cut at stage 2
lo: how it has to change is only said where the fast search answers
-/
#guard_msgs in
#logic_neg_find (changing := lo) Cleap.Tests.M115Tests.spare.replyAny (Request.any (.cons (.ofNat (10 ^ 30)) (.cons (.succ .bot) .nil))) Cleap.Tests.M115Tests.run

/-! ## Names that are refused, before anything is searched -/

/-- error: #logic_neg_find: `money` isn't an input of this query. Its inputs are need, budget. -/
#guard_msgs in
#logic_neg_find (changing := money) shifts.replyAny (Request.any (shifts.input 7 18)) ⟨0, defaultSchedule, 2⟩
/-! A private unknown is no input. -/
/-- error: #logic_neg_find: `s` isn't an input of this query. Its inputs are need, budget. -/
#guard_msgs in
#logic_neg_find (changing := s) shifts.replyAny (Request.any (shifts.input 7 18)) ⟨0, defaultSchedule, 2⟩
/-- error: #logic_neg_find: this query has no inputs that could change -/
#guard_msgs in
#logic_neg_find (changing := x) round3.replyAny (Request.any round3.input) run3

noncomputable def plain := between.negQuery
noncomputable def plainAnswer : AnyAnswer between.negChecker plain between.negTable at31 _ full := between.replyAny at31 full
/-- error: #logic_neg_find: this query brings no names for its inputs, so `changing` can't name one -/
#guard_msgs in
#logic_neg_find (changing := lo) plainAnswer

/-! ## No word is reserved, and an answer in brackets is still one -/

def changing : Nat := 3
/-- info: changing : Nat -/
#guard_msgs in
#check (changing)

/--
info: has a result: 1, with y = 1
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (between.replyAny (Request.any (between.input 1 3)) full)

/-! ## A search that stops -/

open Lean Meta Elab in
/-- The line about an input, with other limits of the search. -/
def line (e : TermElabM Term) (x : Name) (lim : M92Joint.Limits) : TermElabM Unit := do
  let a ← NegShow.ask (← e)
  logInfo ((← Change.change a (← Change.named a x) lim).text (toString x))

/-- info: budget: whether another number helps is undecided, since the fast search reached one of its own limits -/
#guard_msgs in
run_elab line `(shifts.replyAny (Request.any (shifts.input 7 18)) ⟨0, defaultSchedule, 2⟩) `budget { limits with caps := { table := 1, rounds := 1, final := 1 } }

/-! The words, where a direction is open: a bound without a plan is never "enough". -/
#guard (Change.Changed.mk 52 (.atLeast 59 (.stopped .limit)) .never).text "budget" =
  "budget: at least 7 more is needed (59), and whether that is enough is undecided, since the fast search reached one of its own limits"
#guard (Change.Changed.mk 52 (.exactly 59) (.undecided (.spent .heartbeats))).text "budget" =
  "budget: exactly 7 more is enough (59); whether less helps is undecided, since Lean's heartbeat limit was reached"
#guard (Change.Changed.mk 3 (.exactly 4) (.exactly 2)).text "k" = "k: exactly 1 more is enough (4); exactly 1 less is enough (2)"

/-! ## The size of the inputs, and the axioms -/

/-- info: 'Cleap.Bridge.NegFind.Change.answerN_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Change.answerN_ok

end Cleap.Tests.M167ATests
