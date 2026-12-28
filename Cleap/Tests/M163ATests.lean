import Cleap.Tests.M163Tests

/-!
# Cleap.Tests.M163ATests: `#logic_neg_find` for any result of a query with named or nested sums (step M163A)

doc/reports/REPORT-M163A.md; doc/trace/M163A.md. What the command says. The queries are those of steps M154 and M163, whose tests have the evidence and what the kernel refuses.
-/

open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Tests.M154Tests Cleap.Tests.M163Tests

namespace Cleap.Tests.M163ATests

/-! ## The new replies -/

/-! Names for sums, and guards between the unknowns. Each unknown is told by its name in the source, the second `x` as `x#2`. -/

/--
info: has a result: 9, with x = 2, _idle = 0 and x#2 = 1
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find names.replyAny (Request.any (names.input 4)) runN

/-! Neighbouring inputs: with 6 there is a result, and with 5 there is none. -/

/--
info: has a result: 6, with x = 2 and x#2 = 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find bounded.replyAny (Request.any (bounded.input 3 6)) runB
/--
info: no result at this input, since these can't hold together:
  guard 1: 3 ≤ 2·x
  guard 2: 2·x + x#2 ≤ 5
  guard 3: 2 ≤ x#2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find bounded.replyAny (Request.any (bounded.input 3 5)) runB

/-! How an input has to change (step M167A) isn't read for such a query. The reply says so, and is the same otherwise. -/

/--
info: no result at this input, since these can't hold together:
  guard 1: 3 ≤ 2·x
  guard 2: 2·x + x#2 ≤ 5
  guard 3: 2 ≤ x#2
hi: how it has to change isn't read for a query that names sums, or whose result adds more than two numbers
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := hi) bounded.replyAny (Request.any (bounded.input 3 5)) runB

/-! ## What still goes to the table, with the reason -/

/-! A choice, a `match`, and an undefined input. -/

/--
info: asked the query's table, as `#logic_neg_show` does, since the query isn't a plain list of guards with a sum as its result:
unanswered: no rule of scope "no result" in the table applies (the absence search is exact for the table at this input)
reason: alternative 1 is undecided: no witness is looked for, since the result is not read as a sum of numbers
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_find choice.replyAny (Request.any (choice.input 2)) runC
/--
info: asked the query's table, as `#logic_neg_show` does, since the query isn't a plain list of guards with a sum as its result:
unanswered: no rule of scope "no result" in the table applies (the absence search is exact for the table at this input)
reason: undecided: no witness is looked for, since the result is not read as a sum of numbers
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_find mixed.replyAny (Request.any (mixed.input 2)) runM
/--
info: asked the query's table, as `#logic_neg_show` does, since an input isn't defined:
unattainable: no valuation of the domain has this input
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_find early.replyAny (Request.any (.bot : Cleap.Source.Val .nat)) runE

/-! **A requested value of such a query is still read only where no guard uses a name for a sum** (step M164 has what the wider reading costs). -/

/--
info: asked the query's table, as `#logic_neg_show` does, since the query isn't a plain list of guards with a sum as its result:
unanswered: no rule of the table applies (the checker is exact for the table at this input)
reason: undecided: the result is not read (a sum of numbers that reads one private unknown, or each of two once)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_find bounded.reply (Request.value (bounded.input 3 6) (.ofNat 6)) runB

end Cleap.Tests.M163ATests
