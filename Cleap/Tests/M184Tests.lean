import Cleap.Bridge.M184Explain
import Cleap.Bridge.M6Client
import Cleap.Bridge.M7Client
import Cleap.Bridge.M9Client

/-!
# Cleap.Tests.M184Tests: how much a table's evidence excludes, said on request (step M184)

doc/TASK-LEAN-AFTER-1379.md M184; doc/reports/REPORT-M184.md. The replies are computed again in each build. `scripts/m184` has all 2,145 requests of step M177, and reads the texts back.
-/

open Cleap.Bridge
open Cleap.Bridge.NegTable Cleap.Bridge.M177Client Cleap.Bridge.M177Tree Cleap.Bridge.M184Explain

namespace Cleap.Tests.M184Tests

/-! ## Replies

**Without a request the reply is the command's.** Both are here, letter by letter. -/
/--
info: certified: this value is excluded, by the rule valueClash (tree valueClash(guard 1, private numbers at least 3, 1); witnessed at the canonical valuation of the input)
reason: the value fixes one private unknown, and with it guard 1 fails at a = 3 and x = 1 and above, where the other guards allow nothing smaller
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show gap.reply (.value gap.input (.ofNat 3)) runG
/--
info: certified: this value is excluded, by the rule valueClash (tree valueClash(guard 1, private numbers at least 3, 1); witnessed at the canonical valuation of the input)
reason: the value fixes one private unknown, and with it guard 1 fails at a = 3 and x = 1 and above, where the other guards allow nothing smaller
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#m184_show gap.reply (.value gap.input (.ofNat 3)) runG

/-! **A number between two results.** 1 and 5 are results, so no more can be said than that 3 isn't one. -/
/--
info: certified: this value is excluded, by the rule valueClash (tree valueClash(guard 1, private numbers at least 3, 1); witnessed at the canonical valuation of the input)
reason: the value fixes one private unknown, and with it guard 1 fails at a = 3 and x = 1 and above, where the other guards allow nothing smaller
cuts of the round, beside the outcome: none
how much is excluded: 3 is no result. This evidence says nothing about any other number
by guards 1 and 2 alone:
  guard 1: 5·x ≤ a
  guard 2: a ≤ 5·x + 1
in 4 cases:
  if a ≤ 2: none is 3 or more
  if a ≥ 3 and x = 0: no result, by guard 2
  if 3 ≤ a ≤ 4 and x ≥ 1: no result, by guard 1
  if a ≥ 5 and x ≥ 1: none is 3 or less
checked by the kernel on the query itself
-/
#guard_msgs in
#m184_show (explaining) gap.reply (.value gap.input (.ofNat 3)) runG

/-! **A whole side.** The query has two of its guards twice and one that plays no part. The places are those in the source: 3 and 4 are the same guard, and 3 is named. -/
/--
info: certified: this value is excluded, by the rule valueClash (tree valueClash(tree of 5 nodes, 4 cases refuted); witnessed at the canonical valuation of the input)
reason: with the value for the result, every case is refuted:
  guard 2 lacks 3 at a = 1, x = 0 and y = 0, shared between two private unknowns in 4 ways, each refuted:
    the value fails at a = 3, x = 3 and y = 0 and above
    the value fails at a = 2, x = 2 and y = 1 and above
    the value fails at a = 2, x = 1 and y = 2 and above
    the value fails at a = 3, x = 0 and y = 3 and above
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded: no result is 1 or less
by guards 2, 3 and 6 alone:
  guard 2: 3 ≤ x + y
  guard 3: x ≤ a
  guard 6: y ≤ a
in 5 cases:
  if y ≤ 1 and x ≤ 1: no result, by guard 2
  if y ≤ 1 and x ≥ 2 and a ≤ 1: no result, by guard 3
  if y ≤ 1 and x ≥ 2 and a ≥ 2: none is 1 or less
  if y ≥ 2 and a ≤ 1: no result, by guard 6
  if y ≥ 2 and a ≥ 2: none is 1 or less
checked by the kernel on the query itself
-/
#guard_msgs in
#m184_show (explaining) repeated.reply (.value repeated.input (.ofNat 1)) runR

/-! **No result at all**, asked without a value and with one. The inputs are in the guards as numbers. -/
/--
info: certified: no result at this input, by the rule guardsClash (tree guardsClash(tree of 7 nodes, 6 cases refuted); every total output excluded)
reason: every case is refuted:
  guard 1 lacks 5 at a = 0 and b = 0, shared between two private unknowns in 6 ways, each refuted:
    guard 2 fails at a = 5 and b = 0 and above
    guard 2 fails at a = 4 and b = 1 and above
    guard 2 fails at a = 3 and b = 2 and above
    guard 2 fails at a = 2 and b = 3 and above
    guard 3 fails at a = 1 and b = 4 and above
    guard 3 fails at a = 0 and b = 5 and above
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded: there is no result at all
by guards 1, 2 and 3 alone:
  guard 1: 5 ≤ a + b
  guard 2: a ≤ 1
  guard 3: b ≤ 1
in 3 cases:
  if b ≤ 3 and a ≤ 1: no result, by guard 1
  if b ≤ 3 and a ≥ 2: no result, by guard 2
  if b ≥ 4: no result, by guard 3
checked by the kernel on the query itself
-/
#guard_msgs in
#m184_show (explaining) M9Client.part.replyAny (Request.any (M9Client.part.input 5 1 1)) M9Client.runP
/--
info: certified: no result at this input, by the rule guardsClash (tree guardsClash(tree of 7 nodes, 6 cases refuted); witnessed at the canonical valuation of the input)
reason: every case is refuted:
  guard 1 lacks 5 at a = 0 and b = 0, shared between two private unknowns in 6 ways, each refuted:
    guard 2 fails at a = 5 and b = 0 and above
    guard 2 fails at a = 4 and b = 1 and above
    guard 2 fails at a = 3 and b = 2 and above
    guard 2 fails at a = 2 and b = 3 and above
    guard 3 fails at a = 1 and b = 4 and above
    guard 3 fails at a = 0 and b = 5 and above
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded: there is no result at all
by guards 1, 2 and 3 alone:
  guard 1: 5 ≤ a + b
  guard 2: a ≤ 1
  guard 3: b ≤ 1
in 3 cases:
  if b ≤ 3 and a ≤ 1: no result, by guard 1
  if b ≤ 3 and a ≥ 2: no result, by guard 2
  if b ≥ 4: no result, by guard 3
checked by the kernel on the query itself
-/
#guard_msgs in
#m184_show (explaining) M9Client.part.reply (.value (M9Client.part.input 5 1 1) (.ofNat 2)) M9Client.runP

/-! **A query written by hand** has no names for its unknowns. They are numbered as in the reason above: 1 is `a` and 2 is `x`, in the guards and in the cases. None is left out. -/
noncomputable def byHand := gap.negQuery
noncomputable def handAnswer : Answer gap.negChecker byHand gap.negTable (.value gap.input (.ofNat 3)) Cleap.Std.N runG := gap.reply (.value gap.input (.ofNat 3)) runG
/--
info: certified: this value is excluded, by the rule valueClash (tree valueClash(guard 1, private numbers at least 3, 1); witnessed at the canonical valuation of the input)
reason: the value fixes one private unknown, and with it guard 1 fails at unknown 1 = 3 and unknown 2 = 1 and above, where the other guards allow nothing smaller
cuts of the round, beside the outcome: none
how much is excluded: 3 is no result. This evidence says nothing about any other number
by guards 1 and 2 alone:
  guard 1: 5·unknown 2 ≤ unknown 1
  guard 2: unknown 1 ≤ 5·unknown 2 + 1
in 4 cases:
  if unknown 1 ≤ 2: none is 3 or more
  if unknown 1 ≥ 3 and unknown 2 = 0: no result, by guard 2
  if 3 ≤ unknown 1 ≤ 4 and unknown 2 ≥ 1: no result, by guard 1
  if unknown 1 ≥ 5 and unknown 2 ≥ 1: none is 3 or less
checked by the kernel on the query itself
-/
#guard_msgs in
#m184_show (explaining) handAnswer

/-! ## No explanation, and why -/

/-! **Exact integer bound tightening**: `2a = 2b + 1`. No tree of splits shows it (step M177's `no_tree`). -/
/--
info: certified: no result at this input, by the rule guardsClash (tree guardsClash(cycle of 2 differences); every total output excluded)
reason: the guards contradict one another: b ≥ a (guard 2 divided by 2), a ≥ b + 1 (guard 2 divided by 2); together b ≥ b + 1
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded isn't said (guardsCycle): the guards contradict one another in a cycle, and that may take exact integer bound tightening, which adding up guards can't show
-/
#guard_msgs in
#m184_show (explaining) M7Client.parity.replyAny (Request.any (M7Client.parity.input 1)) M7Client.runP

/-! **A sum as the result**, a value that is gone over in pieces, a choice, and a value that is a result. -/
/--
info: certified: this value is excluded, by the rule valueClash (tree valueClash(guard 2, private numbers at least 1, 1); witnessed at the canonical valuation of the input)
reason: the value fixes one private unknown, and with it guard 2 fails at a = 1 and b = 1 and above, where the other guards allow nothing smaller
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded isn't said (valueClash): the result isn't one unknown, or one more or less, so the value can't be compared with the guards
-/
#guard_msgs in
#m184_show (explaining) M7Client.twiceBeside.reply (.value (M7Client.twiceBeside.input 1) (.ofNat 2)) M7Client.runB
/--
info: certified: this value is excluded, by the rule fibreCover (tree fibreCover(guard 1); witnessed at the canonical valuation of the input)
reason: each of the 6 preimages fails a guard (v is the value):
  a from 0 to 5 and b from 5 to 0: guard 1, 2 * a + 3 * b = k, fails (a from 0 to v)
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded isn't said (fibreCover): the evidence goes over the numbers that give this one value, so it is about no other
-/
#guard_msgs in
#m184_show (explaining) M6Client.coins.reply (.value (M6Client.coins.input 7) (.ofNat 5)) M6Client.runK
/--
info: certified: this value is excluded, by the rule alternatives (tree alternatives(valueClash(tree of 7 nodes, 6 cases refuted), outsideImage); witnessed at the canonical valuation of the input)
reason: each of the 2 alternatives excludes it:
  alternative 1 (left): with the value's equation, each way to share out what a guard lacks is refuted (tree of 7 nodes, 6 cases refuted)
  alternative 2 (right): no preimage: the one result at this input is 1
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded isn't said (alternatives): the evidence has a part for each alternative of a choice, and this explanation can only read one
-/
#guard_msgs in
#m184_show (explaining) M9Client.underOr.reply (.value (M9Client.underOr.input 5 1) (.ofNat 2)) M9Client.runA
/--
info: has a result: 5, with a = 5 and x = 1 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: none
how much is excluded isn't said: the table has no evidence at this request
-/
#guard_msgs in
#m184_show (explaining) gap.reply (.value gap.input (.ofNat 5)) runG

section Limits

open Lean Meta Elab Command

/-- The explanation alone, with so many heartbeats or such a recursion depth. -/
def withLimits (e : TermElabM Term) (beats depth : Nat) : TermElabM Unit := do
  let a ← NegShow.ask (← e)
  let now ← IO.getNumHeartbeats
  logInfo (← withTheReader Core.Context (fun c => { c with maxHeartbeats := beats * 1000, initHeartbeats := now, maxRecDepth := depth }) (explanation a))

/-! **Where Lean's limits are used up, nothing is said about how much is excluded.** -/
/-- info: how much is excluded isn't said: Lean's heartbeat limit was reached -/
#guard_msgs in
run_elab withLimits `(gap.reply (.value gap.input (.ofNat 3)) runG) 1 10000
/-- info: how much is excluded isn't said: Lean's recursion depth limit was reached -/
#guard_msgs in
run_elab withLimits `(gap.reply (.value gap.input (.ofNat 3)) runG) 200000 30

/-! The reply with a request is made like the installed command's. If that changes, this doesn't compile. (It isn't a theorem with a name, since it is about programs, and those use choice.) -/
example (e : Term) : NegShow.answerText e = NegShow.ask e >>= shownText := rfl

/-- `counted% e` is `e`, and says each time that it is elaborated. -/
elab "counted% " e:term : term => do
  logInfo "elaborated"
  Term.elabTerm e none

/-! **The answer is elaborated once**, so nothing stands between the finished reply and the explanation that a limit could stop. -/
/-- info: elaborated -/
#guard_msgs in
run_elab do
  let _ ← replyText (← `(counted% gap.reply (.value gap.input (.ofNat 3)) runG)) true

end Limits

/-! ## The words of a case

`range` puts all that a branch assumes about one unknown into one condition, and `range_iff` proves that it says the same. -/

#guard range 0 [⟨0, true, 0⟩, ⟨1, false, 7⟩, ⟨0, false, 3⟩, ⟨0, true, 1⟩] = (2, some 3)
#guard range 2 [⟨0, true, 0⟩, ⟨1, false, 7⟩] = (0, none)
#guard assumedText ["x", "a"] [⟨0, true, 0⟩, ⟨1, false, 7⟩, ⟨0, false, 3⟩, ⟨0, true, 1⟩] = "2 ≤ x ≤ 3 and a ≤ 7"
#guard assumedText ["x", "a"] [⟨0, false, 0⟩, ⟨1, false, 7⟩, ⟨1, true, 6⟩] = "x = 0 and a = 7"
#guard assumedText ["x"] [⟨1, true, 6⟩] = "an unknown without a name ≥ 7"
#guard [placesText [], placesText [0], placesText [0, 2], placesText [0, 1, 2]] = ["no guard", "guard 1", "guards 1 and 3", "guards 1, 2 and 3"]
-- An equation has two rows, and is one line.
#guard guardText ["x", "a", "k"] [⟨1, [2, -1], 0⟩, ⟨1, [-2, 1], 0⟩, ⟨2, [0, 1], -4⟩] 0 = some "guard 1: 2·x = a"
#guard guardText ["x", "a", "k"] [⟨1, [2, -1], 0⟩, ⟨1, [-2, 1], 0⟩, ⟨2, [0, 1], -4⟩] 1 = some "guard 2: a ≤ 4"

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M184Explain.range_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms range_iff
/-- info: 'Cleap.Bridge.M184Explain.adapt_full' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms adapt_full

end Cleap.Tests.M184Tests
