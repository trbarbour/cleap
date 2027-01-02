import Cleap.Bridge.NegFind

/-!
# Cleap.Tests.M135BTests: misses inside `#logic_neg_find`, on real queries (step M135, second part)

doc/TASK-LEAN-AFTER-1033.md M135; doc/reports/REPORT-M135B.md. `scripts/m135b` has the measurement.
-/

open Cleap.Std (N)
open Cleap.Bridge Cleap.Bridge.NegTable Cleap.Bridge.NegFind

namespace Cleap.Tests.M135BTests

/-! ## Long sums: an answer with the command's own limits, and a miss that the table answers

`2c·a = 2c·b + c`. For `c = 10⁷⁷` the last sum of the derivation needs 257 bits. The command allows 1,024 since step M155, and 256 before. For `c = 10¹⁵⁴` the numbers of the search's tables go beyond 1,024 bits. -/

@[logic] def far : N :=
  let a : N := free; let b : N := free
  atom!(200000000000000000000000000000000000000000000000000000000000000000000000000000 * a =
    200000000000000000000000000000000000000000000000000000000000000000000000000000 * b + 100000000000000000000000000000000000000000000000000000000000000000000000000000) &> a
#guard_msgs (drop info) in #logic_graph far
#guard_msgs (drop info) in #logic_neg_table far rules [guardAtom, letFree, guardsClash]
def runFar : RunReport far.ctx far.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: no result at this input, since these can't hold together:
  guard 1: 200000000000000000000000000000000000000000000000000000000000000000000000000000·a ≤ 200000000000000000000000000000000000000000000000000000000000000000000000000000·b + 100000000000000000000000000000000000000000000000000000000000000000000000000000
  guard 1: 200000000000000000000000000000000000000000000000000000000000000000000000000000·b + 100000000000000000000000000000000000000000000000000000000000000000000000000000 ≤ 200000000000000000000000000000000000000000000000000000000000000000000000000000·a
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find far.replyAny (Request.any far.input) runFar

@[logic] def farther : N :=
  let a : N := free; let b : N := free
  atom!(20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * a =
    20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * b + 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) &> a
#guard_msgs (drop info) in #logic_graph farther
#guard_msgs (drop info) in #logic_neg_table farther rules [guardAtom, letFree, guardsClash]
def runFarther : RunReport farther.ctx farther.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/-! Divided by the common divisor of its coefficients, this guard has small numbers (step M174). -/

/--
info: no result at this input, since these can't hold together:
  guard 1: 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000·a ≤ 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000·b + 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  guard 1: 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000·b + 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ≤ 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000·a
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find farther.replyAny (Request.any farther.input) runFarther

/-! With a third number that has no common divisor with the others, the numbers stay long. -/

@[logic] def apart : N :=
  let a : N := free; let b : N := free; let c : N := free
  atom!(20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * a + c =
    20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * b + 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) &> atom!(c ≤ 1) &> a
#guard_msgs (drop info) in #logic_graph apart
#guard_msgs (drop info) in #logic_neg_table apart rules [guardAtom, letFree, guardsClash]
def runApart : RunReport apart.ctx apart.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: asked the query's table, as `#logic_neg_show` does, since the first search reached its limits (numbers of 1024 bits in a table, where about 1027 were needed), and no second search is made after the limit for the numbers in a table:
unanswered: no certificate of absence found (the absence search returned nothing; its knowledge of the table is not supplied)
searches of the table not exact at this input: guardsClash (checker: libXVChecker); not finding a certificate does not mean the input has a result
reason: undecided: the first 100 ways to raise the private unknowns gave no answer (101 cases left open)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_find apart.replyAny (Request.any apart.input) runApart

/-! ## Each limit by itself, and what the user then gets -/

/-- `2a ≤ 2b + 5` and `3a + 5b = 9`: no solution. Each limit can prevent the derivation, and the table then says the same. -/
@[logic] def nested : N :=
  let a : N := free; let b : N := free
  atom!(2 * a ≤ 2 * b + 5) &> atom!(9 ≤ 3 * a + 5 * b) &> atom!(3 * a + 5 * b ≤ 9) &> a
#guard_msgs (drop info) in #logic_graph nested
#guard_msgs (drop info) in #logic_neg_table nested rules [guardAtom, letFree, guardsClash]
def runN : RunReport nested.ctx nested.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/-- `1 ≤ 5t - 5a - 5b ≤ 4`: only the divisor 5 shows that there is no solution, and the table's rules have none for it. -/
@[logic] def strip : N :=
  let t : N := free; let a : N := free; let b : N := free
  atom!(5 * a + 5 * b + 1 ≤ 5 * t) &> atom!(5 * t ≤ 5 * a + 5 * b + 4) &> t
#guard_msgs (drop info) in #logic_graph strip
#guard_msgs (drop info) in #logic_neg_table strip rules [guardAtom, letFree]
def runS : RunReport strip.ctx strip.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

open Lean Meta Elab

/-- The reply in short: who answered, and the first words. -/
def short (e : Term) (lim : M92Joint.Limits := limits) : TermElabM String := do
  let r ← withOptions NegShow.options (withTheReader Core.Context (fun c => { c with maxRecDepth := max c.maxRecDepth NegTableGen.showDepth }) do reply (← NegShow.ask e findCmd) lim)
  let words (s : String) : String := (s.takeWhile (· != ':')).toString
  return match r with
    | .direct d => s!"itself, {words d.text}"
    | .choice c | .cases _ c => s!"itself, {words c.text}"
    | .table w ops r => s!"the table, for {repr w}, {words (r.text ops)}"

def caps (f : M92Joint.Caps → M92Joint.Caps) : M92Joint.Limits := { limits with caps := f limits.caps }

/--
info: usual: itself, no result at this input, since these can't hold together
---
info: one round: the table, for Cleap.Bridge.NegFind.Why.stopped (Cleap.Bridge.NegFind.End.limit), certified
---
info: 5 steps: the table, for Cleap.Bridge.NegFind.Why.stopped (Cleap.Bridge.NegFind.End.limit), certified
---
info: 2 facts: the table, for Cleap.Bridge.NegFind.Why.stopped (Cleap.Bridge.NegFind.End.limit), certified
---
info: archive of 2: the table, for Cleap.Bridge.NegFind.Why.stopped (Cleap.Bridge.NegFind.End.limit), certified
---
info: tables of 6 bits: the table, for Cleap.Bridge.NegFind.Why.stopped (Cleap.Bridge.NegFind.End.limit), certified
---
info: sums of 2 bits: the table, for Cleap.Bridge.NegFind.Why.stopped (Cleap.Bridge.NegFind.End.limit), certified
---
info: last sum of 2 bits: the table, for Cleap.Bridge.NegFind.Why.stopped (Cleap.Bridge.NegFind.End.limit), certified
-/
#guard_msgs in
run_elab do
  let e ← `(nested.replyAny (Request.any nested.input) runN)
  for (what, lim) in [("usual", limits), ("one round", { limits with rounds := 1 }), ("5 steps", { limits with pivots := 5 }), ("2 facts", { limits with facts := 2 }),
      ("archive of 2", { limits with archive := 2 }), ("tables of 6 bits", caps ({ · with table := 6 })), ("sums of 2 bits", caps ({ · with rounds := 2 })), ("last sum of 2 bits", caps ({ · with final := 2 }))] do
    logInfo m!"{what}: {← short e lim}"

/--
info: usual: itself, no result at this input, since these can't hold together
---
info: no divisors: the table, for Cleap.Bridge.NegFind.Why.stopped (Cleap.Bridge.NegFind.End.limit), unanswered
-/
#guard_msgs in
run_elab do
  let e ← `(strip.replyAny (Request.any strip.input) runS)
  logInfo m!"usual: {← short e}"
  logInfo m!"no divisors: {← short e { limits with divisors := 0 }}"

/-! **Longer sums, the kernel still checks them.** With 1,024 bits for the last sum `far` has the same kind of answer as with small numbers, and with step LU4's 256 it goes to the table. -/

/--
info: the table, for Cleap.Bridge.NegFind.Why.stopped (Cleap.Bridge.NegFind.End.limit), certified
---
info: itself, no result at this input, since these can't hold together
-/
#guard_msgs in
run_elab do
  logInfo (← short (← `(far.replyAny (Request.any far.input) runFar)))
  logInfo (← short (← `(far.replyAny (Request.any far.input) runFar)) commandLimits)

end Cleap.Tests.M135BTests
