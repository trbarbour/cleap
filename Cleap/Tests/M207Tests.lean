import Cleap.Tests.M195Tests
import Cleap.Tests.M203ATests

/-!
# Cleap.Tests.M207Tests: one computation at its first depth failure, where notation is redefined, and where it is interrupted (step M207)

doc/TASK-LEAN-AFTER-1570.md M207; doc/reports/REPORT-M207.md. `#m203_one` has the check that `#logic_neg_confirm` had until step M206A: step M203's computation, and the one before it where that stops at the depth.
-/

open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M121Client Cleap.Bridge.M98Client
open Cleap.Tests.M185Tests (read request boxesBy)
open Cleap.Tests.M195Tests (left)
open Cleap.Tests.M203ATests (longSum)
open Lean Meta Elab Command

namespace Cleap.Tests.M207Tests

/-! ## The first depth failure

At Lean's ordinary limit of 512 it is a line that adds up 1,022 rows. The check before accepts that one, so the command still does. -/

/-- info: [Cleap.Bridge.M203Fast.confirmFastAny] -/
#guard_msgs in
#accepted_by #m203_one (bakery.replyAny (Request.any (bakery.input 48)) runBakery) by (.guards (longSum 1021 0)) as t
/-- info: [Cleap.Bridge.M166Rows.confirmRowsAny] -/
#guard_msgs in
#accepted_by #m203_one (bakery.replyAny (Request.any (bakery.input 48)) runBakery) by (.guards (longSum 1022 0)) as t

/-! ## Notation that is redefined in a scope

In step M195's namespaces a list of three means its reverse, or `0x7` is 1. -/

/-- `#m203_before` and `#m203_one` leave the same messages, which show the evidence, and the same statement and axioms. The proofs name two functions. It says the first line of the messages, or that the evidence is accepted. -/
def both (text : String) : CommandElabM Unit := do
  let w ← read text
  let ans ← read request
  let before ← left "#m203_before" (← `(#m203_before $ans by $w as $(mkIdent `m195)))
  let now ← left "#m203_one" (← `(#m203_one $ans by $w as $(mkIdent `m195)))
  unless before.1 == now.1 && before.2.1.map (·.1) == now.2.1.map (·.1) && before.2.2 == now.2.2 do throwError "not the same:\n{before.1}\n{now.1}"
  logInfo (if now.2.1.isSome then "accepted" else (now.1.splitOn "\n").head!)

def backwards : String := boxesBy (first := "([-1, 1, 1], 1)")
def seven : String := boxesBy (first := "([1, 1, -1], 0x7)")

/-- info: #: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 1 -/
#guard_msgs in
run_cmd both backwards
/-- info: #: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 1 -/
#guard_msgs in
run_cmd both seven

/-- info: accepted -/
#guard_msgs in
open M195Tests.Backwards in
run_cmd both backwards
/-- info: #: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 1 -/
#guard_msgs in
open M195Tests.Backwards in
run_cmd both boxesBy
/-- info: accepted -/
#guard_msgs in
open M195Tests.Seven in
run_cmd both seven

/-! ## What the kernel says, by its constructor

**An interruption is thrown on.** So no code after the check, such as a second one, sees it as an answer. -/

/-- How `M128Verdict` takes an answer of the kernel. -/
def taken (e : Kernel.Exception) : CoreM String := do
  let act : CoreM String := return match ← M128Verdict.Verdict.failed e with
    | .accepted _ => "accepted"
    | .rejected _ => "refused"
    | .stopped limit _ => s!"stopped at {limit.text}"
  match ← ((act (← read)).run (← get)).toBaseIO with
  | .ok (v, _) => return v
  | .error e => return if e.isInterrupt then "interrupted" else "thrown"

/-- info: [stopped at the recursion depth limit, stopped at the heartbeat limit, stopped at the memory limit, interrupted] -/
#guard_msgs in
run_cmd liftCoreM do logInfo m!"{← [.deepRecursion, .deterministicTimeout, .excessiveMemory, .interrupted].mapM taken}"

end Cleap.Tests.M207Tests
