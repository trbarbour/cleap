import Cleap.Bridge.LU1Client
import Cleap.Bridge.NegFind

/-!
# Cleap.Tests.M138Tests: what `#logic_neg_find` says of weeks that its own tests don't have, and evidence for another week (step M138)

doc/reports/REPORT-M138.md; doc/trace/M138.md. The experiment itself is in `scripts/m138`.
-/

open Cleap.Bridge.LU1Client
open Cleap.Bridge.NegFind

namespace Cleap.Tests.M138Tests

/-! ## Seven times the hours, which no step had asked -/

/--
info: no result at this input, since these can't hold together:
  guard 10: aThu ≤ 0
  guard 11: bThu ≤ 7
  guard 12: 14 ≤ aThu + bThu
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find ask ⟨14, 35, 35, 14, 14, 0, 0, 14, 7, 14, 14, 7, 0⟩

/-! ## Evidence is for one week

Four times the week has no plan either, by the same three guards. The evidence for the first week is refused there all the same, since the rows that it shows are of another week. A plan
for the first week is accepted for a week that allows it, and refused for one that doesn't. -/

section Evidence

open Lean Meta Elab

/-- The kernel's verdict on what was found for `e` as an answer to each of `others`. -/
def elsewhere (e : Term) (others : List Term) : TermElabM (List String) := do
  let .ok d ← direct (← Cleap.Bridge.NegShow.ask e findCmd) | throwError "no answer"
  others.mapM fun o => do
    let t ← Target.of (← Cleap.Bridge.NegShow.ask o findCmd)
    return match ← confirms? (← d.claim t (← t.known)) with
      | none => "accepted"
      | some .refused => "refused"
      | some w => s!"{repr w}"

/-- info: its own week: accepted; four times the week: refused; a week with a plan: refused -/
#guard_msgs in
run_elab do
  let e ← `(ask ⟨2, 5, 5, 2, 2, 0, 0, 2, 1, 2, 2, 1, 0⟩)
  let [a, b, c] ← elsewhere e [e, ← `(ask ⟨8, 20, 20, 8, 8, 0, 0, 8, 4, 8, 8, 4, 0⟩), ← `(ask ⟨2, 5, 5, 2, 2, 0, 1, 2, 1, 2, 2, 1, 0⟩)] | throwError "three verdicts"
  logInfo m!"its own week: {a}; four times the week: {b}; a week with a plan: {c}"

/-- info: its own week: accepted; an hour more for Ada: accepted; Ada away on Tuesday: refused -/
#guard_msgs in
run_elab do
  let e ← `(ask ⟨2, 5, 5, 2, 2, 0, 1, 2, 1, 2, 2, 1, 0⟩)
  let [a, b, c] ← elsewhere e [e, ← `(ask ⟨2, 6, 5, 2, 2, 0, 1, 2, 1, 2, 2, 1, 0⟩), ← `(ask ⟨2, 5, 5, 2, 0, 0, 1, 2, 1, 2, 2, 1, 0⟩)] | throwError "three verdicts"
  logInfo m!"its own week: {a}; an hour more for Ada: {b}; Ada away on Tuesday: {c}"

end Evidence

end Cleap.Tests.M138Tests
