import Cleap.Bridge.AddRefRec
import Cleap.Bridge.M2Client
import Cleap.Bridge.M147Wanted
import Cleap.Bridge.NegFind

/-!
# Cleap.Tests.M147Tests: large requested values, without counting (step M147)

doc/reports/REPORT-M147.md; doc/trace/M147.md. `Request.value` proves that its value is total by `NegTable.isTotal_ofNat` where the value is a number, and by `rfl` elsewhere. `rfl` counts and fails at 10,000. `Cleap.Bridge.M147Wanted` covers large numbers inside other values. The
measurements are in `scripts/m147`.
-/

open Cleap.Source (Ty Val)
open Cleap.Bridge.NegTable
open Cleap.Bridge.M2Client
open Cleap.Bridge.M147Wanted

namespace Cleap.Tests.M147Tests

/-! ## Evaluation alone counts: this was the default, and failed before any command saw the request -/

/--
error: maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
-/
#guard_msgs in
example : Request between.body := Request.value (between.input 1 2) (.ofNat 10000) (h := by rfl)

/-! ## A number of any size, with nothing written about it -/

example : Request between.body := Request.value (between.input 1 2) (.ofNat (10 ^ 30))
/-- A number that isn't known. -/
example (n : Nat) : Request between.body := Request.value (between.input 1 2) (.ofNat n)
/-- `Request.make` has the same default. -/
example : Request between.body := Request.make (between.input 1 2) (.ofNat (10 ^ 30))

/--
info: this value is excluded, since these can't hold together:
  guard 2: y ≤ 2
  the requested value: 1000000000000000000000000000000 ≤ y
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find between.reply (Request.value (between.input 1 2) (.ofNat (10 ^ 30))) full

/--
info: has a result: 1000000000000000000000000000000, with y = 1000000000000000000000000000000
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find between.reply (Request.value (between.input 1 (10 ^ 30)) (.ofNat (10 ^ 30))) full

/-! ## How a value may be written -/

def big : Nat := 10 ^ 30
def bigValue : Val .nat := .ofNat big
def chain : Nat → Val .nat
  | 0 => .nzero
  | n + 1 => .succ (chain n)

example : isTotal (.succ (.ofNat (10 ^ 30))) = true := by total_value
example : isTotal (.pair (.ofNat big) (.pair .one (.succ (.succ bigValue)))) = true := by total_value
example : isTotal (.ofNat (5 * 10 ^ 29 + 5 * 10 ^ 29)) = true := by total_value
example (n : Nat) : isTotal (.pair (.ofNat n) (.succ (.ofNat (n + n)))) = true := by total_value
/-- Not written as a number: evaluated, as before. -/
example : isTotal (chain 100) = true := by total_value

/-! ## Nothing undefined gets through, by the default or by `total_value` -/

/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: Tactic `rfl` failed: The left-hand side
  isTotal Val.bot
is not definitionally equal to the right-hand side
  true

⊢ isTotal Val.bot = true
-/
#guard_msgs in
example : Request between.body := Request.value (between.input 1 2) .bot

/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: Tactic `rfl` failed: The left-hand side
  isTotal Val.bot.succ
is not definitionally equal to the right-hand side
  true

⊢ isTotal Val.bot.succ = true
-/
#guard_msgs in
example : Request between.body := Request.value (between.input 1 2) (.succ .bot)

/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: Tactic `rfl` failed: The left-hand side
  isTotal v
is not definitionally equal to the right-hand side
  true

v : Val Ty.nat
⊢ isTotal v = true
-/
#guard_msgs in
example (v : Val .nat) : Request between.body := Request.value (between.input 1 2) v

/--
error: total_value: this value isn't defined throughout: Val.bot
-/
#guard_msgs in
example : Request between.body := Request.value (between.input 1 2) .bot (h := by total_value)

/--
error: total_value: this value isn't defined throughout: (Val.ofNat (10 ^ 30)).pair Val.bot.succ.succ
-/
#guard_msgs in
example : isTotal (.pair (.ofNat (10 ^ 30)) (.succ (.succ .bot))) = true := by total_value

/-- What isn't known isn't accepted either. -/
example (v : Val .nat) (h : isTotal v = true) : isTotal (.succ v) = true := by
  fail_if_success total_value
  exact h

/-! ## The two tests are the same: an importer reads the original value's test from the smaller one -/

example (v : Val (.pair .nat .nat)) (p : Cleap.Bridge.M115Parts.Part v) (h : p.test = false) : ¬ Cleap.Source.Total v :=
  fun t => absurd ((isTotal_iff v).mpr t) (by rw [← part_isTotal p, h]; exact Bool.false_ne_true)

/-! ## Evidence that is wrong by one, at 10^30, is refused by the kernel -/

open Lean Meta Elab Cleap.Bridge.NegFind in
/-- Whether the kernel accepts `d` as an answer to `e`. -/
def verdict (e : Term) (d : Direct) : TermElabM String := do
  let a ← withOptions Cleap.Bridge.NegShow.options (Cleap.Bridge.NegShow.ask e findCmd)
  let t ← Target.of a
  return match ← confirms? (← d.claim t (← t.known)) with
    | none => "accepted"
    | some .refused => "refused"
    | some w => s!"{repr w}"

open Lean Elab in
/--
info: 10^30: accepted
---
info: one more: refused
---
info: a value that is one less: refused
-/
#guard_msgs in
run_elab do
  let e ← `(between.reply (Request.value (between.input 1 (10 ^ 30)) (.ofNat (10 ^ 30))) full)
  logInfo m!"10^30: {← verdict e (.yes [] [10 ^ 30] (10 ^ 30))}"
  logInfo m!"one more: {← verdict e (.yes [] [10 ^ 30 + 1] (10 ^ 30))}"
  logInfo m!"a value that is one less: {← verdict e (.yes [] [10 ^ 30 - 1] (10 ^ 30))}"

/--
info: 'Cleap.Bridge.NegTable.isTotal_ofNat' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms isTotal_ofNat

end Cleap.Tests.M147Tests
