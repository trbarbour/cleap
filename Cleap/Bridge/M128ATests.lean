import Cleap.Bridge.M19Confirm
import Cleap.Bridge.M98Client

/-!
# Cleap.Bridge.M128ATests: what `#logic_neg_confirm` says when its check stops at a limit (step M128A)

doc/REVIEW-LEAN-AFTER-1017.md, M116; doc/trace/M128A.md. Tim approved the message for a stopped check on 27 December 2026. The kernel's answer decides which message is given:

| The kernel | A reason is read | The command says |
| --- | --- | --- |
| accepts | (not tried) | the theorem |
| rejects | yes | refused, with the reason |
| rejects | the reading stops | refused, and the reason can't be read |
| stops | yes | refused, with the reason |
| stops | no, or the reading stops | the check stopped, and nothing is decided |

The fourth row is as before: the reason is read from a term that is equal to the check (`M107Read.refusalAny?_at`), and only wrong evidence has one (`M19Cert.refusalAny?_none`). Everything runs under Lean's usual limits unless an option says otherwise.
-/

open Cleap.Source (Val)
open Cleap.Bridge.NegTable
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M98Client

namespace Cleap.Bridge.M128ATests

/-- Right evidence for `boxes` where the public number divided by 2,000, upwards, is `c`. Wrong elsewhere. -/
def by_ (c : Int) : Derivation :=
  ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], c)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 2000 * c - 1999)⟩], .line 1⟩
/-- `n`, as a computation that the kernel does and `Meta` can't. -/
abbrev slow (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun _ n => n + 1) n

/-! ## Stopped at the depth limit: right and wrong evidence, at the same number -/

/--
error: #logic_neg_confirm: The check stopped at the recursion depth limit. Whether this evidence is valid remains undecided.
(kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit
-/
#guard_msgs in
#logic_neg_confirm (boxes.replyAny (Request.any (boxes.input 5 (slow 5001))) runBoxes) by (.guards (by_ 3)) as r
/--
error: #logic_neg_confirm: The check stopped at the recursion depth limit. Whether this evidence is valid remains undecided.
(kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit
-/
#guard_msgs in
#logic_neg_confirm (boxes.replyAny (Request.any (boxes.input 5 (slow 5001))) runBoxes) by (.guards (by_ 2)) as r
/- Where the number is written out, the reason of wrong evidence is read, although the kernel stopped. -/
/--
error: #logic_neg_confirm: The check stopped at the recursion depth limit. Whether this evidence is valid remains undecided.
(kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit
-/
#guard_msgs in
#logic_neg_confirm (boxes.replyAny (Request.any (boxes.input 5 5001)) runBoxes) by (.guards (by_ 3)) as r
/--
error: #logic_neg_confirm: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 3
Other evidence may exist
-/
#guard_msgs in
#logic_neg_confirm (boxes.replyAny (Request.any (boxes.input 5 5001)) runBoxes) by (.guards (by_ 2)) as r
/- Nothing is left behind. -/
/--
error: Unknown identifier `boxes.r`
-/
#guard_msgs in
#check boxes.r

/-! ## Stopped at the heartbeat limit -/

/--
error: #logic_neg_confirm: The check stopped at the heartbeat limit. Whether this evidence is valid remains undecided.
(kernel) deterministic timeout, use `set_option maxHeartbeats <num>` to increase the limit
-/
#guard_msgs in
set_option maxHeartbeats 100 in
#logic_neg_confirm (boxes.replyAny (Request.any (boxes.input 5 4000)) runBoxes) by (.guards (by_ 2)) as r
/--
error: #logic_neg_confirm: The check stopped at the heartbeat limit. Whether this evidence is valid remains undecided.
(kernel) deterministic timeout, use `set_option maxHeartbeats <num>` to increase the limit
-/
#guard_msgs in
set_option maxHeartbeats 100 in
#logic_neg_confirm (boxes.replyAny (Request.any (boxes.input 5 4000)) runBoxes) by (.guards (by_ 1)) as r

/-! ## Rejected, and the reading of the reason stops

The kernel has decided here, so this isn't called undecided. -/

/--
error: #logic_neg_confirm: this evidence is refused, but the reason can't be read:
maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
-/
#guard_msgs in
#logic_neg_confirm (boxes.replyAny (Request.any (boxes.input 5 (slow 2001))) runBoxes) by (.guards (by_ 1)) as r

/-! ## An interruption is none of these

With the token set, neither the check nor the reading of a reason turns the interruption into an answer. -/

section
open Lean Meta Elab Command

/-- Runs `x` on the request at 4,000 and the evidence `by_ c`, with a token that is set by then. -/
def cut {α : Type} (c : Int) (x : M19Confirm.Asked → Expr → MetaM α) : TermElabM String := do
  let r ← M19Confirm.readAsked (← `((boxes.replyAny (Request.any (boxes.input 5 4000)) runBoxes)))
  let w := mkApp (mkConst ``M19Cert.Evidence.guards) (mkApp (mkConst ``by_) (toExpr c))
  let token ← IO.CancelToken.new
  token.set
  -- `try … catch` of `MetaM` doesn't catch an interruption, so this looks at the step's own result.
  let c ← readThe Core.Context
  let s ← getThe Core.State
  match ← (((x r w).run' {} {}) { c with cancelTk? := some token } |>.run' s).toBaseIO with
  | .ok _ => return "an answer"
  | .error e => return if e.isInterrupt then "interrupted" else "another error"

/-- info: right: interrupted; wrong: interrupted; the reason: interrupted; the kernel's own answer: interrupted -/
#guard_msgs in
#eval do logInfo m!"right: {← cut 2 M19Confirm.checked}; wrong: {← cut 1 M19Confirm.checked}; the reason: {← cut 1 M19Confirm.readReason}; \
  the kernel's own answer: {← cut 1 fun _ _ => M128Verdict.Verdict.failed .interrupted}"
end

/-! ## Each check has the whole heartbeat limit

Eight checks one after the other on one thread. The limit suffices for one, and not for two. -/

section
open Lean Meta Elab Command

/-- Doubles, `2 ^ n` calls. -/
def double : Nat → Nat → Nat
  | 0, k => k + 1
  | n + 1, k => double n (double n k)

/-- A theorem of its own for each `i`, checked by `check`. -/
def eight (check : Expr → Expr → MetaM Bool) : MetaM (List Bool) :=
  (List.range 8).mapM fun i => do
    let lhs := mkApp2 (mkConst ``double) (mkRawNatLit 6) (mkRawNatLit i)
    check (← mkEq lhs (mkRawNatLit (64 + i))) (← mkEqRefl (mkRawNatLit (64 + i)))

/--
info: without a new count: [true, false, false, false, false, false, false, false]
by the command's check: [true, true, true, true, true, true, true, true]
-/
#guard_msgs in
#eval show MetaM Unit from withOptions (maxHeartbeats.set · 5) do
  let limit := (Core.getMaxHeartbeats (← getOptions)).toUSize
  M128Verdict.countAnew
  let bare ← eight fun type value => do
    let decl := .thmDecl { name := `once, levelParams := [], type, value }
    return (← M132Fresh.checkHere (← getEnv) limit 1000 decl none).toBool
  let ours ← eight fun type value => return (← M128Verdict.auxLemma type value) matches .accepted _
  logInfo m!"without a new count: {bare}\nby the command's check: {ours}"
end

/-! ## The same requests again, with a larger limit

A stopped check leaves nothing that a second try could take for an answer. -/

/--
info: #logic_neg_confirm Cleap.Bridge.M98Client.boxes: Cleap.Bridge.M98Client.boxes.r: there is no result at this input
evidence: M19Cert.Evidence.guards (by_ 3)
The kernel checked the evidence, and no search. That the table's reply holds this evidence is not claimed, nor which other rules apply
-/
#guard_msgs in
set_option maxRecDepth 20000 in
#logic_neg_confirm (boxes.replyAny (Request.any (boxes.input 5 (slow 5001))) runBoxes) by (.guards (by_ 3)) as r
/--
error: #logic_neg_confirm: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 3
Other evidence may exist
-/
#guard_msgs in
set_option maxRecDepth 20000 in
#logic_neg_confirm (boxes.replyAny (Request.any (boxes.input 5 (slow 5001))) runBoxes) by (.guards (by_ 2)) as wrong
/--
info: #logic_neg_confirm Cleap.Bridge.M98Client.boxes: Cleap.Bridge.M98Client.boxes.again: there is no result at this input
evidence: M19Cert.Evidence.guards (by_ 2)
The kernel checked the evidence, and no search. That the table's reply holds this evidence is not claimed, nor which other rules apply
-/
#guard_msgs in
#logic_neg_confirm (boxes.replyAny (Request.any (boxes.input 5 4000)) runBoxes) by (.guards (by_ 2)) as again
/--
info: Cleap.Bridge.M98Client.boxes.r :
  M19Cert.AbsentBy boxes.negTable (boxes.input 5 (slow 5001)).env boxes.negQuery.body (M19Cert.Evidence.guards (by_ 3))
-/
#guard_msgs in
#check boxes.r
/--
info: 'Cleap.Bridge.M98Client.boxes.r' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms boxes.r
/--
info: 'Cleap.Bridge.M98Client.boxes.again' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms boxes.again

end Cleap.Bridge.M128ATests
