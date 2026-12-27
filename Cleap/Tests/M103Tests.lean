import Cleap.Bridge.NegTableGen
import Cleap.Tests.M65Tests
import Cleap.Std.Add

/-!
# Cleap.Tests.M103Tests: when a proof takes the place of the test for total inputs (step M103)

doc/trace/M103.md. `NegShow.Asked.settle?` replaces the test in `#logic_neg_show` where every input is written as a number, and nowhere else.
-/

open Lean Meta Elab Term
open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M65Reply
open Cleap.Bridge.M5Client

namespace Cleap.Tests.M103Tests

/-- An answer of the client `sum2` at this input, and whether the test is replaced. -/
def settles (input : Term) : TermElabM Bool := do
  let asked ← NegShow.ask (← `(sum2.reply (Request.value $input (.ofNat 4)) full))
  let some (settled, same) ← asked.settle? | return false
  -- The proof is about this answer and that one.
  let some (_, l, r) := (← inferType same).eq? | throwError "no equation"
  unless ← isDefEq l asked.answer do throwError "about another answer"
  unless r == settled do throwError "about another reply"
  check same
  return true

/-- A definition of the client's own. -/
def three : Source.Val .nat := .ofNat 3

/-! Written as numbers, of any size and through definitions; then successors, an unknown, and a number with an unknown part. -/

/-- info: [true, true, true]; [false, false, false] -/
#guard_msgs in
run_meta TermElabM.run' do
  let numbers ← [← `(sum2.input 2), ← `(.ofNat (10 ^ 30)), ← `(three)].mapM fun i => settles i
  let others ← [← `(.succ (.succ .nzero)), ← `(.bot), ← `(.succ .bot)].mapM fun i => settles i
  logInfo m!"{numbers}; {others}"

/-! Two inputs, one of them not a number: the test stays for both. -/

/-- The environment `three, input`, and whether it is known to be total. -/
def total (env : Term) : TermElabM Bool := do
  return (← NegShow.writtenTotal? 10 (← elabTermEnsuringType env (← elabTerm (← `(Source.Env [.nat, .nat])) none))).isSome

/-- info: [true, false, false] -/
#guard_msgs in
run_meta TermElabM.run' do
  logInfo m!"{← [← `(.cons three (.cons (.ofNat 5) .nil)), ← `(.cons three (.cons .bot .nil)), ← `(.cons .bot (.cons three .nil))].mapM total}"

/-! ## The messages

A client with an input `z` that no guard reads. Both kinds of request, with a large `z` and a large `lo`. -/

open Cleap.Std (N)

/-- `lo ≤ a ≤ b`, and `a + b` is the result. -/
@[logic] def spare : N :=
  let lo : N := free; let _z : N := free; let a : N := free; let b : N := free
  atom!(lo ≤ a) &> atom!(a ≤ b) &> Cleap.Std.add a b

#logic_graph spare public lo _z
#logic_neg_table spare rules [guardAtom, letFree, guardsClash]

def run : RunReport spare.ctx spare.L := ⟨0, defaultSchedule, 2⟩

/--
info: has a result: 4, with a = 2 and b = 2 (a witness generated from the least numbers that satisfy the guards; checked: a total value derived at the input)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show spare.replyAny (Request.any (spare.input 2 (10 ^ 30))) run

/--
info: has a result: 4, with a = 2 and b = 2 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show spare.reply (Request.value (spare.input 2 (10 ^ 30)) (.ofNat 4)) run

/--
info: has a result: 600, with a = 300 and b = 300 (a witness generated from the least numbers that satisfy the guards; checked: a total value derived at the input)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show spare.replyAny (Request.any (spare.input 300 3)) run

/--
info: has a result: 600, with a = 300 and b = 300 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show spare.reply (Request.value (spare.input 300 3) (.ofNat 600)) run

/-! Where one input isn't written as a number the test stays, and the message is the same; where one isn't total it says so, in both kinds. -/

/--
info: has a result: 4, with a = 2 and b = 2 (a witness generated from the least numbers that satisfy the guards; checked: a total value derived at the input)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show spare.replyAny (Request.any (.cons (.ofNat 7) (.cons (.succ (.succ .nzero)) .nil))) run

/--
info: has a result: 4, with a = 2 and b = 2 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show spare.reply (Request.value (.cons (.succ .nzero) (.cons (.ofNat 2) .nil)) (.ofNat 4)) run

/--
info: unattainable: no valuation of the domain has this input
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show spare.replyAny (Request.any (.cons (.succ .bot) (.cons (.ofNat 2) .nil))) run

/--
info: unattainable: no valuation of the domain has this input
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show spare.reply (Request.value (.cons .bot (.cons (.ofNat 2) .nil)) (.ofNat 4)) run

/-! ## Wrong proofs

The kernel refuses a totality proof for an unknown, and a settled answer that belongs to another request. -/

/-- info: [true, false] -/
#guard_msgs in
run_meta TermElabM.run' do
  let proof ← mkAppM ``NegSettled.written #[mkNatLit 3, mkConst ``NegSettled.written_nil]
  logInfo m!"{← [← `(.ofNat 3), ← `(.bot)].mapM fun v => do
    let statement ← elabTermAndSynthesize (← `(EnvTotal (.cons ($v : Source.Val .nat) .nil))) none
    return (← NegShow.confirms { statement, proof }) matches .ok _}"

/-- Whether the reply to one request is accepted as confirmed by the settled answer to another. -/
def borrows (mine other : Term) : TermElabM Bool := do
  let (mine, other) := (← NegShow.ask mine, ← NegShow.ask other)
  let some (settled, same) ← other.settle? | throwError "not settled"
  let shown := mkApp (← other.shown).appFn! settled
  let lit ← withOptions NegShow.options do withTransparency .all (NegShow.normal NegTableGen.readDepth shown)
  let claim ← (← NegShow.wholeClaim shown lit).about (← mine.shown) same
  return (← NegShow.confirms claim) matches .ok _

/-- info: [true, false] -/
#guard_msgs in
run_meta TermElabM.run' do
  let other ← `(sum2.reply (Request.value (sum2.input 2) (.ofNat 4)) full)
  logInfo m!"{← [other, ← `(sum2.reply (Request.value (sum2.input 1) (.ofNat 4)) full)].mapM (borrows · other)}"

/-- info: 'Cleap.Bridge.NegSettled.settled_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms NegSettled.settled_eq
/-- info: 'Cleap.Bridge.NegSettled.written' does not depend on any axioms -/
#guard_msgs in #print axioms NegSettled.written

end Cleap.Tests.M103Tests
