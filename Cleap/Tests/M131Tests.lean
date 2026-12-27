import Cleap.Bridge.M131Route
import Cleap.Tests.M115Tests

/-!
# Cleap.Tests.M131Tests: step M103's proof, then step M115's mix, then the test (step M131)

doc/trace/M131.md. For each kind of input: which way its answer takes, what the input is made of, and that the message is the command's. The queries are those of step M115's tests and of the tutorial.
-/

open Lean Meta Elab Term Command
open Cleap.Source (Val Env)
open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M131Route
open Cleap.Tests.M115Tests

namespace Cleap.Tests.M131Tests

/-- The way, the leaves and the message of an answer. The message is compared with the command's, unless the command gives up (`alone`). -/
def shown (alone : Bool) (e : Term) : TermElabM MessageData := do
  let a ← NegShow.ask e
  let (way, found) ← route a
  if let some (reply, same) := found then
    check same
    let some (_, l, r) := (← inferType same).eq? | throwError "no equation"
    unless ← isDefEq l a.answer do throwError "about another answer"
    unless r == reply do throwError "about another reply"
  let new ← answerText e
  unless alone do
    let old ← NegShow.answerText e
    unless old == new do throwError "two messages:\n{old}\n{new}"
  let l ← leavesOf a
  return m!"{way.text}; {l.inputs} inputs: {l.numbers} numbers, {l.inPairs} in pairs, {l.unknowns} unknowns, {l.others} others\n{new.takeWhile (· != '\n')}"

elab "way " e:term : command => Command.withScope (fun s => { s with opts := NegShow.options s.opts }) <| liftTermElabM do logInfo (← shown false e)
elab "way_alone " e:term : command => Command.withScope (fun s => { s with opts := NegShow.options s.opts }) <| liftTermElabM do logInfo (← shown true e)

/-! ## Every input is a number: step M103's proof -/

/--
info: proof; 2 inputs: 2 numbers, 0 in pairs, 0 unknowns, 0 others
has a result: 4, with a = 2 and b = 2 (a witness generated from the least numbers that satisfy the guards; checked: a total value derived at the input)
-/
#guard_msgs in
way spare.replyAny (Request.any (.cons (.ofNat (10 ^ 30)) (.cons (.ofNat 2) .nil))) run

/-! ## Some are: the mix -/

/--
info: mix; 2 inputs: 1 numbers, 0 in pairs, 0 unknowns, 1 others
has a result: 2, with a = 1 and b = 1 (a witness generated from the least numbers that satisfy the guards; checked: a total value derived at the input)
-/
#guard_msgs in
way spare.replyAny (Request.any (.cons (.ofNat 7) (.cons (.succ .nzero) .nil))) run
/--
info: mix; 2 inputs: 1 numbers, 0 in pairs, 0 unknowns, 1 others
unattainable: no valuation of the domain has this input
-/
#guard_msgs in
way_alone spare.replyAny (Request.any (.cons (.ofNat (10 ^ 30)) (.cons (.succ .bot) .nil))) run

/-! A pair is never step M103's, even if both of its numbers are written as numbers. -/

open R1Client in
/--
info: mix; 1 inputs: 0 numbers, 2 in pairs, 0 unknowns, 0 others
certified: no result at this input, by the rule guardProjAtom (tree guardProjAtom; witnessed at the canonical valuation of the input)
-/
#guard_msgs in
way G4Tutorial.qa.reply (.make (.pair (.ofNat 0) (.ofNat 7)) (.pair (.ofNat 0) (.ofNat 7))) round1
open R1Client in
/--
info: mix; 1 inputs: 0 numbers, 1 in pairs, 1 unknowns, 0 others
unattainable: no valuation of the domain has this input
-/
#guard_msgs in
way G4Tutorial.qa.reply (.make (.pair .bot (.ofNat 7)) (.pair (.ofNat 0) (.ofNat 7))) round1

/-! ## None is: the test -/

/--
info: test; 2 inputs: 0 numbers, 0 in pairs, 1 unknowns, 1 others
unattainable: no valuation of the domain has this input
-/
#guard_msgs in
way spare.replyAny (Request.any (.cons shut (.cons .bot .nil))) run
open R1Client in
/--
info: test; 1 inputs: 0 numbers, 0 in pairs, 0 unknowns, 1 others
unattainable: no valuation of the domain has this input
-/
#guard_msgs in
way G4Tutorial.qa.reply (.make (.pair (.succ .nzero) .bot) (.pair (.ofNat 0) (.ofNat 7))) round1

/-! ## A way that fails is not taken -/

/-- info: [true, true] -/
#guard_msgs in
run_meta TermElabM.run' do
  let a ← NegShow.ask (← `(spare.replyAny (Request.any (.cons (.ofNat 7) (.cons (.succ .nzero) .nil))) run))
  logInfo m!"{[(← attempt a fun _ => throwError "no").isNone, (← attempt a fun _ => throwMaxRecDepthAt .missing).isNone]}"

end Cleap.Tests.M131Tests
