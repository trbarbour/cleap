import Cleap.Bridge.NegTableGen
import Requests

/-!
# `#logic_neg_show` with the test for total inputs, and with the proof in its place (step M103, private to this directory)

`m103_command ROUND KEY ANSWER` makes the command's message both ways, in an order that turns with the round. A line has the round, the key, microseconds with the test and with the proof, each from the
elaboration of the answer to the message, and Lean's heartbeats for both: small allocations, also the kernel's. The two messages must be the same.

`m103_large WAY KIND LO Z` makes the message for step M91's request `sum` at these inputs, for `"any"` result or for the `"value"` `2 LO`, in one way: `"test"` or `"proof"`.
-/

open Lean Elab Command
open Cleap.Bridge

namespace M103

def clocked (x : Term.TermElabM String) : CommandElabM (String × Nat × Nat) := do
  let h ← (IO.getNumHeartbeats : BaseIO Nat)
  let t ← (IO.monoNanosNow : BaseIO Nat)
  let r ← liftTermElabM x
  return (r, ((← (IO.monoNanosNow : BaseIO Nat)) - t) / 1000, (← (IO.getNumHeartbeats : BaseIO Nat)) - h)

elab "m103_command " round:num key:str e:term : command => Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  let test := clocked do (← NegShow.ask e).text none
  let proof := clocked (NegShow.answerText e)
  let even := round.getNat % 2 == 0
  let first ← if even then test else proof
  let second ← if even then proof else test
  let ((a, s, i), (b, t, j)) := if even then (first, second) else (second, first)
  unless a == b do throwError "{key.getString}: two messages:\n{a}\n---\n{b}"
  IO.println s!"RUN\t{round.getNat}\t{key.getString}\t{s}\t{t}\t{i}\t{j}"

elab "m103_large " way:str kind:str lo:num z:num : command => Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  let e : Term ← if kind.getString == "any" then `(M91.sum.replyAny (NegTable.Request.any (M91.sum.input $lo $z)) M91.sum.run)
    else `(M91.sum.reply (NegTable.Request.value (M91.sum.input $lo $z) (.ofNat (2 * $lo))) M91.sum.run)
  let t ← (IO.monoNanosNow : BaseIO Nat)
  let text ← liftTermElabM (tryCatchRuntimeEx (if way.getString == "test" then do (← NegShow.ask e).text none else NegShow.answerText e) fun x => x.toMessageData.toString)
  let t := ((← (IO.monoNanosNow : BaseIO Nat)) - t) / 1000
  IO.println s!"LARGE\t{way.getString}\t{kind.getString}\t{lo.getNat}\t{z.getNat}\t{t}\t{text.takeWhile (· != '\n')}"

end M103
