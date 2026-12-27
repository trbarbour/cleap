import Cleap.Bridge.M115Parts
import Requests

/-!
# `#logic_neg_show` as it is, and with a proof for the inputs that are written as numbers (step M115, private to this directory)

`m115_ways "KEY" ANSWER` says how many parts of a request's inputs are written as numbers, and how many are tested.
`m115_both ROUND "KEY" ANSWER` makes the command's message as it is and with the smaller test, in an order that turns with the round. A line has the round, the key, microseconds as it is and with the smaller test, each from the elaboration of the
answer to the message, Lean's heartbeats for both (small allocations, also the kernel's), and what came of both: the start of the message, which must be the same unless the command gives up.
-/

open Lean Elab Command
open Cleap.Bridge
open Cleap.Source (Val Env)

namespace M115

/-- A number that isn't written as one: successors, as many as asked for. -/
def up : Nat → Val .nat
  | 0 => .nzero
  | n + 1 => .succ (up n)

elab "m115_ways " key:str e:term : command => Command.withScope (fun s => { s with opts := NegShow.options s.opts }) <| liftTermElabM do
  let asked ← NegShow.ask e
  let env ← asked.env
  let found ← M115Parts.parts NegTableGen.readDepth env
  -- Numbers and tested parts, also inside pairs and under successors.
  let rec count : Nat → Expr → Nat × Nat
    | n + 1, p =>
      if p.isAppOf ``M115Parts.Parts.cons || p.isAppOf ``M115Parts.Part.pair then
        let ((a, b), (c, d)) := (count n p.appFn!.appArg!, count n p.appArg!)
        (a + c, b + d)
      else if p.isAppOf ``M115Parts.Part.succ then count n p.appArg!
      else if p.isAppOf ``M115Parts.Part.number then (1, 0)
      else if p.isAppOf ``M115Parts.Parts.nil then (0, 0)
      else (0, 1)
    | 0, _ => (0, 1)
  let (a, b) := count 1000 found.parts
  IO.println s!"WAYS\t{key.getString}\t{a}\t{b}\t{(← asked.settle?).isSome}\t{(← M115Parts.mix? asked).isSome}"

/-- A message, with its time and heartbeats. -/
def clocked (x : Term.TermElabM String) : CommandElabM (String × Nat × Nat) := do
  let h ← (IO.getNumHeartbeats : BaseIO Nat)
  let t ← (IO.monoNanosNow : BaseIO Nat)
  let r ← liftTermElabM (tryCatchRuntimeEx x fun x => return s!"FAILED {← x.toMessageData.toString}")
  return (r, ((← (IO.monoNanosNow : BaseIO Nat)) - t) / 1000, (← (IO.getNumHeartbeats : BaseIO Nat)) - h)

elab "m115_both " round:num key:str e:term : command => Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  let old := clocked (NegShow.answerText e)
  let new := clocked (M115Parts.answerText e)
  let even := round.getNat % 2 == 0
  let first ← if even then old else new
  let second ← if even then new else old
  let ((a, s, i), (b, t, j)) := if even then (first, second) else (second, first)
  unless a == b || a.startsWith "FAILED" do throwError "{key.getString}: two messages:\n{a}\n---\n{b}"
  let start (x : String) : String := (x.takeWhile (· != '\n')).toString
  IO.println s!"RUN\t{round.getNat}\t{key.getString}\t{s}\t{t}\t{i}\t{j}\t{start a}\t{start b}"

end M115
