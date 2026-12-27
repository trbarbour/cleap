import Cleap.Bridge.M131Route
import Mixed

/-!
# Step M103's proof, then step M115's mix, then the test: the way of each request, and times (step M131, private to this directory)

`m131_route "KEY" ANSWER` prints the way that an answer takes, what its inputs are made of (inputs, numbers, numbers in pairs, tested unknowns, other tested parts), and the time to look for the proof and for the mix, in microseconds.
`m131_both ROUND "KEY" ANSWER` makes the command's message as it is and by the three ways, right after each other, in an order that turns with the round. A line has the round, the key, microseconds for both, Lean's heartbeats for both, and the start of both messages, which must be the
same unless the command gives up. `m131_null` does the same with the command as it is in both places. The cases of step M115 use its `M115.up`.
-/

open Lean Elab Command
open Cleap.Bridge

namespace M131

def timed {α : Type} (x : MetaM α) : MetaM (α × Nat) := do
  let t ← (IO.monoNanosNow : BaseIO Nat)
  let r ← x
  return (r, ((← (IO.monoNanosNow : BaseIO Nat)) - t) / 1000)

elab "m131_route " key:str e:term : command => Command.withScope (fun s => { s with opts := NegShow.options s.opts }) <| liftTermElabM do
  let a ← NegShow.ask e
  let (_, t) ← timed (M131Route.attempt a (·.settle?))
  let (_, u) ← timed (M131Route.attempt a M115Parts.mix?)
  let l ← M131Route.leavesOf a
  IO.println s!"ROUTE\t{key.getString}\t{(← M131Route.route a).1.text}\t{l.inputs}\t{l.numbers}\t{l.inPairs}\t{l.unknowns}\t{l.others}\t{t}\t{u}"

/-- One round of the command as it is against `way`. -/
def compare (way : Term → Term.TermElabM String) (round : TSyntax `num) (key : TSyntax `str) (e : Term) : CommandElabM Unit := Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  let old := M115.clocked (NegShow.answerText e)
  let new := M115.clocked (way e)
  let even := round.getNat % 2 == 0
  let first ← if even then old else new
  let second ← if even then new else old
  let ((a, s, i), (b, t, j)) := if even then (first, second) else (second, first)
  unless a == b || a.startsWith "FAILED" do throwError "{key.getString}: two messages:\n{a}\n---\n{b}"
  let start (x : String) : String := (x.takeWhile (· != '\n')).toString
  IO.println s!"RUN\t{round.getNat}\t{key.getString}\t{s}\t{t}\t{i}\t{j}\t{start a}\t{start b}"

elab "m131_both " round:num key:str e:term : command => compare M131Route.answerText round key e
elab "m131_null " round:num key:str e:term : command => compare NegShow.answerText round key e

end M131
