import Cleap.Bridge.M6Client
import Cleap.Bridge.M7Client
import Cleap.Bridge.M8Client
import Cleap.Bridge.M9Client
import Cleap.Bridge.M10Client
import Cleap.Bridge.M11Client
import Cleap.Bridge.M13Client
import Cleap.Bridge.M15Client
import Cleap.Bridge.M38Client
import Cleap.Bridge.M177Client
import Cleap.Bridge.M214Client
import Cleap.Bridge.M218Client
import Cleap.Bridge.M218Explain
import Drawn

/-!
# A guard about a whole sum, for the count (step M218; PROTOCOL.md)

`m218_ask KEY e` prints one JSON line for the table's answer `e`: the kind of its evidence, the words of `#logic_neg_show (explaining)`, this step's, and whether anything is said when the evidence is missing or is there twice.
`m218_time KEY ROUNDS e` prints the times of the reply, of today's explanation and of this one, in turn.
-/

open Lean Meta Elab Command
open Cleap.Bridge

namespace M218

elab "m218_ask " key:str e:term : command => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
    liftTermElabM do
      let a ← NegShow.ask e
      let (form, _) ← M177Convert.convertAnswer a
      let (old, new) := (← M191Explain.explanation a, ← M218Explain.explanation a)
      let quiet (change : List ValRule.LineCert → List ValRule.LineCert) : TermElabM Bool := do
        if form == "alternatives" then return (← M218Explain.explained a M191Explain.certsOf change) matches .error _
        else return (← M218Explain.oneText a change).isNone
      let refused ← if old == new then pure true else pure ((← quiet (·.dropLast)) && (← quiet fun cs => cs ++ cs))
      IO.println s!"M191\t{(Json.mkObj [("key", key.getString), ("reply", Json.mkObj [("form", form), ("before", old), ("said", new), ("refused", toJson refused)])]).compress}"

def timed {α : Type} (x : TermElabM α) : TermElabM Nat := do
  let t0 ← IO.monoNanosNow
  let _ ← x
  return ((← IO.monoNanosNow) - t0) / 1000

elab "m218_time " key:str rounds:num e:term : command => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
    liftTermElabM do
      let mut plain := []
      let mut old := []
      let mut new := []
      for _ in List.range rounds.getNat do
        plain := (← timed (NegShow.answerText e)) :: plain
        let a ← NegShow.ask e
        old := (← timed do M191Explain.explanation a) :: old
        let a ← NegShow.ask e
        new := (← timed do M218Explain.explanation a) :: new
      IO.println s!"M191\t{(Json.mkObj [("key", key.getString), ("reply", Json.mkObj [("plainUs", toJson plain), ("oldUs", toJson old), ("newUs", toJson new)])]).compress}"

end M218
