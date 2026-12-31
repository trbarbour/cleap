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
import Cleap.Bridge.M214Explain

/-!
# How much is excluded where the result is a sum, for the count (step M214; PROTOCOL.md)

`m214_ask KEY e` prints one JSON line for the table's answer `e`: the kind of its evidence, the words of `#logic_neg_show (explaining)`, this step's, and whether anything is said when the evidence is missing or is there twice.
`m214_time KEY ROUNDS e` prints the times of the reply, of today's explanation and of this one, in turn.
-/

open Lean Meta Elab Command
open Cleap.Bridge

namespace M214

elab "m214_ask " key:str e:term : command => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
    liftTermElabM do
      let a ← NegShow.ask e
      let (form, _) ← M177Convert.convertAnswer a
      let (old, new) := (← M191Explain.explanation a, ← M214Explain.explanation a)
      let refused ← if old == new then pure true else pure ((← M214Explain.oneText a (·.dropLast)).isNone && (← M214Explain.oneText a fun cs => cs ++ cs).isNone)
      IO.println s!"M191\t{(Json.mkObj [("key", key.getString), ("reply", Json.mkObj [("form", form), ("before", old), ("said", new), ("refused", toJson refused)])]).compress}"

def timed {α : Type} (x : TermElabM α) : TermElabM Nat := do
  let t0 ← IO.monoNanosNow
  let _ ← x
  return ((← IO.monoNanosNow) - t0) / 1000

elab "m214_time " key:str rounds:num e:term : command => do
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
        new := (← timed do M214Explain.explanation a) :: new
      IO.println s!"M191\t{(Json.mkObj [("key", key.getString), ("reply", Json.mkObj [("plainUs", toJson plain), ("oldUs", toJson old), ("newUs", toJson new)])]).compress}"

end M214
