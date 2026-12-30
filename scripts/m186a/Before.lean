import Cleap.Bridge.M186Shares
import Named
import Names

/-! `#m186a_before e`: `#logic_neg_find` with an equal part of the time for each alternative, as it was before step M186A. This is step M186's private copy, whose notes nobody reads. -/

open Lean Elab Cleap.Bridge in
elab "#m186a_before " e:term : command =>
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do
    Command.liftTermElabM do (← M186Shares.respond M186Policy.equal (fun _ => pure ()) (← NegShow.ask e NegFind.findCmd)).say NegFind.findCmd
