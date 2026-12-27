import Probe
import Cleap.Bridge.M144Stops

/-! # What the runs of step M144 need beside step M135's `Probe` -/

open Lean Elab Command Cleap.Bridge

/-- `#m144_find` with a search that may do nothing, as `m135_table` is for `#logic_neg_find`. -/
elab "m144_table " e:term : command =>
  withScope (fun s => { s with opts := NegShow.options s.opts }) do
    liftTermElabM do (← M144Stops.reply (← NegShow.ask e M144Stops.findCmd) { NegFind.limits with rounds := 0 }).say

/-- `m144_beats KEY e`: the thousands of heartbeats that the two replies use, one after the other and then the other way round. They don't depend on the machine. -/
elab "m144_beats " key:str e:term : command =>
  withScope (fun s => { s with opts := NegShow.options s.opts }) do
    let a ← liftTermElabM (NegShow.ask e)
    let beats (x : MetaM Unit) : CommandElabM Nat := liftTermElabM do
      let h ← IO.getNumHeartbeats
      x
      return ((← IO.getNumHeartbeats) - h) / 1000
    let old := beats do discard <| NegFind.reply a
    let new := beats do discard <| M144Stops.reply a
    IO.println s!"BEATS\t{key.getString}\t{← old}\t{← new}\t{← new}\t{← old}"
