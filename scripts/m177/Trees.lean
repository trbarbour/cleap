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

/-!
# Converted evidence, for the count (step M177; PROTOCOL.md)

`m177_ask KEY ROUNDS e` prints one JSON line: the form of the evidence in the table's answer `e`, why it isn't converted, or what its tree excludes.
-/

open Lean Meta Elab Command
open Cleap.Bridge Cleap.Bridge.M177Tree Cleap.Bridge.M177Convert Cleap.Bridge.M177Client

namespace M177

structure Reply where
  form : String
  why : String := ""
  scope : String := ""
  /-- The shown guards, from 0. -/
  shown : List Nat := []
  nodes : Nat := 0
  leaves : Nat := 0
  depth : Nat := 0
  us : List Nat := []
  deriving ToJson

def scopeText : M168Split.Joint → String
  | .every => "every"
  | .upTo => "upTo"
  | .from => "from"
  | .only => "only"

def reply (a : NegShow.Asked) : MetaM Reply := do
  let (form, r) ← convertAnswer a
  return match r with
    | .error (.why w) => { form, why := w.text }
    | .error (.refused r) => { form, why := "refused: " ++ r.text }
    | .error .kernel => { form, why := "refused: by the kernel" }
    | .ok c =>
      let (scope, shown) := match c.says with
        | .value x => (scopeText x.scope, x.shown.guards)
        | .nothing x => ("every", x.shown)
      { form, scope, shown, nodes := c.nodes, leaves := size c.tree, depth := depth c.tree }

elab "m177_ask " key:str rounds:num e:term : command => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
    liftTermElabM do
      let a ← NegShow.ask e `logic_m177
      let mut us := #[]
      let mut r : Reply := { form := "" }
      for _ in List.range rounds.getNat do
        let t0 ← IO.monoNanosNow
        r ← reply a
        us := us.push (((← IO.monoNanosNow) - t0) / 1000)
      IO.println s!"M177\t{(Json.mkObj [("key", key.getString), ("reply", toJson { r with us := us.toList })]).compress}"

end M177
