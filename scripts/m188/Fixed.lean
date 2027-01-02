import Cleap.Bridge.M188Client
import Cleap.Bridge.M188Seek
import Cleap.Bridge.M171Client

/-!
# How each input has to change for one requested number, for the count (step M188; PROTOCOL.md)

`m188_ask KEY ROUNDS e` prints one JSON line for the request `e` for one value: what the plain fast way says, and where it says no, every input in both directions. `ROUNDS` times are taken of each, in turn.
-/

open Lean Meta Elab Command
open Cleap.Bridge Cleap.Bridge.NegFind Cleap.Bridge.NegFind.Change

namespace M188

/-- One direction. -/
structure Dir where
  kind : String
  n : Option Nat := none
  way : Option Nat := none
  least : Option Nat := none
  /-- The alternatives that are open. -/
  open_ : List Nat := []
  searches : List Nat := []
  deriving ToJson

structure Input where
  input : Nat
  up : Dir
  less : Dir
  us : List Nat
  deriving ToJson

structure Reply where
  said : String
  plainUs : List Nat
  inputs : List Input
  deriving ToJson

def shown (w : M180Seek.Way) (cost : List (Nat × Nat)) : Dir := { of w with searches := cost.map (·.1) }
where of : M180Seek.Way → Dir
  | .answer (.exactly n w) _ => { kind := "exactly", n, way := w }
  | .answer (.enough n w l) ss => { kind := "enough", n, way := w, least := l, open_ := ss.map (·.1) }
  | .answer (.atLeast n) ss => { kind := "atLeast", least := n, open_ := ss.map (·.1) }
  | .answer .never _ => { kind := "never" }
  | .undecided ss => { kind := "undecided", open_ := ss.map (·.1) }
  | .lost w => { kind := s!"lost: {w.text}" }

def timed {α : Type} (x : MetaM α) : MetaM (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let r ← x
  return (r, ((← IO.monoNanosNow) - t0) / 1000)

def reply (a : NegShow.Asked) (rounds : Nat) : MetaM Reply := do
  let mut said := ""
  let mut plainUs := []
  for _ in List.range rounds do
    let (r, t) ← timed (respond a)
    plainUs := t :: plainUs
    said := match r with
      | .done (.choice (.excluded ..)) | .done (.cases _ (.excluded ..)) | .done (.direct (.no ..)) => "no"
      | .done (.choice (.yes ..)) | .done (.cases _ (.yes ..)) | .done (.direct (.yes ..)) => "yes"
      | .done (.table ..) => "table"
      | _ => "stopped"
  unless said == "no" do return ⟨said, plainUs, []⟩
  let some names ← inputNames a | throwError "no names"
  let mut inputs := []
  for i in List.range names.length do
    let mut one : Input := { input := i, up := { kind := "unread" }, less := { kind := "unread" }, us := [] }
    for _ in List.range rounds do
      let (r, t) ← timed do
        let some w ← M188Seek.Wanted.of a | throwError "no value"
        M188Seek.change w i commandLimits
      one := { one with us := t :: one.us }
      if let some c := r then one := { one with up := shown c.more c.cost.1, less := shown c.less c.cost.2 }
    inputs := one :: inputs
  return ⟨said, plainUs, inputs.reverse⟩

elab "m188_ask " key:str rounds:num e:term : command => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
    liftTermElabM do
      let a ← NegShow.ask e findCmd
      let r ← reply a rounds.getNat
      IO.println s!"M188\t{(Json.mkObj [("key", key.getString), ("reply", toJson r)]).compress}"

end M188
