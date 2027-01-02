import Cleap.Bridge.M180Client
import Cleap.Bridge.M171Client
import Cleap.Bridge.M188Seek

/-!
# How each input has to change where a query has choices, for the count (step M180; PROTOCOL.md)

`m180_ask KEY ROUNDS e` prints one JSON line for the request `e`, any result of a query: what the plain fast way says, and where it says no, every input in both directions. `ROUNDS` times are taken of each, in turn.
-/

open Lean Meta Elab Command
open Cleap.Bridge Cleap.Bridge.NegFind Cleap.Bridge.NegFind.Change Cleap.Bridge.M180Nearest
open Cleap.Bridge.M98Source (Side)

namespace M180

/-- One direction. `alone` is the number of searches where each alternative is asked for its own nearest number. -/
structure Dir where
  kind : String
  n : Option Nat := none
  way : Option Nat := none
  least : Option Nat := none
  /-- The alternatives that are open. -/
  open_ : List Nat := []
  searches : List Nat := []
  searchUs : List (List Nat) := []
  alone : List Nat := []
  deriving ToJson

structure Input where
  input : Nat
  up : Dir
  less : Dir
  us : List Nat
  /-- The same text as the command's, for a query without choices. -/
  same : Option Bool := none
  deriving ToJson

structure Reply where
  said : String
  plainUs : List Nat
  inputs : List Input
  deriving ToJson

def shown (w : M180Seek.Way) : Dir := match w with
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

def reply (a : NegShow.Asked) (rounds : Nat) (compared : Bool) : MetaM Reply := do
  let mut said := ""
  let mut plainUs := []
  let mut last : Option NegFind.Reply := none
  for _ in List.range rounds do
    let (r, t) ← timed (respond a)
    plainUs := t :: plainUs
    last := match r with | .done r => some r | _ => none
    said := match r with
      | .done (.choice (.no ..)) | .done (.cases _ (.no ..)) => "no"
      | .done (.choice (.yes ..)) | .done (.cases _ (.yes ..)) => "yes"
      | .done (.direct (.no ..)) => "no"
      | .done (.direct (.yes ..)) => "yes"
      | .done (.table ..) => "table"
      | _ => "stopped"
  unless said == "no" do return ⟨said, plainUs, []⟩
  let some names ← inputNames a | throwError "no names"
  let mut inputs := []
  for i in List.range names.length do
    if compared then
      let some r := last | throwError "no reply"
      let (new, t) ← timed (M188Seek.replyText a "x" i r commandLimits)
      let some (c, _) ← M171Seek.change a i commandLimits | throwError "not read"
      let old := NegFind.withLine r.text (c.text "x")
      inputs := { input := i, up := { kind := "compared" }, less := { kind := "compared" }, us := [t], same := some (new == old) } :: inputs
      continue
    let mut one : Input := { input := i, up := { kind := "unread" }, less := { kind := "unread" }, us := [] }
    for _ in List.range rounds do
      let (r, t) ← timed (M180Seek.change a i commandLimits)
      one := { one with us := t :: one.us }
      if let some c := r then
        let put (w : M180Seek.Way) (d : Dir) (cost : List (Nat × Nat)) : Dir := { shown w with searches := cost.map (·.1), searchUs := cost.map (·.2) :: d.searchUs }
        one := { one with up := put c.more one.up c.cost.1, less := put c.less one.less c.cost.2 }
    if let some (_, _, _, qs) ← M180Seek.questions? a i then
      let alone (side : Side) := (qs side).map fun q => (M180Seek.one q commandLimits none).asked
      one := { one with up := { one.up with alone := alone .atLeast }, less := { one.less with alone := alone .atMost } }
    inputs := one :: inputs
  return ⟨said, plainUs, inputs.reverse⟩

elab "m180_ask " key:str rounds:num compared:(&" compared")? e:term : command => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
    liftTermElabM do
      let a ← NegShow.ask e findCmd
      let r ← reply a rounds.getNat compared.isSome
      IO.println s!"M180\t{(Json.mkObj [("key", key.getString), ("reply", toJson r)]).compress}"

end M180
