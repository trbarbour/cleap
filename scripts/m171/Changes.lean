import Cleap.Bridge.M171Client

/-!
# How each input has to change, for the count (step M171; PROTOCOL.md)

`m171_ask KEY ROUNDS e` prints one JSON line for the request `e`, any result of a query: what the plain fast way says, and where it says no, every input in both directions, by step M171's reader and, where the command reads the query today, by
the command's. `ROUNDS` times are taken of each, in turn.
-/

open Lean Meta Elab Command
open Cleap.Bridge Cleap.Bridge.NegFind Cleap.Bridge.NegFind.Change

namespace M171

structure Input where
  input : Nat
  up : String
  less : String
  /-- The searches upwards and downwards. -/
  searches : Nat × Nat
  us : List Nat
  /-- The command's own words and times, where it reads the query. -/
  installed : Option (String × String) := none
  installedUs : List Nat := []
  deriving ToJson

structure Reply where
  said : String
  plainUs : List Nat
  inputs : List Input
  deriving ToJson

def shown : Way → String
  | .exactly n => s!"exactly {n}"
  | .atLeast n w => s!"atLeast {n}: {w.text}"
  | .never => "never"
  | .undecided w => s!"undecided: {w.text}"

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
      | .done (.direct (.no ..)) => "no"
      | .done (.direct (.yes ..)) => "yes"
      | .done (.table ..) => "table"
      | _ => "stopped"
  unless said == "no" do return ⟨said, plainUs, []⟩
  let some names ← inputNames a | throwError "no names"
  let plain ← isPlain a
  let mut inputs := []
  for i in List.range names.length do
    let mut one : Input := { input := i, up := "unread", less := "unread", searches := (0, 0), us := [] }
    for _ in List.range rounds do
      let (r, t) ← timed (M171Seek.change a i commandLimits)
      one := { one with us := t :: one.us }
      if let some (c, s) := r then one := { one with up := shown c.more, less := shown c.less, searches := s }
      if plain then
        let (c, t) ← timed (NegFind.Change.change a i commandLimits)
        one := { one with installed := some (shown c.more, shown c.less), installedUs := t :: one.installedUs }
    inputs := one :: inputs
  return ⟨said, plainUs, inputs.reverse⟩

elab "m171_ask " key:str rounds:num e:term : command => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
    liftTermElabM do
      let a ← NegShow.ask e findCmd
      let r ← reply a rounds.getNat
      IO.println s!"M171\t{(Json.mkObj [("key", key.getString), ("reply", toJson r)]).compress}"

end M171
