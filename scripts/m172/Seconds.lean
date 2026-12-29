import Cleap.Bridge.M172Client

/-!
# The second change, for the count (step M172; PROTOCOL.md)

`m172_ask KEY ROUNDS J B I e e'` prints one JSON line. `e` is today's request, and `e'` the same written again with `B` for input `J`. For input `I` it has step M172's answer from `e`, and the command's own from `e'`, with the times of each.
-/

open Lean Meta Elab Command
open Cleap.Bridge Cleap.Bridge.NegFind Cleap.Bridge.NegFind.Change Cleap.Bridge.M172Fixed Cleap.Bridge.M172Seek

namespace M172

structure Reply where
  /-- Today's request: `no`, `yes`, … -/
  said : String
  up : String := ""
  less : String := ""
  us : List Nat := []
  /-- The request written again: its own reply, and where that is no, how input `I` has to change. -/
  again : String := ""
  againUp : String := ""
  againLess : String := ""
  againUs : List Nat := []
  deriving ToJson

def shown : Way → String
  | .exactly n => s!"exactly {n}"
  | .atLeast n w => s!"atLeast {n}: {w.text}"
  | .never => "never"
  | .undecided w => s!"undecided: {w.text}"

def said : M144Stops.Reply → String
  | .done (.direct (.no ..)) => "no"
  | .done (.direct (.yes ..)) => "yes"
  | .done (.table ..) => "table"
  | _ => "stopped"

def timed {α : Type} (x : MetaM α) : MetaM (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let r ← x
  return (r, ((← IO.monoNanosNow) - t0) / 1000)

def reply (a a' : NegShow.Asked) (g : Given) (i rounds : Nat) : MetaM Reply := do
  let mut r : Reply := { said := said (← respond a) }
  unless r.said == "no" do return r
  for _ in List.range rounds do
    let (s, t) ← timed (second a g i commandLimits)
    r := match s with
      | .enough => { r with up := "enough", less := "enough", us := t :: r.us }
      | .change c => { r with up := shown c.more, less := shown c.less, us := t :: r.us }
    -- Written again, the whole reply is computed first, as a user would get it.
    let ((x, c), t) ← timed do
      let x := said (← respond a')
      return (x, ← if x == "no" then some <$> NegFind.Change.change a' i commandLimits else pure none)
    r := { r with again := x, againUp := (c.map (shown ·.more)).getD "", againLess := (c.map (shown ·.less)).getD "", againUs := t :: r.againUs }
  return r

elab "m172_ask " key:str rounds:num j:num b:num i:num e:term:max e':term:max : command => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
    liftTermElabM do
      let r ← reply (← NegShow.ask e findCmd) (← NegShow.ask e' findCmd) ⟨j.getNat, b.getNat⟩ i.getNat rounds.getNat
      IO.println s!"M172\t{(Json.mkObj [("key", key.getString), ("reply", toJson r)]).compress}"

end M172
