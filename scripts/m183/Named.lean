import Cleap.Bridge.M172Client
import Cleap.Bridge.M183Client

/-!
# The second change where a query names its sums, for the count (step M183; PROTOCOL.md)

`m183_ask KEY ROUNDS J B I e e'` prints one JSON line. `e` is today's request, and `e'` the same written again with `B` for input `J`. For input `I` it has step M183's answer from `e`, step M172's where that reads the query, and the command's own from `e'`,
with the times of each.
-/

open Lean Meta Elab Command
open Cleap.Bridge Cleap.Bridge.NegFind Cleap.Bridge.NegFind.Change Cleap.Bridge.M172Fixed Cleap.Bridge.M172Seek

namespace M183

/-- `yes`, `no` or another word for the reply, and the two directions. -/
structure Said where
  said : String := ""
  up : String := ""
  less : String := ""
  us : List Nat := []
  deriving ToJson

structure Reply where
  /-- Today's request: `no`, `yes`, … -/
  today : String
  new : Said := {}
  /-- Step M172's reader, for a plain list of guards. -/
  old : Option Said := none
  /-- The request written again: its own reply, and where that is no, how input `I` has to change. -/
  again : Said := {}
  /-- The line of the request written again is the new one without "with x = b: " and without the remark on two equal distances. -/
  line : Bool := true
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

def Said.second (us : List Nat) : Option Second → Said
  | none => ⟨"unread", "unread", "unread", us⟩
  | some .enough => ⟨"second", "enough", "enough", us⟩
  | some (.change c) => ⟨"second", shown c.more, shown c.less, us⟩

def reply (a a' : NegShow.Asked) (g : Given) (i rounds : Nat) : MetaM Reply := do
  let mut r : Reply := { today := said (← respond a) }
  unless r.today == "no" do return r
  let plain ← isPlain a
  for _ in List.range rounds do
    let (s, t) ← timed (M183Seek.second a g i commandLimits)
    r := { r with new := .second (t :: r.new.us) s }
    if plain then
      let (o, t) ← timed (M172Seek.second a g i commandLimits)
      r := { r with old := some (.second (t :: (r.old.map (·.us)).getD []) (some o)) }
    -- Written again, the whole reply is computed first, as a user would get it.
    let ((x, c), t) ← timed do
      let x := said (← respond a')
      return (x, ← if x == "no" then M171Seek.change a' i commandLimits else pure none)
    r := { r with again := ⟨x, (c.map (shown ·.1.more)).getD "", (c.map (shown ·.1.less)).getD "", t :: r.again.us⟩ }
    let text := (s.map (·.text "x" g.b "y")).getD ""
    r := { r with line := match c with
      | some (c, _) => text == s!"with x = {g.b}: {c.text "y"}" || text == s!"with x = {g.b}: {c.text "y"}. Both are equally far"
      | none => x == "yes" && text == s!"with x = {g.b}: no change of y is needed" }
  return r

elab "m183_ask " key:str rounds:num j:num b:num i:num e:term:max e':term:max : command => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
    liftTermElabM do
      let r ← reply (← NegShow.ask e findCmd) (← NegShow.ask e' findCmd) ⟨j.getNat, b.getNat⟩ i.getNat rounds.getNat
      IO.println s!"M183\t{(Json.mkObj [("key", key.getString), ("reply", toJson r)]).compress}"

end M183
