import Cleap.Bridge.M172Client
import Cleap.Bridge.M183Client
import Cleap.Bridge.M192Client

/-!
# The second change by either reader, for the count (step M192; PROTOCOL.md)

`m192_ask KEY ROUNDS J B I e e'` prints one JSON line. `e` is today's request, and `e'` the same written again with `B` for input `J`. For input `I` it has step M192's answer from `e` and which reader gave it, each reader's own, the installed command's from `e'`,
and the times of each. The three readers take turns to go first.
-/

open Lean Meta Elab Command
open Cleap.Bridge Cleap.Bridge.NegFind Cleap.Bridge.NegFind.Change Cleap.Bridge.M172Fixed Cleap.Bridge.M172Seek

namespace M192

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
  /-- Step M192's reader that was used, or why there is none. -/
  reader : String := ""
  new : Said := {}
  /-- Step M172's, where it takes the query. -/
  plain : Option Said := none
  /-- Step M183's. -/
  named : Said := {}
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

/-- What Lean remembers of earlier reductions is dropped first. Otherwise the search that goes first would do the reading for the others. -/
def timed {α : Type} (x : MetaM α) : MetaM (α × Nat) := do
  Meta.resetCache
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
  for round in List.range rounds do
    for turn in List.range 3 do
      match (round + turn) % 3 with
      | 0 =>
        let (o, t) ← timed (M192Seek.second a g i commandLimits)
        let us := t :: r.new.us
        r := match o with
          | .read x s => { r with reader := if x = .plain then "plain" else "named", new := .second us (some s) }
          | .unsupported u => { r with reader := u.text "y", new := .second us none }
      | 1 => if plain then
          let (s, t) ← timed (M172Seek.second a g i commandLimits)
          r := { r with plain := some (.second (t :: (r.plain.map (·.us)).getD []) (some s)) }
      | _ =>
        let (s, t) ← timed (M183Seek.second a g i commandLimits)
        r := { r with named := .second (t :: r.named.us) s }
  let text := (← M192Seek.second a g i commandLimits).text "x" g.b "y"
  let x := said (← respond a')
  let c ← if x == "no" then M171Seek.change a' i commandLimits else pure none
  r := { r with again := ⟨x, (c.map (shown ·.1.more)).getD "", (c.map (shown ·.1.less)).getD "", []⟩ }
  return { r with line := match c with
    | some (c, _) => text == s!"with x = {g.b}: {c.text "y"}" || text == s!"with x = {g.b}: {c.text "y"}. Both are equally far"
    | none => x == "yes" && text == s!"with x = {g.b}: no change of y is needed" }

elab "m192_ask " key:str rounds:num j:num b:num i:num e:term:max e':term:max : command => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
    liftTermElabM do
      let r ← reply (← NegShow.ask e findCmd) (← NegShow.ask e' findCmd) ⟨j.getNat, b.getNat⟩ i.getNat rounds.getNat
      IO.println s!"M192\t{(Json.mkObj [("key", key.getString), ("reply", toJson r)]).compress}"

end M192
