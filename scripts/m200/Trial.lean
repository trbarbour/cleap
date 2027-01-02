import Cleap.Bridge.M171Client
import Cleap.Bridge.M180Client
import Cleap.Bridge.M183Client
import Cleap.Bridge.M200Client
import Cleap.Bridge.M200Seek
import Cleap.Bridge.NegFind

/-!
# One question about a second change, and the request written again (step M200)

`m200 KEY MODE j b i e e'` prints a line of JSON: once input `j` is `b`, how does input `i` have to change in the request `e`? `e'` is `e` with `b` in it. Inputs are counted from the last one. MODE is `check`, with the question the other way round and step M183's line, or `time`.
-/

open Lean Meta Elab Command

namespace M200

open Cleap.Bridge Cleap.Bridge.NegFind Cleap.Bridge.M200Seek
open Cleap.Bridge.M172Fixed (Given)
open Cleap.Bridge.M180Seek (Way)

/-- `x` on a new thread, which has a count of its own. -/
def alone {α : Type} (x : CommandElabM α) : CommandElabM α := do
  let (ctx, s) := (← read, ← get)
  match ← IO.wait (← IO.asTask (((x ctx).run' s).toIO fun _ => .userError "an error outside the command") (prio := .dedicated)) with
  | .ok a => return a
  | .error e => throwError e.toString

def nat (x : Option Nat) : Json := x.elim .null toJson

def way (w : Way) : Json :=
  let said (kind : String) (n least by_ : Option Nat) (stops : List (Nat × Why)) : Json := Json.mkObj [("kind", kind), ("n", nat n), ("least", nat least), ("way", nat by_), ("open_", toJson (stops.map (·.1)))]
  match w with
  | .answer (.exactly n w) ss => said "exactly" n none w ss
  | .answer (.enough n w l) ss => said "enough" n l w ss
  | .answer (.atLeast l) ss => said "atLeast" none l none ss
  | .answer .never ss => said "never" none none none ss
  | .undecided ss => said "undecided" none none none ss
  | .lost w => said s!"lost: {w.text}" none none none []

def secondJson (s : Option Second) : Json := match s with
  | none => "unread"
  | some (.enough w n) => Json.mkObj [("enough", toJson [w, n])]
  | some (.change c unread) => Json.mkObj [("today", toJson c.today), ("ways", toJson c.ways), ("up", way c.more), ("less", way c.less), ("unread", toJson unread), ("searches", toJson ((c.cost.1 ++ c.cost.2).map (·.1)))]

def exacts : Option Second → List Nat
  | some (.change c _) => (exact? c.more).toList ++ (exact? c.less).toList
  | _ => []

def said : M144Stops.Reply → String
  | .done (.direct (.yes ..)) | .done (.choice (.yes ..)) | .done (.cases _ (.yes ..)) => "yes"
  | .done (.table ..) => "table"
  | .done _ => "no"
  | _ => "stopped"

def timed {α : Type} (x : MetaM α) : MetaM (α × Nat) := do
  Meta.resetCache
  let t0 ← IO.monoNanosNow
  let r ← x
  return (r, ((← IO.monoNanosNow) - t0) / 1000)

def answer (check : Bool) (j b i : Nat) (e e' : Term) : CommandElabM Json := do
  withScope (fun s => { s with opts := NegShow.options s.opts }) do
    liftTermElabM do
      let (a, a') := (← NegShow.ask e findCmd, ← NegShow.ask e' findCmd)
      let some names ← Change.inputNames a | throwError "no names"
      let (some x, some y) := (names[j]?, names[i]?) | throwError "no such input"
      let today ← respond a
      let (s, us) ← timed (M200Seek.second a ⟨j, b⟩ i commandLimits)
      let (again, vs) ← timed do
        let r ← respond a'
        return (r, ← match r with | .done r => M188Seek.replyText a' (toString y) i r commandLimits | _ => pure "stopped")
      let line := (s.map (·.text (toString x) b (toString y))).getD ""
      let base := [("today", toJson (said today)), ("names", toJson [toString x, toString y]), ("said", secondJson s), ("line", toJson line), ("us", toJson [us, vs]), ("again", toJson [said again.1, again.2])]
      unless check do return Json.mkObj base
      let back ← (exacts s).mapM fun n => return Json.mkObj [("at", toJson n), ("said", secondJson (← M200Seek.second a ⟨i, n⟩ j commandLimits))]
      let old ← match s with
        | some (.enough _ 1) | some (.change { ways := 1, .. } _) => return Json.mkObj (base ++ [("back", toJson back), ("m183", toJson (((← M183Seek.second a ⟨j, b⟩ i commandLimits).map (·.text (toString x) b (toString y))).getD ""))])
        | _ => pure []
      return Json.mkObj (base ++ [("back", toJson back)] ++ old)

end M200

elab "m200 " key:str mode:ident j:num b:num i:num e:term:max e':term:max : command => do
  let r ← M200.alone (M200.answer (mode.getId == `check) j.getNat b.getNat i.getNat e e')
  IO.println s!"M200\t{((Json.mkObj [("key", key.getString)]).mergeObj r).compress}"
