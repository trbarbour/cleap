import Cleap.Bridge.M171Client
import Cleap.Bridge.M188Client
import Cleap.Bridge.M188Seek
import Cleap.Bridge.NegFind
import Cleap.Bridge.M198Client
import Cleap.Bridge.M198Seek

/-!
# One request, with the command's line and the intervals of each input (step M198)

`m198 KEY "SETTINGS" MODE e` prints a line of JSON for each setting and each input. Each runs on a thread of its own, with the command's options. The plain reply has the command's limits, and the change those of the setting. MODE is
`trace`, where every stopped question is searched once more with **counters that the search doesn't have** (step M194), or `time`.
-/

open Lean Meta Elab Command

namespace M198

open Cleap.Bridge Cleap.Bridge.NegFind Cleap.Bridge.M198Seek
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M92Joint
open Cleap.Bridge.M194Words
open Cleap.Bridge.M98Source (Side)
open Cleap.Bridge.M167Seek (Question)

/-- `x` on a new thread, which has a count of its own. -/
def alone {α : Type} (x : CommandElabM α) : CommandElabM α := do
  let (ctx, s) := (← read, ← get)
  match ← IO.wait (← IO.asTask (((x ctx).run' s).toIO fun _ => .userError "an error outside the command") (prio := .dedicated)) with
  | .ok a => return a
  | .error e => throwError e.toString

def setting : String → Limits
  | "steps4" => { commandLimits with pivots := 4 }
  | "bits4" => { commandLimits with caps := { commandLimits.caps with table := 4 } }
  | "rounds1" => { commandLimits with rounds := 1, divisors := 0 }
  | _ => commandLimits

/-! ## The counters of step M194 -/

structure Tables where
  steps : Nat := 0
  bits : Nat := 0

structure Sums where
  cuts : Nat := 0

def counters : Notes Tables Sums where
  start t s := { s with bits := max s.bits (M57Bits.Tab.size t) }
  op o s := { steps := s.steps + (if o matches .pivot .. then 1 else 0), bits := max s.bits o.need }
  event e s := match e with
    | .sum (.cut _) .. => { s with cuts := s.cuts + 1 }
    | _ => s

def barrier : M135Miss.Barrier → Json
  | .divisor l => toJson [if l.cause matches .exhausted then "divisions" else "skipped"]
  | .rounds => toJson ["rounds"]
  | .steps => toJson ["steps"]
  | .facts => toJson ["facts"]
  | .archive => toJson ["archive"]
  | .table h => Json.arr #["table", toJson (bits? h)]
  | .sum w => Json.arr #["sum", toJson w.bits]
  | .final b => Json.arr #["final", toJson b]
  | .replay b => Json.arr #["replay", toJson b]
  | .error _ => toJson ["error"]

def half {n : Nat} {gs : List Con} {σ : Type} (facts lines : σ → Nat) (p : Part n gs σ Tables Sums) : Json :=
  Json.mkObj [("rounds", toJson p.ending.rounds), ("stepsLeft", toJson p.ending.pivots), ("divisionsLeft", toJson p.ending.divisors), ("facts", toJson (facts p.ending.last.held.st)), ("lines", toJson (lines p.ending.last.held.st)),
    ("steps", toJson p.ending.last.tables.steps), ("bits", toJson p.ending.last.tables.bits), ("cuts", toJson p.ending.last.events.cuts), ("barriers", toJson ((M135Miss.barriers p).map barrier))]

def search (ord : M175Order.Order) (n : Nat) (gs : List Con) (lim : Limits) : Json :=
  let r := M175Order.findBy ord n gs lim counters {} {}
  let long := M175Order.findBy ord n gs { lim with caps := { lim.caps with table := 65536 } } counters {} {}
  Json.mkObj [("answers", r.found.answers), ("wide", toJson ((long.second.map (·.ending.last.tables.bits)).getD long.first.ending.last.tables.bits)), ("halves", Json.arr (#[half (·.facts.length) (·.lines.length) r.first] ++ (r.second.map (half (·.facts.length) (·.lines.length))).toArray))]

/-- The same question to both searches, with counters. -/
def traced (q : Question) (lim : Limits) (range : Option Nat) : Json :=
  let gs := q.rows ++ (M167Repair.reach q.side q.today :: (range.map q.within).toList).map (M148Short.Bound.row q.n (q.n - 1))
  Json.mkObj [("first", search id q.n gs lim), ("second", search M182Retry.order q.n gs (M182Retry.small lim))]

/-! ## What is said -/

def nat (x : Option Nat) : Json := x.elim .null toJson

def says (s : Stops) : Json :=
  let ended (e : Ended) := toJson (e.barriers.map barrier)
  Json.mkObj [("first", ended s.first), ("second", match s.second with | .stopped e => ended e | .skipped w => toJson (match w with | .steps => "steps" | .table => "table" | .complete => "complete"))]

def asking (q : Option Question) (lim : Limits) (a : Asking) : Json :=
  Json.mkObj ([("range", nat a.range), ("end", match a.ending with | .no => "no" | .yes _ => "yes" | .stopped _ => "stopped")] ++ match a.ending, q with
    | .yes d, _ => [("at", toJson d)]
    | .stopped s, some q => [("says", says s), ("trace", traced q lim a.range)]
    | _, _ => [])

def low : M180Nearest.Low → Json
  | .unknown => "unknown"
  | .before n => toJson n
  | .all => "all"

def cause : Cause → Json
  | .asked r s => Json.mkObj [("kind", "asked"), ("range", nat r), ("says", says s), ("text", s.text)]
  | .many => Json.mkObj [("kind", "many")]
  | .lean w => Json.mkObj [("kind", "lean"), ("text", w.text)]
  | .unread => Json.mkObj [("kind", "unread")]

def direction (d : Direction) (asked : List (List Asking)) (qs : List (Option Question)) (lim : Limits) : Json := match d with
  | .lost w => Json.mkObj [("lost", w.text)]
  | .known s => Json.mkObj [("lows", toJson (s.parts.lows.map low)), ("plan", s.parts.plan.elim .null fun (n, w) => toJson [n, w]),
      ("open_", toJson (s.open_.map fun o => Json.mkObj [("way", toJson o.way), ("first", toJson o.gap.first), ("before", nat o.gap.before), ("why", cause o.why)])),
      ("asked", toJson ((asked.zip qs).map fun (xs, q) => toJson (xs.map (asking q lim))))]

/-- What the plain reply is, both replies, and what each took without the plain one. -/
def line (name : String) (trace : Bool) (i : Nat) (turn : Bool) (e : Term) : CommandElabM Json := do
  let lim := setting name
  withScope (fun s => { s with opts := NegShow.options s.opts }) do
    liftTermElabM do
      let a ← NegShow.ask e findCmd
      let .done r ← respond a | return Json.mkObj [("said", "stopped")]
      let some names ← Change.inputNames a | throwError "no names"
      let some x := names[i]? | throwError "no input {i}"
      let said := match r with | .direct (.yes ..) | .choice (.yes ..) | .cases _ (.yes ..) => "yes" | .table .. => "table" | _ => "no"
      let replied (c : Option Changed) : MetaM String := match c with
        | some c => return NegFind.withLine r.text (c.text (toString x) (said != "table"))
        | none => throwError "not read"
      if trace then
        let command ← M188Seek.replyText a (toString x) i r lim
        let base := [("said", toJson said), ("name", toJson (toString x)), ("command", toJson command)]
        if said != "no" then return Json.mkObj base
        let (some c, some q) := (← change a i lim, ← request? a i) | throwError "not read"
        return Json.mkObj (base ++ [("ours", toJson (← replied c)), ("today", toJson c.today), ("ways", toJson c.ways), ("up", direction c.more c.asked.1 (q.questions .atLeast) lim), ("less", direction c.less c.asked.2 (q.questions .atMost) lim)])
      let timed (f : MetaM String) : MetaM (String × Nat) := do
        let t ← IO.monoNanosNow
        Meta.resetCache
        let s ← f
        return (s, ((← IO.monoNanosNow) - t) / 1000)
      let theirs := timed (M188Seek.replyText a (toString x) i r lim)
      let ours := timed (M198Seek.replyText a (toString x) i r lim)
      let (c, o) ← if turn then do let c ← theirs; pure (c, ← ours) else do let o ← ours; pure (← theirs, o)
      return Json.mkObj [("said", toJson said), ("name", toJson (toString x)), ("command", toJson c.1), ("ours", toJson o.1), ("us", toJson [c.2, o.2])]

end M198

open M198 in
/-- `n` is the number of inputs. -/
elab "m198 " key:str n:num settings:str mode:ident turn:num e:term : command => do
  for i in List.range n.getNat do
    for s in settings.getString.splitOn "," do
      let r ← alone (line s (mode.getId == `trace) i (turn.getNat % 2 == 0) e)
      IO.println s!"M198\t{((Json.mkObj [("key", key.getString), ("input", i), ("setting", s)]).mergeObj r).compress}"
