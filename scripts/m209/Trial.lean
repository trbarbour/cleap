import Cleap.Bridge.M171Client
import Cleap.Bridge.M188Client
import Cleap.Bridge.M189Client
import Cleap.Bridge.M198Client
import Cleap.Bridge.M209Memo
import Cleap.Bridge.NegFind

/-!
# One request, searched with and without a memo (step M209)

`m209 KEY n "SETTINGS" TURN e` prints a line of JSON for each setting and each of the `n` inputs. Both searches run on one thread, with the command's options, and in the order that TURN says. Everything that they report is compared as a whole: questions, ends with the limits of both searches, exclusions with their evidence, plan and causes.
Times are of the search alone, in microseconds. Heartbeats count allocations.
-/

open Lean Meta Elab Command

namespace M209

open Cleap.Bridge Cleap.Bridge.NegFind Cleap.Bridge.M198Seek
open Cleap.Bridge.M92Joint (Limits)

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

/-- All that a search reports. -/
def report (s : Sought) : String := s!"{repr (s.parts.map (·.asked))} {repr (s.parts.map (·.why))} {(s.parts.map (·.out)).map found} {plan s.plan}"
where
  found : Option M167Repair.Found → String
    | none => "none"
    | some (.never D) => s!"never {repr D}"
    | some (.upTo n D _) => s!"up to {n} {repr D}"
  plan : Option M180Nearest.Plan → String
    | none => "none"
    | some p => s!"{p.way} {p.at_} {p.us}"

def cost {α : Type} (f : MetaM α) : MetaM (α × Nat × Nat) := do
  let (h, t) := (← IO.getNumHeartbeats, ← IO.monoNanosNow)
  let a ← f
  return (a, ((← IO.monoNanosNow) - t) / 1000, (← IO.getNumHeartbeats) - h)

def side (qs : List (Option M167Seek.Question)) (lim : Limits) (turn : Bool) : MetaM Json := do
  let theirs := cost (M198Seek.seek qs lim)
  let ours := cost (M209Memo.seek qs lim)
  let ((a, t, h), ((b, made), u, k)) ← if turn then do let x ← theirs; pure (x, ← ours) else do let y ← ours; pure (← theirs, y)
  return Json.mkObj [("same", toJson (report a == report b)), ("asked", toJson (a.parts.map (·.asked.length)).sum), ("searched", toJson made), ("us", toJson [t, u]), ("beats", toJson [h, k])]

def line (name : String) (i : Nat) (turn : Bool) (e : Term) : CommandElabM Json := do
  withScope (fun s => { s with opts := NegShow.options s.opts }) do
    liftTermElabM do
      let a ← NegShow.ask e findCmd
      let .done r ← respond a | return Json.mkObj [("said", "stopped")]
      let some names ← Change.inputNames a | throwError "no names"
      let some x := names[i]? | throwError "no input {i}"
      let said := match r with | .direct (.yes ..) | .choice (.yes ..) | .cases _ (.yes ..) => "yes" | .table .. => "table" | _ => "no"
      let base := [("said", toJson said), ("name", toJson (toString x))]
      if said != "no" then return Json.mkObj base
      let some q ← request? a i | throwError "not read"
      return Json.mkObj (base ++ [("up", ← side (q.questions .atLeast) (setting name) turn), ("less", ← side (q.questions .atMost) (setting name) turn)])

end M209

open M209 in
elab "m209 " key:str n:num settings:str turn:num e:term : command => do
  for i in List.range n.getNat do
    for s in settings.getString.splitOn "," do
      let r ← alone (line s i (turn.getNat % 2 == 0) e)
      IO.println s!"M209\t{((Json.mkObj [("key", key.getString), ("input", i), ("setting", s)]).mergeObj r).compress}"
