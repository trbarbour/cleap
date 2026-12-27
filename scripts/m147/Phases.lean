import Cleap.Bridge.AddRefRec
import Cleap.Bridge.M2Client
import Cleap.Bridge.M7Client
import Cleap.Bridge.M137Cheap
import Cleap.Bridge.M147Wanted
import Cleap.Bridge.NegFind
import Cleap.Tests.M115Tests

/-!
# Where a large number stops a request (step M147)

`m147_phases KEY e` takes the request `e` through the steps of `#logic_neg_find`, then through those of `#logic_neg_show`, and through the table of `#logic_neg_find`. Each step has a full count of heartbeats of its own, and the depth of the commands. It writes
a line of JSON for each: how it ended, its microseconds and its heartbeats. A step that needs another one's result is left out if that one failed.

`m147_time KEY c`: the command `c`, its microseconds, its heartbeats and its messages.
-/

namespace M147

open Lean Meta Elab Command
open Cleap.Bridge
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.NegShow (Asked)
open Cleap.Bridge.NegFind

def line (tag : String) (fields : List (String × Json)) : IO Unit := do
  IO.println s!"{tag}\t{(Json.mkObj fields).compress}"
  (← IO.getStdout).flush

/-- A limit of Lean or of the kernel, or another error. -/
def cause (x : Exception) : MetaM String := do
  if x.isMaxHeartbeat then return "heartbeats"
  if x.isMaxRecDepth then return "depth"
  let text ← x.toMessageData.toString
  for (w, n) in [("maximum recursion depth", "depth"), ("deterministic) timeout", "kernel: heartbeats"), ("deep recursion", "kernel: depth")] do if (text.splitOn w).length > 1 then return n
  return "error: " ++ ((text.splitOn "\n").head!.take 160).toString

/-- One step, with the line that it writes. `say` puts the result into a few words. -/
def step {α : Type} (key name : String) (x : TermElabM α) (say : α → String := fun _ => "done") : TermElabM (Option α) := do
  let (t0, h0) := (← IO.monoNanosNow, ← IO.getNumHeartbeats)
  let r ← tryCatchRuntimeEx (Except.ok <$> withTheReader Core.Context (fun c => { c with initHeartbeats := h0 }) x) fun e => do
    if e.isInterrupt then throw e else return .error (← cause e)
  let (t1, h1) := (← IO.monoNanosNow, ← IO.getNumHeartbeats)
  line "STEP" [("key", key), ("step", name), ("end", match r with | .ok a => say a | .error w => w), ("ok", toJson (r matches .ok _)), ("us", toJson ((t1 - t0) / 1000)), ("beats", toJson ((h1 - h0) / 1000))]
  return r.toOption

def direct : Direct → String
  | .yes _ us m => s!"yes, {m} at {us}"
  | .no _ _ m D => s!"no, value {m}, {D.lines.length} lines"

def recorded : NegShow.Record → String
  | .value r => match r.status with
    | .hasResult .. => "yes" | .certified .. | .excluded | .excludedUnknown _ => "no" | .notTotal | .unattainable => "not defined" | _ => "open"
  | .any r => match r.status with
    | .hasResult .. => "yes" | .absent _ => "no" | .notTotal | .unattainable => "not defined" | _ => "open"

elab "m147_phases " key:str e:term : command => withScope (fun s => { s with opts := NegShow.options s.opts }) <| liftTermElabM do
  let k := key.getString
  let some a ← step k "1 elaborate" (NegShow.ask e) | return
  let some t ← step k "2 take apart" (Target.of a) | return
  if let some n ← step k "3 numbers" t.known then
    let read (α : Type) [NegShow.FromExpr α] (e : Expr) : TermElabM α := do
      let some x ← read? α e | throwError "not read"
      return x
    let w ← step k "4 for the search?" (do read (Option Outside) (← mkAppM ``outside #[t.supplied, t.listing, n.total, n.nums, t.body, t.ask, n.value])) fun | none => "yes" | some w => s!"no, {repr w}"
    if let some none := w then
      if let some (u, gs) ← step k "5 rows" (do read (Nat × List Con) (← mkAppM ``rows #[n.nums, t.body, n.value])) (s!"{·.2.length} rows") then
        let found ← step k "6 search" (do let r := search u gs; match r with | .stopped _ => throwError "it stopped" | _ => return r) fun | .no _ => "no" | .yes _ => "yes" | .stopped _ => "stopped"
        let names := privateNames u []
        let d : Option Direct ← match found with
          | some (.no D) => (·.map fun m => .no names gs m D) <$> step k "7 result" (read (Option Nat) n.value)
          | some (.yes y) => (·.bind fun r => r.map (.yes names y.reverse)) <$> step k "7 result" (do read (Option Nat) (← mkAppM ``numberOf #[toExpr y.reverse, n.nums, t.body]))
          | _ => pure none
        if let some d := d then
          let judged (d : Direct) : TermElabM String := do return match ← confirms? (← d.claim t n) with | none => "accepted: " ++ direct d | some w => s!"{repr w}"
          discard <| step k "8 kernel" (judged d) id
          -- Evidence that is wrong by one, with numbers as large as the right ones.
          let wrong : Direct := match d with
            | .yes ns us m => .yes ns (us.modifyHead (· + 1)) m
            | .no ns gs m D => .no ns gs (m.map (· + 1)) D
          discard <| step k "8 kernel, wrong evidence" (judged wrong) fun s => if s.startsWith "accepted" then "ACCEPTED" else s
  -- Step M137's reading: one test of the term, and the rows from an ordinary program.
  discard <| step k "M137 reading" (do M137Cheap.know (← M137Cheap.Target.of a)) fun | .refused w => s!"refused: {w.text}" | .rows _ gs => s!"{gs.length} rows"
  -- `#logic_neg_show`, as `NegShow.answerText` goes: inputs that aren't settled are tested in the reply.
  let settled ← step k "9 show: inputs" a.settle? fun s => if s.isSome then "proved" else "to be tested"
  discard <| step k "10 show: reply" (a.record settled.join) recorded
  -- The table of `#logic_neg_find`, which has a second attempt for the inputs (`M115Parts.mix?`).
  let settled ← step k "11 find's table: inputs" (do if let some s ← tryCatchRuntimeEx a.settle? fun _ => return none then return some s else M115Parts.mix? a) fun s => if s.isSome then "proved" else "to be tested"
  discard <| step k "12 find's table: reply" (a.record settled.join) recorded

elab "m147_time " key:str c:command : command => do
  let before := (← get).messages
  modify fun s => { s with messages := {} }
  let (t0, h0) := (← IO.monoNanosNow, ← IO.getNumHeartbeats)
  elabCommand c
  let (t1, h1) := (← IO.monoNanosNow, ← IO.getNumHeartbeats)
  let texts ← (← get).messages.toList.mapM fun m => return Json.mkObj [("error", m.severity matches .error), ("text", ← m.data.toString)]
  modify fun s => { s with messages := before }
  line "TIME" [("key", key.getString), ("us", toJson ((t1 - t0) / 1000)), ("beats", toJson ((h1 - h0) / 1000)), ("said", .arr texts.toArray)]

end M147
