import Cleap.Bridge.M186Shares
import Cleap.Tests.M144Tests
import Cleap.Tests.M178Tests

/-!
# Cleap.Tests.M186Tests: what the alternatives spend, and an interruption in each part (step M186)

doc/TASK-LEAN-AFTER-1379.md M186; doc/reports/REPORT-M186.md. The queries are step M178's `stuck` and `stuck3`, with one and two alternatives whose searches stop.
-/

open Lean Meta Elab
open Cleap.Bridge.NegTable
open Cleap.Bridge
open Cleap.Bridge.M186Policy
open Cleap.Bridge.M186Shares
open Cleap.Bridge.M144Stops (Watch Stage)

namespace Cleap.Tests.M186Tests

open Cleap.Tests.M178Tests
open Cleap.Tests.M144Tests (fresh)

/-! ## The policies -/

/-- Four alternatives and a limit of 12,500 for the fast way, of which the first two have used 200. -/
example : equal 12500 200 4 1 = 3125 ∧ remaining 12500 200 4 1 = 12300 := by decide

/-- Where the others used up everything, an equal part is still there. -/
example : equal 12500 40000 4 1 = 3125 ∧ remaining 12500 40000 4 1 = 3125 := by decide

/-- **The bound is reached**: the first one uses all, and each of the others its equal part. -/
example : spent remaining 1000 4 (fun _ _ => 1000) 4 0 = 1750 ∧ spent equal 1000 4 (fun _ _ => 1000) 4 0 = 1000 := by decide

/-! ## The copy gives the command's replies -/

/-- The text of the copy's reply, and the parts of the work in their order, with how each ended. -/
def told (p : Policy) (e : Term) : TermElabM (String × List (Piece × String)) := do
  let notes ← IO.mkRef #[]
  let a ← NegShow.ask e NegFind.findCmd
  let r ← fresh (respond p (fun c => notes.modify (·.push (c.piece, c.ended))) a)
  return (r.text, (← notes.get).toList)

def same (e : Term) : TermElabM Unit := do
  let a ← NegShow.ask e NegFind.findCmd
  let command := (← fresh (NegFind.respond a)).text
  let (a, parts) ← told equal e
  let (b, _) ← told remaining e
  unless a = command && b = command do throwError "another reply:\n{command}\n{a}\n{b}"
  logInfo ("\n".intercalate (parts.map fun (p, s) => s!"{(repr p).pretty.replace "Cleap.Bridge.M186Shares.Piece." ""}: {s}"))

/--
info: way 0: the first search reached its limits (1000 divisions; 60 facts), and the second one reached its limits (300 divisions; 40 facts)
way 1: the first search reached its limits (1000 divisions; 60 facts), and the second one reached its limits (300 divisions; 40 facts)
way 2: yes
-/
#guard_msgs in
run_elab do same (← `(stuck3.replyAny (Request.any (stuck3.input 5)) runT3))
/--
info: way 0: the first search reached its limits (1000 divisions; 60 facts), and the second one reached its limits (300 divisions; 40 facts)
way 1: no
single 1: accepted
table: a reply
-/
#guard_msgs in
run_elab do same (← `(stuck.replyAny (Request.any (stuck.input 6)) runT))
/--
info: way 0: the first search reached its limits (1000 divisions; 60 facts), and the second one reached its limits (300 divisions; 40 facts)
way 1: the first search reached its limits (1000 divisions; 60 facts), and the second one reached its limits (300 divisions; 40 facts)
way 2: no
single 2: accepted
table: a reply
-/
#guard_msgs in
run_elab do same (← `(stuck3.replyAny (Request.any (stuck3.input 6)) runT3))

/-! ## An interruption, and heartbeats used up, at the start of a part

The command calls `watch` at the start of each stage, so once for each search. The interruption reaches the user in every part, and no reply is made of it.

Each line has what becomes of the request with an interruption, with twice the limit used up, and with 20,000 used up. **The last differs at `search 2`**: the third alternative has found its result, and with an equal part it isn't checked any more. With all that is left it is. -/

inductive Trouble where
  | interrupt
  /-- As many heartbeats as twice the limit are used up. -/
  | beats
  /-- 20,000 are used up: more than an equal part of three, and less than half of what the fast way has. -/
  | some
  deriving Repr

/-- What is asked: the command, or its private copy with a policy. -/
def command (a : NegShow.Asked) (watch : Watch) : MetaM M144Stops.Reply := NegFind.respond a (watch := watch)
def copy (p : Policy) (a : NegShow.Asked) (watch : Watch) : MetaM M144Stops.Reply := respond p (fun _ => pure ()) a (watch := watch)

/-- What becomes of the request if this happens where a stage begins for the `n`th time, from 0. -/
def outcome (run : NegShow.Asked → Watch → MetaM M144Stops.Reply) (e : Term) (at_ : Stage) (n : Nat) (what : Trouble) : TermElabM String := do
  let a ← NegShow.ask e NegFind.findCmd
  let token ← IO.CancelToken.new
  let seen ← IO.mkRef 0
  let watch : Watch := fun s => do
    if s = at_ then
      let k ← seen.get
      seen.set (k + 1)
      if k = n then match what with
        | .interrupt => token.set
        | .beats => IO.addHeartbeats 400000000
        | .some => IO.addHeartbeats 20000000
  let x : MetaM String := do
    match ← run a watch with
    | .done (.choice (.yes i ..)) => return s!"a result, by alternative {i + 1}"
    | .done (.choice (.no _)) => return "no result"
    | .done r =>
      let ways := (r.text.splitOn "\n").filter (·.startsWith "alternative")
      return s!"the table's reply, and of {ways.length} alternatives {(ways.filter fun w => (w.splitOn " is open").length = 2).length} open"
    | .both _ s => return s!"both stopped, the table while {s.stage.text}"
  let said ← fresh (token? := token) fun c s => fun c' s' => do
    try x c s c' s' catch err => if err.isInterrupt then return "interrupted" else return s!"thrown: {← err.toMessageData.toString}"
  if (← seen.get) ≤ n then return "not reached"
  return said

def outcomes (run : NegShow.Asked → Watch → MetaM M144Stops.Reply) (e : Term) (places : List (Stage × Nat)) : TermElabM Unit := do
  let lines ← places.mapM fun (s, n) => return s!"{(repr s).pretty.replace "Cleap.Bridge.M144Stops.Stage." ""} {n}: {← outcome run e s n .interrupt}; {← outcome run e s n .beats}; {← outcome run e s n .some}"
  logInfo ("\n".intercalate lines)

/--
info: request 0: interrupted; both stopped, the table while a proof was looked for that its inputs are defined; a result, by alternative 3
search 0: interrupted; a result, by alternative 3; a result, by alternative 3
search 1: interrupted; a result, by alternative 3; a result, by alternative 3
search 2: interrupted; both stopped, the table while a proof was looked for that its inputs are defined; the table's reply, and of 3 alternatives 3 open
check 0: interrupted; both stopped, the table while a proof was looked for that its inputs are defined; the table's reply, and of 3 alternatives 3 open
-/
#guard_msgs in
run_elab do outcomes (copy equal) (← `(stuck3.replyAny (Request.any (stuck3.input 5)) runT3)) [(.request, 0), (.search, 0), (.search, 1), (.search, 2), (.check, 0)]
/--
info: search 0: interrupted; a result, by alternative 3; a result, by alternative 3
search 1: interrupted; a result, by alternative 3; a result, by alternative 3
search 2: interrupted; both stopped, the table while a proof was looked for that its inputs are defined; a result, by alternative 3
check 0: interrupted; both stopped, the table while a proof was looked for that its inputs are defined; a result, by alternative 3
-/
#guard_msgs in
run_elab do outcomes (copy remaining) (← `(stuck3.replyAny (Request.any (stuck3.input 5)) runT3)) [(.search, 0), (.search, 1), (.search, 2), (.check, 0)]

/-! **The command keeps the result** where equal parts dropped it (step M186A), and also where the search used up the whole limit, since the check has a part of its own (step M197A). -/
/--
info: search 0: interrupted; a result, by alternative 3; a result, by alternative 3
search 1: interrupted; a result, by alternative 3; a result, by alternative 3
search 2: interrupted; a result, by alternative 3; a result, by alternative 3
check 0: interrupted; both stopped, the table while a proof was looked for that its inputs are defined; a result, by alternative 3
-/
#guard_msgs in
run_elab do outcomes command (← `(stuck3.replyAny (Request.any (stuck3.input 5)) runT3)) [(.search, 0), (.search, 1), (.search, 2), (.check, 0)]
/--
info: search 0: interrupted; both stopped, the table while a proof was looked for that its inputs are defined; the table's reply, and of 2 alternatives 1 open
search 1: interrupted; both stopped, the table while a proof was looked for that its inputs are defined; the table's reply, and of 2 alternatives 1 open
check 0: interrupted; both stopped, the table while a proof was looked for that its inputs are defined; the table's reply, and of 2 alternatives 1 open
round 0: interrupted; both stopped, the table while its search round was read; the table's reply, and of 2 alternatives 1 open
-/
#guard_msgs in
run_elab do outcomes (copy equal) (← `(stuck.replyAny (Request.any (stuck.input 6)) runT)) [(.search, 0), (.search, 1), (.check, 0), (.round, 0)]

/-! ## What the proofs rest on -/

/-- info: 'Cleap.Bridge.M186Policy.remaining_within' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms remaining_within
/-- info: 'Cleap.Bridge.M186Policy.equal_within' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms equal_within

end Cleap.Tests.M186Tests
