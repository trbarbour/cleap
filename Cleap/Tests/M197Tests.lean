import Cleap.Bridge.M197Found
import Cleap.Tests.M193Tests

/-!
# Cleap.Tests.M197Tests: the check of a found result, after a search that used up its part (step M197)

doc/TASK-LEAN-AFTER-1508.md M197; doc/reports/REPORT-M197.md. `both` is step M178's query with two alternatives. At 6 only the second has a result. `scripts/m197` has many more, with what each part uses.
-/

open Lean Meta Elab
open Cleap.Bridge.NegTable
open Cleap.Bridge
open Cleap.Bridge.M197Found
open Cleap.Bridge.M144Stops (Watch Stage)

namespace Cleap.Tests.M197Tests

open Cleap.Tests.M178Tests
open Cleap.Tests.M144Tests (fresh)
open Cleap.Tests.M186Tests (outcomes command)

/-! ## The allowance -/

/-- 12,500 for the fast way, and four alternatives. The first search used 200 of its 12,500: both rules leave 12,300. It used 40,000: `left` has nothing, and `share` an equal part. -/
example : left 12500 200 4 12500 200 = 12300 ∧ share 12500 200 4 12500 200 = 12300 ∧ left 12500 40000 4 12500 40000 = 0 ∧ share 12500 40000 4 12500 40000 = 3125 := by decide

/-- After an alternative that was over, the second has an equal part of 3,125 and uses 3,000 of it. `left` keeps 125 for the check. -/
example : left 12500 43000 4 3125 3000 = 125 ∧ share 12500 43000 4 3125 3000 = 3125 := by decide

/-! ## The bound -/

/-- **It is reached**: two alternatives of 1,000 find a result each, both checks use all that they may and fail, and one search is over by 7. -/
example : run 1000 2 [⟨⟨1000, 7⟩, some ⟨500, 0⟩⟩, ⟨⟨500, 0⟩, some ⟨500, 0⟩⟩] .none = 1000 + (2 + (2 - 1)) * 500 + 7 := by decide

/-- **Without the overshoot it is wrong.** -/
example : ¬ run 1000 1 [⟨⟨1000, 1⟩, some ⟨1000, 0⟩⟩] .none ≤ 1000 + (1 + 0) * 1000 := by decide

/-- **A second found result costs a part of its own**: here nothing is over, and more than twice the limit is used. -/
example : 2 * 1000 < run 1000 2 [⟨⟨1000, 0⟩, some ⟨500, 0⟩⟩, ⟨⟨500, 0⟩, some ⟨500, 0⟩⟩] .none := by decide

/-- A search that is over by three times its limit leaves the table nothing, with any rule for the check. -/
example : 4 * 1000 ≤ run 1000 2 [⟨⟨1000, 3000⟩, none⟩] .none := by decide

/-- The contradictions that are checked one by one have only what is left, so they add nothing to the bound. -/
example : run 1000 2 [⟨⟨1000, 0⟩, none⟩, ⟨⟨500, 0⟩, none⟩] (.singles [⟨9999, 0⟩]) = 1500 := by decide

/-! ## The bound for the command

Three alternatives with an equal part of 400 each, of 1,200. `M186Policy.total` counts every piece of work. `Load.all` is 0 for one without an equal part, and `Load.parts` is 2 for the check of a found result (step M220A). -/

open Cleap.Bridge.M186Policy (total shares)

/-- **It is reached** for one alternative after the other, two found results whose checks fail, and one search that is over by 5: the limit, and for each piece after the first its one or two equal parts. -/
example : total 1200 [⟨3, 1200, 0, 1⟩, ⟨3, 800, 0, 2⟩, ⟨3, 400, 5, 1⟩, ⟨3, 800, 0, 2⟩] 0 = 1200 + 5 * 400 + 5 := by decide

/-- **With a second reading** of the query (step M202A), here a round of two alternatives after the reading: the parts of the new round are larger, since fewer share the limit. -/
example : total 1200 [⟨3, 1200, 0, 1⟩, ⟨3, 400, 0, 1⟩, ⟨2, 600, 0, 1⟩, ⟨2, 1200, 0, 2⟩, ⟨2, 600, 0, 1⟩] 0 = 1200 + shares 1200 [⟨3, 0, 0, 1⟩, ⟨2, 0, 0, 1⟩, ⟨2, 0, 0, 2⟩, ⟨2, 0, 0, 1⟩] := by decide

/-- What is checked one by one has only what is left. -/
example : total 1200 [⟨3, 1200, 0, 1⟩, ⟨0, 9999, 0, 1⟩] 0 = 1200 := by decide

/-! ## The copy gives the command's reply -/

def copy (r : Allowance) (a : NegShow.Asked) (watch : Watch) : MetaM M144Stops.Reply := respond r.rule (fun _ => pure ()) a (watch := watch)

def same (e : Term) : TermElabM Unit := do
  let a ← NegShow.ask e NegFind.findCmd
  let text (run : NegShow.Asked → Watch → MetaM M144Stops.Reply) : TermElabM String := return (← fresh (run a fun _ => pure ())).text
  let now ← text command
  unless (← text (copy left)) = now && (← text (copy share)) = now do throwError "another reply"

run_elab do same (← `(both.replyAny (Request.any (both.input 6)) runB))
run_elab do same (← `(both.replyAny (Request.any (both.input 7)) runB))
run_elab do same (← `(both.reply (Request.value (both.input 7) (.ofNat 6)) runB))
run_elab do same (← `(stuck.replyAny (Request.any (stuck.input 6)) runT))

/-! ## An interruption, and heartbeats used up

As in `M193Tests`: each line has what becomes of the request with an interruption at the start of a part, with twice the whole limit used up there, and with 20,000 used up, which is less than the fast way has. At 6 the search of the second alternative is `search 1`, and `check 0` reads the result that it found.

**A search that is over takes the result away with `left`, and not with `share`, which is the command's rule since step M197A.** Where the check itself uses too much, it is stopped with both. An interruption reaches the user everywhere. -/

/--
info: search 0: interrupted; a result, by alternative 2; a result, by alternative 2
search 1: interrupted; a result, by alternative 2; a result, by alternative 2
check 0: interrupted; both stopped, the table while a proof was looked for that its inputs are defined; a result, by alternative 2
-/
#guard_msgs in
run_elab do outcomes command (← `(both.replyAny (Request.any (both.input 6)) runB)) [(.search, 0), (.search, 1), (.check, 0)]
/--
info: search 0: interrupted; a result, by alternative 2; a result, by alternative 2
search 1: interrupted; both stopped, the table while a proof was looked for that its inputs are defined; a result, by alternative 2
check 0: interrupted; both stopped, the table while a proof was looked for that its inputs are defined; a result, by alternative 2
-/
#guard_msgs in
run_elab do outcomes (copy left) (← `(both.replyAny (Request.any (both.input 6)) runB)) [(.search, 0), (.search, 1), (.check, 0)]
/--
info: search 0: interrupted; a result, by alternative 2; a result, by alternative 2
search 1: interrupted; a result, by alternative 2; a result, by alternative 2
check 0: interrupted; both stopped, the table while a proof was looked for that its inputs are defined; a result, by alternative 2
-/
#guard_msgs in
run_elab do outcomes (copy share) (← `(both.replyAny (Request.any (both.input 6)) runB)) [(.search, 0), (.search, 1), (.check, 0)]

/-! The joint check of "no result" keeps what step M193A gave it. -/
/--
info: search 0: interrupted; no result; no result
search 1: interrupted; no result; no result
check 0: interrupted; both stopped, the table while a proof was looked for that its inputs are defined; no result
-/
#guard_msgs in
run_elab do outcomes (copy share) (← `(both.replyAny (Request.any (both.input 7)) runB)) [(.search, 0), (.search, 1), (.check, 0)]

/-! ## A check that is stopped after a search that is over

The check had an equal part of its own, so it is named, and not the search. -/

/--
info: undecided by the fast search:
alternative 1 of 2 is open, since the fast way used up its share of Lean's heartbeat limit, while what the search found was checked
alternative 2 of 2 is open, since the fast way used up its share of Lean's heartbeat limit, while what the search found was checked
asked the query's table, as `#logic_neg_show` does, since not every alternative is decided:
unanswered: no rule of scope "no result" in the table applies (the absence search is exact for the table at this input)
reason: alternative 2 is undecided: no witness is looked for, since the result is not read as a sum of numbers
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
run_elab do
  let a ← NegShow.ask (← `(both.replyAny (Request.any (both.input 6)) runB)) NegFind.findCmd
  let searches ← IO.mkRef 0
  let watch : Watch := fun
    | .search => do searches.modify (· + 1); if (← searches.get) = 2 then IO.addHeartbeats 60000000
    | .check => IO.addHeartbeats 60000000
    | _ => pure ()
  logInfo (← fresh (command a watch)).text

/-! ## A check that the kernel stops

The kernel has a count of its own, as much as the fast way. The allowance doesn't raise it. -/

/-- Each part and its end, where the kernel has only a quarter of `limit` thousand for one check, and Lean's other count is as usual. -/
def parts (r : Allowance) (limit : Nat) (e : Term) : TermElabM Unit := do
  let a ← NegShow.ask e NegFind.findCmd
  let notes ← IO.mkRef #[]
  let reply ← fresh <| withOptions (maxHeartbeats.set · limit) <| respond r.rule (fun c => notes.modify (·.push s!"{(repr c.piece).pretty.replace "Cleap.Bridge.M197Found.Piece." ""}: {c.ended}")) a
  logInfo ("\n".intercalate ((← notes.get).toList ++ [reply.text]))

/--
info: search 0: no
search 1: yes
found 1: the kernel's check of what the fast search found stopped at the heartbeat limit
single 0: the kernel's check of what the fast search found stopped at the heartbeat limit
table: the heartbeat limit of the kernel
undecided by the fast search:
alternative 1 of 2 is open, since the kernel's check of what the fast search found stopped at the heartbeat limit
alternative 2 of 2 is open, since the kernel's check of what the fast search found stopped at the heartbeat limit
undecided: the query's table was asked, since not every alternative is decided,
and it stopped at the heartbeat limit of the kernel, while the kernel checked its reply.
cuts of the round, read but not checked by the kernel: budget cut at stage 2
Use `set_option maxHeartbeats <num>` to raise the limit that stopped the table.
-/
#guard_msgs in
run_elab do parts share 1 (← `(both.replyAny (Request.any (both.input 6)) runB))
/--
info: search 0: no
search 1: yes
found 1: accepted
has a result: 6, by alternative 2 of 2, with a = 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
run_elab do parts share 40 (← `(both.replyAny (Request.any (both.input 6)) runB))

/-! ## What the proofs rest on -/

/-- info: 'Cleap.Bridge.M186Policy.total_within' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.M186Policy.total_within
/-- info: 'Cleap.Bridge.M197Found.run_within' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms run_within
/-- info: 'Cleap.Bridge.M197Found.one_found' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms one_found
/-- info: 'Cleap.Bridge.M197Found.three_quarters' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms three_quarters
/-- info: 'Cleap.Bridge.M197Found.left_le_share' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms left_le_share

end Cleap.Tests.M197Tests
