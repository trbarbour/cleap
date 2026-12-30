import Cleap.Bridge.M193Final
import Cleap.Tests.M186Tests

/-!
# Cleap.Tests.M193Tests: the reserve for the joint check, and what happens there (step M193)

doc/TASK-LEAN-AFTER-1440.md M193; doc/reports/REPORT-M193.md. `both` is step M178's query with two alternatives. At 7 neither has a result. `scripts/m193` has many more, with what each part uses.
-/

open Lean Meta Elab
open Cleap.Bridge.NegTable
open Cleap.Bridge
open Cleap.Bridge.M193Final
open Cleap.Bridge.M144Stops (Watch Stage)

namespace Cleap.Tests.M193Tests

open Cleap.Tests.M178Tests
open Cleap.Tests.M144Tests (fresh)
open Cleap.Tests.M186Tests (outcomes command)

/-! ## The reserve -/

/-- 12,500 for the fast way, and four alternatives. While something is left, both rules give the same. After alternatives that are over, the command's has nothing, and `part` has an equal part. -/
example : rest 12500 200 4 = 12300 ∧ part 12500 200 4 = 12300 ∧ rest 12500 40000 4 = 0 ∧ part 12500 40000 4 = 3125 := by decide

/-- **The bound is reached**, with an overshoot in one alternative and in the check: the first alternative uses all, the others and the check an equal part. -/
example : total part 1000 4 [⟨1000, 70⟩, ⟨250, 0⟩, ⟨250, 0⟩, ⟨250, 0⟩] ⟨250, 5⟩ = 1000 + 4 * 250 + 75 := by decide

/-- **Without the overshoot the bound is wrong.** -/
example : ¬ total part 1000 1 [⟨1000, 1⟩] ⟨1000, 0⟩ ≤ 1000 + 1000 := by decide

/-- A reserve that is only kept back: 100 of 1,000 are kept, the one alternative is over its 900 by 100, and the check has nothing. -/
example : rest 1000 (900 + 100) 1 = 0 := cut_nothing (limit := 1000) (kept := 100) (over := 100) rfl (Nat.le_refl _)

/-! ## The copy gives the command's reply -/

def copy (r : Reserve) (a : NegShow.Asked) (watch : Watch) : MetaM M144Stops.Reply := respond r (fun _ => pure ()) a (watch := watch)

def same (e : Term) : TermElabM Unit := do
  let a ← NegShow.ask e NegFind.findCmd
  let text (run : NegShow.Asked → Watch → MetaM M144Stops.Reply) : TermElabM String := return (← fresh (run a fun _ => pure ())).text
  let now ← text command
  unless (← text (copy rest)) = now && (← text (copy part)) = now do throwError "another reply"

run_elab do same (← `(both.replyAny (Request.any (both.input 6)) runB))
run_elab do same (← `(both.replyAny (Request.any (both.input 7)) runB))
run_elab do same (← `(both.reply (Request.value (both.input 7) (.ofNat 6)) runB))
run_elab do same (← `(stuck.replyAny (Request.any (stuck.input 6)) runT))

/-! ## An interruption, and heartbeats used up

Each line has what becomes of the request with an interruption at the start of a part, with twice the whole limit used up there, and with 20,000 used up, which is less than the fast way has. At 7 the search of the second alternative is `search 1`, and the joint check is the only `check`.

**A search that is over takes the reply away in the command, and not with the reserve.** Where the joint check itself uses too much, it is stopped with both. An interruption reaches the user everywhere. -/

/--
info: search 0: interrupted; both stopped, the table while a proof was looked for that its inputs are defined; no result
search 1: interrupted; both stopped, the table while a proof was looked for that its inputs are defined; no result
check 0: interrupted; both stopped, the table while a proof was looked for that its inputs are defined; no result
-/
#guard_msgs in
run_elab do outcomes command (← `(both.replyAny (Request.any (both.input 7)) runB)) [(.search, 0), (.search, 1), (.check, 0)]
/--
info: search 0: interrupted; both stopped, the table while a proof was looked for that its inputs are defined; no result
search 1: interrupted; both stopped, the table while a proof was looked for that its inputs are defined; no result
check 0: interrupted; both stopped, the table while a proof was looked for that its inputs are defined; no result
-/
#guard_msgs in
run_elab do outcomes (copy rest) (← `(both.replyAny (Request.any (both.input 7)) runB)) [(.search, 0), (.search, 1), (.check, 0)]
/--
info: search 0: interrupted; no result; no result
search 1: interrupted; no result; no result
check 0: interrupted; both stopped, the table while a proof was looked for that its inputs are defined; no result
-/
#guard_msgs in
run_elab do outcomes (copy part) (← `(both.replyAny (Request.any (both.input 7)) runB)) [(.search, 0), (.search, 1), (.check, 0)]

/-! The reserve is for the joint check alone. With an open alternative there is none, and the others are checked one by one as in the command. -/
/--
info: search 1: interrupted; both stopped, the table while a proof was looked for that its inputs are defined; the table's reply, and of 2 alternatives 1 open
check 0: interrupted; both stopped, the table while a proof was looked for that its inputs are defined; the table's reply, and of 2 alternatives 1 open
-/
#guard_msgs in
run_elab do outcomes (copy part) (← `(stuck.replyAny (Request.any (stuck.input 6)) runT)) [(.search, 1), (.check, 0)]

/-! ## A joint check that the kernel stops

The kernel has a count of its own, as much as the fast way. The reserve doesn't raise it. -/

/-- Each part and its end, where the kernel has only a quarter of `limit` thousand for one check, and Lean's other count is as usual. -/
def parts (r : Reserve) (limit : Nat) (e : Term) : TermElabM Unit := do
  let a ← NegShow.ask e NegFind.findCmd
  let notes ← IO.mkRef #[]
  let reply ← fresh <| withOptions (maxHeartbeats.set · limit) <| respond r (fun c => notes.modify (·.push s!"{(repr c.piece).pretty.replace "Cleap.Bridge.M186Shares.Piece." ""}: {c.ended}")) a
  logInfo ("\n".intercalate ((← notes.get).toList ++ [reply.text]))

/--
info: way 0: no
way 1: no
joint: the kernel's check of what the fast search found stopped at the heartbeat limit
table: the heartbeat limit of the kernel
undecided: the query's table was asked, since the kernel's check of what the fast search found stopped at the heartbeat limit,
and it stopped at the heartbeat limit of the kernel, while the kernel checked its reply.
cuts of the round, read but not checked by the kernel: budget cut at stage 2
Use `set_option maxHeartbeats <num>` to raise the limit that stopped the table.
-/
#guard_msgs in
run_elab do parts part 40 (← `(both.replyAny (Request.any (both.input 7)) runB))

/-! ## What the proofs rest on -/

/-- info: 'Cleap.Bridge.M193Final.total_within' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms total_within
/-- info: 'Cleap.Bridge.M193Final.cut_nothing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms cut_nothing

end Cleap.Tests.M193Tests
