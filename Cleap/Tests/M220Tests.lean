import Cleap.Bridge.M220Spare
import Cleap.Tests.M212Tests

/-!
# Cleap.Tests.M220Tests: up to two equal parts for the check of a found result (step M220)

doc/TASK-LEAN-AFTER-1635.md M220; doc/reports/REPORT-M220.md. `scripts/m220` has many more requests and limits. `fall` and `named` are those of `Cleap.Tests.M212Tests`.
-/

open Lean Meta Elab
open Cleap.Bridge.NegTable
open Cleap.Bridge
open Cleap.Bridge.M197Found (Rule left share respond)
open Cleap.Bridge.M220Spare

namespace Cleap.Tests.M220Tests

open Cleap.Tests.M144Tests (fresh)
open Cleap.Tests.M186Tests (outcomes)
open Cleap.Tests.M212Tests

/-! ## The rule

The fast way has 800 here, and there are four alternatives, so an equal part is 200. -/

/-- After a search that used everything, the first alternative's check has two parts, although three alternatives come after it. -/
example : spare 3 0 800 800 4 800 800 = 400 ∧ share 800 800 4 800 800 = 200 ∧ left 800 800 4 800 800 = 0 := by decide

/-- If it fails, the next one's has one: each of the other two keeps both of its parts. -/
example : spare 2 0 800 (800 + 400 + 200) 4 200 200 = 200 := by decide

/-- After the last one nothing has to be kept. -/
example : spare 0 0 800 (800 + 400 + 200) 4 200 200 = 400 := by decide

/-- What searches are over doesn't take the second part away. -/
example : spare 3 5000 800 (800 + 5000) 4 800 5800 = 400 := by decide

/-! ## What a failed check costs -/

/-- Two alternatives: the search of the first uses everything, and the check of its result needs `need`. -/
def one (need : Nat) : List Step := [⟨2, 1, 1000, 0, some (need, 0)⟩, ⟨2, 0, 3, 0, none⟩]

/-- **The bound of `ran_spare` is reached**: a check that needs 1,001 fails, and has used 1,000 in place of 500. -/
example : accepts spare 1000 (one 1001) ⟨0, 0⟩ = false ∧ (ran spare 1000 (one 1001) ⟨0, 0⟩).sum = (ran share.rule 1000 (one 1001) ⟨0, 0⟩).sum + M220Spare.parts 1000 (one 1001) := by decide

/-- **So an answer of the table can still be lost**, here one that it has with `share`: the whole limit is 4,000, and it needs 2,200. -/
example : 2200 ≤ 4000 - (ran share.rule 1000 (one 1001) ⟨0, 0⟩).sum ∧ ¬ 2200 ≤ 4000 - (ran spare 1000 (one 1001) ⟨0, 0⟩).sum := by decide

/-- A check that needs 900 is accepted with this rule alone. -/
example : accepts spare 1000 (one 900) ⟨0, 0⟩ = true ∧ accepts share.rule 1000 (one 900) ⟨0, 0⟩ = false := by decide

/-- **The bound of `three_quarters` is reached**, by two checks that fail. -/
example : (ran spare 1000 [⟨2, 1, 1000, 0, some (1001, 0)⟩, ⟨2, 0, 500, 0, some (501, 0)⟩] ⟨0, 0⟩).inside = 3 * 1000 := by decide

/-! ## The request of step M212 -/

/-- The parts of the work and the first line of the reply, at a limit of `thousand` thousand heartbeats. -/
def told (r : Rule) (thousand : Nat) (e : Term) : TermElabM Unit := do
  let a ← NegShow.ask e NegFind.findCmd
  let notes ← IO.mkRef #[]
  let reply ← fresh <| limited thousand <| respond r (fun c => notes.modify (·.push (c.piece, c.ended))) a
  let lines := (← notes.get).toList.filter fun (p, _) => match p with | .single _ | .search (_ + 1) => false | _ => true
  logInfo ("\n".intercalate (lines.map (fun (p, s) => s!"{(repr p).pretty.replace "Cleap.Bridge.M197Found.Piece." ""}: {s}") ++ (reply.text.splitOn "\n").filter (·.startsWith "has a result")))

/-! **At 11,000 the rule of step M197A loses the table's answer, and here the check gives it.** -/

/--
info: search 0: yes
found 0: the fast way used up its share of Lean's heartbeat limit, while what the search found was checked
table: Lean's heartbeat limit (11000)
-/
#guard_msgs in
run_elab do told share.rule 11000 (← `(fall.replyAny (Request.any (fall.input 1)) runF))

/--
info: search 0: yes
found 0: accepted
has a result: 0, by alternative 1 of 8, with x5 = 9, x4 = 1, x3 = 0, x2 = 0, x1 = 122 and x0 = 0
-/
#guard_msgs in
run_elab do told spare 11000 (← `(fall.replyAny (Request.any (fall.input 1)) runF))

/-! **The command has the same answer since step M220A**: the alternative's result, and not the table's. -/

/-- info: has a result: 0, by alternative 1 of 8, with x5 = 9, x4 = 1, x3 = 0, x2 = 0, x1 = 122 and x0 = 0 -/
#guard_msgs in
run_elab do
  let a ← NegShow.ask (← `(fall.replyAny (Request.any (fall.input 1)) runF)) NegFind.findCmd
  logInfo ((← fresh <| limited 11000 <| Cleap.Tests.M186Tests.command a (fun _ => pure ())).text.splitOn "\n").head!

/-! With still less, two parts aren't enough either, and the table has too little with any rule. -/

/--
info: search 0: yes
found 0: the fast way used up its share of Lean's heartbeat limit, while what the search found was checked
table: Lean's heartbeat limit (7500)
-/
#guard_msgs in
run_elab do told spare 7500 (← `(fall.replyAny (Request.any (fall.input 1)) runF))

/-! ## The second reading

`named` is read in the second reading alone, and its check is the only one of that round. So an equal part is all of the fast way's limit, and both rules give enough. -/

/--
info: reading: more
search 0: yes
found 0: accepted
has a result: 0, by alternative 1 of 8, with x5 = 9, x4 = 1, x3 = 0, x2 = 0, x1 = 122 and x0 = 0
-/
#guard_msgs in
run_elab do told spare 14000 (← `(named.replyAny (Request.any (named.input 1)) runN))

/-! ## Interruptions, and heartbeats used up

As in `M212Tests`, at 12,000. An interruption reaches the user from the check, also in its second part, and no reply is made from it. -/

/--
info: request 0: interrupted; both stopped, the table while a proof was looked for that its inputs are defined; both stopped, the table while a proof was looked for that its inputs are defined
search 0: interrupted; a result, by alternative 1; a result, by alternative 1
check 0: interrupted; both stopped, the table while a proof was looked for that its inputs are defined; both stopped, the table while a proof was looked for that its inputs are defined
-/
#guard_msgs in
run_elab do outcomes (fun a watch => do resetCache; limited 12000 (respond spare (fun _ => pure ()) a (watch := watch))) (← `(fall.replyAny (Request.any (fall.input 1)) runF)) [(.request, 0), (.search, 0), (.check, 0)]

/--
info: request 0: interrupted; both stopped, the table while a proof was looked for that its inputs are defined; both stopped, the table while a proof was looked for that its inputs are defined
search 7: interrupted; a result, by alternative 1; a result, by alternative 1
check 0: interrupted; both stopped, the table while a proof was looked for that its inputs are defined; both stopped, the table while a proof was looked for that its inputs are defined
-/
#guard_msgs in
run_elab do outcomes (fun a watch => do resetCache; limited 12000 (respond spare (fun _ => pure ()) a (watch := watch))) (← `(named.replyAny (Request.any (named.input 1)) runN)) [(.request, 0), (.search, 7), (.check, 0)]

/-! ## What the proofs rest on -/

/-- info: 'Cleap.Bridge.M220Spare.ran_spare' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ran_spare

/-- info: 'Cleap.Bridge.M220Spare.accepts_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms accepts_mono

/-- info: 'Cleap.Bridge.M220Spare.three_quarters' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms three_quarters

/-- info: 'Cleap.Bridge.M220Spare.failed_costs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms failed_costs

/-- info: 'Cleap.Bridge.M220Spare.less_misses' does not depend on any axioms -/
#guard_msgs in
#print axioms less_misses

end Cleap.Tests.M220Tests
