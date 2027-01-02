import Cleap.Bridge.M212Fall
import Cleap.Tests.M193Tests

/-!
# Cleap.Tests.M212Tests: a found result whose check fails, and the table after it (step M212)

doc/TASK-LEAN-AFTER-1570.md M212; doc/reports/REPORT-M212.md. `scripts/m212` has many more requests and limits.
-/

open Lean Meta Elab
open Cleap.Bridge.NegTable
open Cleap.Bridge
open Cleap.Std (N)
open Cleap.Bridge.M197Found (Allowance left share respond)
open Cleap.Bridge.M212Fall
open Cleap.Bridge.M144Stops (Watch Stage)

namespace Cleap.Tests.M212Tests

open Cleap.Tests.M144Tests (fresh)
open Cleap.Tests.M186Tests (outcomes)

/-! ## What a failed check costs -/

/-- **It is an equal part**: of 1,000 for the fast way, a search uses all, and the check of its result has nothing with the old rule and 500 now. Then the other alternative is searched. -/
example : ran left 1000 [⟨2, 1000, 0, some (900, 0)⟩, ⟨2, 3, 0, none⟩] 0 = 1003 ∧ ran share 1000 [⟨2, 1000, 0, some (900, 0)⟩, ⟨2, 3, 0, none⟩] 0 = 1503 := by decide

/-- **So an answer of the table can be lost.** The whole limit is 4,000, and the table needs 2,600 of it. -/
example : 2600 ≤ 4000 - ran left 1000 [⟨2, 1000, 0, some (900, 0)⟩, ⟨2, 3, 0, none⟩] 0 ∧ ¬ 2600 ≤ 4000 - ran share 1000 [⟨2, 1000, 0, some (900, 0)⟩, ⟨2, 3, 0, none⟩] 0 := by decide

/-- **The bound of `ran_share` is reached**, here by two found results. -/
example : ran share 1000 [⟨2, 1000, 0, some (900, 0)⟩, ⟨2, 500, 0, some (900, 0)⟩] 0 = ran left 1000 [⟨2, 1000, 0, some (900, 0)⟩, ⟨2, 500, 0, some (900, 0)⟩] 0 + parts 1000 [⟨2, 1000, 0, some (900, 0)⟩, ⟨2, 500, 0, some (900, 0)⟩] := by decide

/-! ## The request

`fall` is `after_held3_8_0` of `scripts/m212`: the search for its first alternative is long, and the other seven have no result. -/

set_option linter.unusedVariables false in
@[logic] def fall : N :=
  let need : N := free; let x5 : N := free; let x4 : N := free; let x3 : N := free; let x2 : N := free; let x1 : N := free; let x0 : N := free
  ((atom!(418 * x0 + 977 * x3 ≤ 36 * x1 + 337 * x2 + 13 * x4 + 773 * x5 + 624) &> atom!(650 * x0 + 768 * x2 + 738 * x3 ≤ 584 * x1 + 928 * x4 + 147 * x5 + 11226) &> atom!(472 * x0 + 192 * x1 + 413 * x2 + 413 * x3 + 636 * x4 ≤ 685 * x5 + 18092) &> atom!(792 * x2 ≤ 858 * x0 + 49 * x1 + 2 * x3 + 592 * x4 + 244 * x5 + 7360) &> atom!(417 * x4 + 4947 ≤ 249 * x0 + 67 * x1 + 112 * x2 + 559 * x3 + 732 * x5) &> atom!(56 * x2 + 844 * x5 + 189 ≤ 237 * x0 + 213 * x1 + 287 * x3 + 63 * x4) &> atom!(164 * x0 + 690 * x3 + 683 * x4 + 6129 ≤ 329 * x1 + 917 * x2 + 649 * x5) &> atom!(708 * x0 + 349 * x2 + 456 * x4 + 528 * x5 ≤ 228 * x1 + 138 * x3 + 13996) &> atom!(582 * x0 + 591 * x2 + 2760 ≤ 680 * x1 + 771 * x3 + 416 * x4 + 814 * x5) &> atom!(542 * x2 + 488 * x3 + 51 * x4 ≤ 737 * x0 + 415 * x1 + 801 * x5 + 13089) &> atom!(602 * x0 + 740 * x2 + 426 * x3 + 955 * x5 ≤ 721 * x1 + 523 * x4 + 16583) &> atom!(571 * x2 + 392 * x3 + 36 * x5 ≤ 380 * x0 + 48 * x1 + 576 * x4 + 8619) &> atom!(136 * x0 + 48 * x1 + 745 * x2 + 433 * x5 ≤ 232 * x3 + 433 * x4 + 9367) &> atom!(863 * x0 + 34 * x1 + 557 * x3 + 963 * x4 ≤ 693 * x2 + 331 * x5 + 2165) &> x0) <|> ((atom!(6 ≤ x0) &> atom!(x0 ≤ 5) &> x0) <|> ((atom!(6 ≤ x0) &> atom!(x0 ≤ 5) &> x0) <|> ((atom!(6 ≤ x0) &> atom!(x0 ≤ 5) &> x0) <|> ((atom!(6 ≤ x0) &> atom!(x0 ≤ 5) &> x0) <|> ((atom!(6 ≤ x0) &> atom!(x0 ≤ 5) &> x0) <|> ((atom!(6 ≤ x0) &> atom!(x0 ≤ 5) &> x0) <|> (atom!(6 ≤ x0) &> atom!(x0 ≤ 5) &> x0))))))))
#guard_msgs (drop info) in #logic_graph fall public need
#guard_msgs (drop info) in #logic_neg_table fall rules [guardAtom, letFree, guardsClash, alternatives]
def runF : RunReport fall.ctx fall.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/-- At a limit of `thousand` thousand heartbeats. -/
def limited {α : Type} (thousand : Nat) : MetaM α → MetaM α := withTheReader Core.Context fun c => { c with maxHeartbeats := thousand * 1000 }

/-- The parts of the work and the first line of the reply, at a limit of `thousand` thousand heartbeats. -/
def parts (r : Allowance) (thousand : Nat) (e : Term) : TermElabM Unit := do
  let a ← NegShow.ask e NegFind.findCmd
  let notes ← IO.mkRef #[]
  let reply ← fresh <| limited thousand <| respond r.rule (fun c => notes.modify (·.push (c.piece, c.ended))) a
  let told := (← notes.get).toList.filter fun (p, _) => match p with | .single _ | .search (_ + 1) => false | _ => true
  logInfo ("\n".intercalate (told.map (fun (p, s) => s!"{(repr p).pretty.replace "Cleap.Bridge.M197Found.Piece." ""}: {s}") ++ (reply.text.splitOn "\n").filter (·.startsWith "has a result")))

/-! **The check is stopped, and the table answers.** The table's witness is another one than the search's. The limit is in the middle of the range where this is so (about 11,300 to 16,500), and with the old rule the check had nothing. -/

/--
info: search 0: yes
found 0: the fast way used up its share of Lean's heartbeat limit, while what the search found was checked
table: a reply
has a result: 0, with x5 = 2, x4 = 0, x3 = 0, x2 = 0, x1 = 74 and x0 = 0 (a witness generated by raising the private unknowns until the guards hold, trying in turn ways to share between them what a guard lacks; checked: a total value derived at the input)
-/
#guard_msgs in
run_elab do parts share 14000 (← `(fall.replyAny (Request.any (fall.input 1)) runF))
/--
info: search 0: yes
found 0: the fast way used up its share of Lean's heartbeat limit, while what the search found was checked
table: a reply
has a result: 0, with x5 = 2, x4 = 0, x3 = 0, x2 = 0, x1 = 74 and x0 = 0 (a witness generated by raising the private unknowns until the guards hold, trying in turn ways to share between them what a guard lacks; checked: a total value derived at the input)
-/
#guard_msgs in
run_elab do parts left 14000 (← `(fall.replyAny (Request.any (fall.input 1)) runF))

/-! With a higher limit the check is made. -/

/--
info: search 0: yes
found 0: accepted
has a result: 0, by alternative 1 of 8, with x5 = 9, x4 = 1, x3 = 0, x2 = 0, x1 = 122 and x0 = 0
-/
#guard_msgs in
run_elab do parts share 30000 (← `(fall.replyAny (Request.any (fall.input 1)) runF))

/-! ## Interruptions, and heartbeats used up

As in `M197Tests`, at the default limit: each line has what becomes of the request with an interruption at the start of a part, with twice the whole limit used up there, and with 20,000 used up. -/

/--
info: request 0: interrupted; both stopped, the table while a proof was looked for that its inputs are defined; a result, by alternative 1
search 0: interrupted; a result, by alternative 1; a result, by alternative 1
check 0: interrupted; both stopped, the table while a proof was looked for that its inputs are defined; a result, by alternative 1
-/
#guard_msgs in
run_elab do outcomes Cleap.Tests.M186Tests.command (← `(fall.replyAny (Request.any (fall.input 1)) runF)) [(.request, 0), (.search, 0), (.check, 0)]

/-! The same at 12,000, where the check is stopped and the table answers. There every part that uses up 20,000 has used up the whole limit. **An interruption reaches the user from the table too.** Each request begins without what Lean's caches have of the one before, since the check would then need less. -/

/--
info: search 0: interrupted; both stopped, the table while a proof was looked for that its inputs are defined; both stopped, the table while a proof was looked for that its inputs are defined
check 0: interrupted; both stopped, the table while a proof was looked for that its inputs are defined; both stopped, the table while a proof was looked for that its inputs are defined
settle 0: interrupted; both stopped, the table while a proof was looked for that its inputs are defined; both stopped, the table while a proof was looked for that its inputs are defined
reply 0: interrupted; both stopped, the table while its reply was read; both stopped, the table while its reply was read
evidence 0: interrupted; both stopped, the table while the parts of its reply were checked; both stopped, the table while the parts of its reply were checked
-/
#guard_msgs in
run_elab do outcomes (fun a watch => do resetCache; limited 12000 (respond share.rule (fun _ => pure ()) a (watch := watch))) (← `(fall.replyAny (Request.any (fall.input 1)) runF)) [(.search, 0), (.check, 0), (.settle, 0), (.reply, 0), (.evidence, 0)]

/-! ## The second reading

`named` has its long search in the value of a name, so only the second reading of step M202A finds it. The check then has an equal part of the new round, in which it is alone. The table doesn't read such a name, so it can't answer in place of the check: here it replies, and its reply is that the query is undecided. -/

set_option linter.unusedVariables false in
@[logic] def named : N :=
  let need : N := free; let x5 : N := free; let x4 : N := free; let x3 : N := free; let x2 : N := free; let x1 : N := free; let x0 : N := free
  ((let y : N := (atom!(418 * x0 + 977 * x3 ≤ 36 * x1 + 337 * x2 + 13 * x4 + 773 * x5 + 624) &> atom!(650 * x0 + 768 * x2 + 738 * x3 ≤ 584 * x1 + 928 * x4 + 147 * x5 + 11226) &> atom!(472 * x0 + 192 * x1 + 413 * x2 + 413 * x3 + 636 * x4 ≤ 685 * x5 + 18092) &> atom!(792 * x2 ≤ 858 * x0 + 49 * x1 + 2 * x3 + 592 * x4 + 244 * x5 + 7360) &> atom!(417 * x4 + 4947 ≤ 249 * x0 + 67 * x1 + 112 * x2 + 559 * x3 + 732 * x5) &> atom!(56 * x2 + 844 * x5 + 189 ≤ 237 * x0 + 213 * x1 + 287 * x3 + 63 * x4) &> atom!(164 * x0 + 690 * x3 + 683 * x4 + 6129 ≤ 329 * x1 + 917 * x2 + 649 * x5) &> atom!(708 * x0 + 349 * x2 + 456 * x4 + 528 * x5 ≤ 228 * x1 + 138 * x3 + 13996) &> atom!(582 * x0 + 591 * x2 + 2760 ≤ 680 * x1 + 771 * x3 + 416 * x4 + 814 * x5) &> atom!(542 * x2 + 488 * x3 + 51 * x4 ≤ 737 * x0 + 415 * x1 + 801 * x5 + 13089) &> atom!(602 * x0 + 740 * x2 + 426 * x3 + 955 * x5 ≤ 721 * x1 + 523 * x4 + 16583) &> atom!(571 * x2 + 392 * x3 + 36 * x5 ≤ 380 * x0 + 48 * x1 + 576 * x4 + 8619) &> atom!(136 * x0 + 48 * x1 + 745 * x2 + 433 * x5 ≤ 232 * x3 + 433 * x4 + 9367) &> atom!(863 * x0 + 34 * x1 + 557 * x3 + 963 * x4 ≤ 693 * x2 + 331 * x5 + 2165) &> x0); y) <|> ((atom!(6 ≤ x0) &> atom!(x0 ≤ 5) &> x0) <|> ((atom!(6 ≤ x0) &> atom!(x0 ≤ 5) &> x0) <|> ((atom!(6 ≤ x0) &> atom!(x0 ≤ 5) &> x0) <|> ((atom!(6 ≤ x0) &> atom!(x0 ≤ 5) &> x0) <|> ((atom!(6 ≤ x0) &> atom!(x0 ≤ 5) &> x0) <|> ((atom!(6 ≤ x0) &> atom!(x0 ≤ 5) &> x0) <|> (atom!(6 ≤ x0) &> atom!(x0 ≤ 5) &> x0))))))))
#guard_msgs (drop info) in #logic_graph named public need
#guard_msgs (drop info) in #logic_neg_table named rules [guardAtom, letFree, guardsClash, alternatives]
def runN : RunReport named.ctx named.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: reading: more
search 0: yes
found 0: accepted
has a result: 0, by alternative 1 of 8, with x5 = 9, x4 = 1, x3 = 0, x2 = 0, x1 = 122 and x0 = 0
-/
#guard_msgs in
run_elab do parts share 14000 (← `(named.replyAny (Request.any (named.input 1)) runN))
/--
info: reading: more
search 0: yes
found 0: the fast way used up its share of Lean's heartbeat limit, while what the search found was checked
table: a reply
-/
#guard_msgs in
run_elab do parts left 14000 (← `(named.replyAny (Request.any (named.input 1)) runN))
/--
info: request 0: interrupted; both stopped, the table while a proof was looked for that its inputs are defined; a result, by alternative 1
search 7: interrupted; a result, by alternative 1; a result, by alternative 1
check 0: interrupted; both stopped, the table while a proof was looked for that its inputs are defined; a result, by alternative 1
-/
#guard_msgs in
run_elab do outcomes Cleap.Tests.M186Tests.command (← `(named.replyAny (Request.any (named.input 1)) runN)) [(.request, 0), (.search, 7), (.check, 0)]

/-! ## What the proofs rest on -/

/-- info: 'Cleap.Bridge.M212Fall.ran_share' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ran_share
/-- info: 'Cleap.Bridge.M212Fall.share_le_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms share_le_left

end Cleap.Tests.M212Tests
