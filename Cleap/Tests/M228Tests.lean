import Cleap.Bridge.M228Lost
import Cleap.Tests.M220Tests

/-!
# Cleap.Tests.M228Tests: when the longer check loses an answer of the table (step M228)

doc/TASK-LEAN-AFTER-1702.md M228; doc/reports/REPORT-M228.md. `lost` is one of the requests of `scripts/m228` where the command itself loses an answer.
-/

open Lean Meta Elab
open Cleap.Std (N)
open Cleap.Bridge.NegTable
open Cleap.Bridge
open Cleap.Bridge.M197Found (share respond)
open Cleap.Bridge.M220Spare
open Cleap.Bridge.M228Lost

namespace Cleap.Tests.M228Tests

open Cleap.Tests.M144Tests (fresh)
open Cleap.Tests.M186Tests (outcomes)
open Cleap.Tests.M212Tests (limited)
open Cleap.Tests.M220Tests (told)

/-! ## Tight examples

Eight alternatives, 3,200 for all and so 800 for the fast way: an equal part is 100. The first alternative has a result. -/

/-- Its search uses `search` after `before`, its check needs `check`, and the other seven use nothing. -/
def first (search check : Nat) : List Step := ⟨8, 7, search, 0, some (check, 0)⟩ :: (List.range 7).reverse.map fun i => ⟨8, i, 0, 0, none⟩

/-- **A loss with a check that needs one more than two parts**: a 16th of the whole limit and one. The table needs 2,300. -/
example : Lost 3200 2300 (first 100 201) ⟨700, 0⟩ := by decide

/-- With two parts exactly the check is accepted. -/
example : ¬ Lost 3200 2300 (first 100 200) ⟨700, 0⟩ ∧ accepts spare 800 (first 100 200) ⟨700, 0⟩ = true := by decide

/-- **The band of `lost_band` is reached at both ends**: it is an equal part wide, and a table that needs one more or 100 less loses nothing. -/
example : Lost 3200 2300 (first 100 201) ⟨700, 0⟩ ∧ Lost 3200 2201 (first 100 201) ⟨700, 0⟩ ∧ ¬ Lost 3200 2301 (first 100 201) ⟨700, 0⟩ ∧ ¬ Lost 3200 2200 (first 100 201) ⟨700, 0⟩ := by decide

/-- **`lost_part` can't say two parts**: where less than a part was left before the search, the check has less than two. Here it needs 102, and the whole limit is 31 times that. -/
example : Lost 3200 2201 (first 100 102) ⟨799, 0⟩ ∧ Step.allowed spare 800 ⟨8, 7, 100, 0, none⟩ ⟨799, 0⟩ = 101 := by decide

/-- With an equal part exactly there is none. -/
example : ¬ Lost 3200 2201 (first 100 100) ⟨799, 0⟩ := by decide

/-- What a search is over takes no part from the check, so the same check that needs two parts is accepted. -/
example : accepts spare 800 [⟨8, 7, 100, 5000, some (200, 0)⟩] ⟨700, 0⟩ = true := by decide

/-! ## A real loss

Twenty rows over eight unknowns and seven easy alternatives (`loose20_0_8_0` of `scripts/m228`). The check needs 705 thousand heartbeats. At 10,790 two parts are 674, and the table then has 7,656 left of the 7,800 that it needs. With one part it has 7,993. -/

set_option linter.unusedVariables false in
@[logic] def lost : N :=
  let need : N := free; let x7 : N := free; let x6 : N := free; let x5 : N := free; let x4 : N := free; let x3 : N := free; let x2 : N := free; let x1 : N := free; let x0 : N := free
  ((atom!(9 * x0 + 3 * x1 + 2 * x3 + 8 * x4 + 3 * x7 ≤ 2 * x2 + 8 * x5 + 149) &> atom!(6 * x1 + 9 * x2 + 2 * x4 ≤ 8 * x0 + 6 * x3 + 8 * x5 + 9 * x6 + 9 * x7 + 33) &> atom!(2 * x2 + 7 * x3 + 6 * x4 + 9 * x6 + 9 * x7 ≤ 8 * x0 + 2 * x1 + 6 * x5 + 150) &> atom!(4 * x1 + 6 * x2 + 6 * x3 + 7 * x6 + 3 * x7 ≤ 6 * x0 + 1 * x4 + 9 * x5 + 132) &> atom!(5 * x3 ≤ 4 * x0 + 4 * x1 + 1 * x2 + 3 * x4 + 9 * x5 + 4 * x6 + 5 * x7 + 32) &> atom!(6 * x0 + 6 * x4 + 9 * x6 ≤ 5 * x1 + 1 * x3 + 4 * x5 + 2 * x7 + 109) &> atom!(1 * x0 + 7 * x3 + 1 * x5 + 1 * x6 ≤ 1 * x1 + 9 * x2 + 7 * x4 + 2 * x7 + 74) &> atom!(2 * x0 + 9 * x4 + 1 * x6 + 4 * x7 ≤ 3 * x1 + 7 * x2 + 5 * x3 + 9 * x5 + 104) &> atom!(4 * x1 + 4 * x3 + 1 * x4 + 4 * x5 + 5 * x7 ≤ 7 * x0 + 1 * x2 + 4 * x6 + 129) &> atom!(9 * x0 + 9 * x3 + 2 * x4 + 1 * x7 ≤ 5 * x1 + 9 * x2 + 5 * x5 + 8 * x6 + 82) &> atom!(9 * x3 + 7 * x4 + 9 * x6 ≤ 7 * x0 + 1 * x1 + 9 * x2 + 4 * x5 + 2 * x7 + 133) &> atom!(3 * x2 + 9 * x3 + 6 * x7 ≤ 8 * x0 + 2 * x1 + 7 * x5 + 6 * x6 + 139) &> atom!(3 * x5 + 3 * x6 + 20 ≤ 6 * x0 + 4 * x1 + 2 * x2 + 3 * x3 + 4 * x4 + 5 * x7) &> atom!(5 * x1 + 35 ≤ 7 * x0 + 1 * x2 + 9 * x3 + 7 * x4 + 8 * x7) &> atom!(6 * x0 + 8 * x1 + 7 * x3 + 5 * x5 + 6 * x7 ≤ 4 * x2 + 6 * x4 + 9 * x6 + 125) &> atom!(9 * x4 + 9 * x5 + 9 * x6 ≤ 2 * x0 + 9 * x1 + 9 * x2 + 1 * x3 + 1 * x7 + 60) &> atom!(5 * x0 + 3 * x3 + 1 * x5 + 2 * x6 ≤ 4 * x1 + 2 * x4 + 9 * x7 + 99) &> atom!(7 * x0 + 4 * x2 + 9 * x3 + 1 * x5 ≤ 2 * x1 + 7 * x4 + 5 * x6 + 1 * x7 + 173) &> atom!(9 * x0 + 9 * x1 + 8 * x2 + 4 * x6 ≤ 6 * x3 + 8 * x4 + 2 * x5 + 7 * x7 + 129) &> atom!(4 * x2 + 2 * x6 + 3 * x7 + 12 ≤ 8 * x0 + 9 * x1 + 5 * x3 + 8 * x4 + 1 * x5) &> x0) <|> ((atom!(6 ≤ x0) &> atom!(x0 ≤ 5) &> x0) <|> ((atom!(6 ≤ x0) &> atom!(x0 ≤ 5) &> x0) <|> ((atom!(6 ≤ x0) &> atom!(x0 ≤ 5) &> x0) <|> ((atom!(6 ≤ x0) &> atom!(x0 ≤ 5) &> x0) <|> ((atom!(6 ≤ x0) &> atom!(x0 ≤ 5) &> x0) <|> ((atom!(6 ≤ x0) &> atom!(x0 ≤ 5) &> x0) <|> (atom!(6 ≤ x0) &> atom!(x0 ≤ 5) &> x0))))))))
#guard_msgs (drop info) in #logic_graph lost public need
#guard_msgs (drop info) in #logic_neg_table lost rules [guardAtom, letFree, guardsClash, alternatives]
def run : RunReport lost.ctx lost.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: search 0: yes
found 0: the fast way used up its share of Lean's heartbeat limit, while what the search found was checked
table: a reply
has a result: 5, with x7 = 0, x6 = 0, x5 = 0, x4 = 0, x3 = 0, x2 = 0, x1 = 0 and x0 = 5 (a witness generated by raising the private unknowns until the guards hold, trying in turn ways to share between them what a guard lacks; checked: a total value derived at the input)
-/
#guard_msgs in
run_elab do told share.rule 10790 (← `(lost.replyAny (Request.any (lost.input 1)) run))

/--
info: search 0: yes
found 0: the fast way used up its share of Lean's heartbeat limit, while what the search found was checked
table: Lean's heartbeat limit (10790)
-/
#guard_msgs in
run_elab do told spare 10790 (← `(lost.replyAny (Request.any (lost.input 1)) run))

/-! A little more, and the check is accepted. -/

/--
info: search 0: yes
found 0: accepted
has a result: 0, by alternative 1 of 8, with x7 = 0, x6 = 0, x5 = 0, x4 = 5, x3 = 0, x2 = 0, x1 = 0 and x0 = 0
-/
#guard_msgs in
run_elab do told spare 11500 (← `(lost.replyAny (Request.any (lost.input 1)) run))

/-! **An interruption of the longer check reaches the user**, and the table isn't asked then. -/

/--
info: request 0: interrupted; both stopped, the table while a proof was looked for that its inputs are defined; both stopped, the table while a proof was looked for that its inputs are defined
search 0: interrupted; both stopped, the table while a proof was looked for that its inputs are defined; both stopped, the table while a proof was looked for that its inputs are defined
check 0: interrupted; both stopped, the table while a proof was looked for that its inputs are defined; both stopped, the table while a proof was looked for that its inputs are defined
-/
#guard_msgs in
run_elab do outcomes (fun a watch => do resetCache; limited 10790 (respond spare (fun _ => pure ()) a (watch := watch))) (← `(lost.replyAny (Request.any (lost.input 1)) run)) [(.request, 0), (.search, 0), (.check, 0)]

/-! ## What the proofs rest on -/

/-- info: 'Cleap.Bridge.M228Lost.lost_band' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms lost_band

/-- info: 'Cleap.Bridge.M228Lost.lost_part' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms lost_part

/-- info: 'Cleap.Bridge.M228Lost.two_parts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms two_parts

/-- info: 'Cleap.Bridge.M228Lost.lost_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms lost_two

end Cleap.Tests.M228Tests
