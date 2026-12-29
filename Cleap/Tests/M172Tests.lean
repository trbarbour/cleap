import Cleap.Bridge.M172Client

/-!
# Cleap.Tests.M172Tests: how a second input has to change once a first one is changed by hand (step M172)

doc/TASK-LEAN-AFTER-1314.md M172; doc/reports/REPORT-M172.md. The replies are computed again in each build. `scripts/m172` has many more, judged without Lean.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge
open Cleap.Bridge.NegTable Cleap.Bridge.LU3Client Cleap.Bridge.M172Client Cleap.Bridge.M172Fixed
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M50Numbers (Nums)

namespace Cleap.Tests.M172Tests

/-! ## Replies -/

/-! **A desk that no single input can repair.** One is changed by the user. -/
/--
info: no result at this input, since these can't hold together:
  guard 13: 8 ≤ bWed
  guard 14: bWed ≤ 3
with ben = 11: lbWed: exactly 5 less is enough (3)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_m172 ben := 11, lbWed, d472.plan
/--
info: no result at this input, since these can't hold together:
  guard 13: 8 ≤ bWed
  guard 14: bWed ≤ 3
with ben = 11: budget: no number helps while the other inputs stay as they are
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_m172 ben := 11, budget, d472.plan
/--
info: no result at this input, since these can't hold together:
  guard 11: 1 ≤ bTue
  guard 12: bTue ≤ 0
with lbTue = 0: lbThu: exactly 1 less is enough (4)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_m172 lbTue := 0, lbThu, d424.plan

/-! **Boxes.** With no lid a size of 9 is as far from 12 as from 6. -/
/--
info: no result at this input, since these can't hold together:
  guard 1: 6·x ≤ 4
  guard 1: 4 ≤ 6·x
with lid = 0: size: exactly 3 more is enough (12); exactly 3 less is enough (6). Both are equally far
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_m172 lid := 0, size, boxes.replyAny (Request.any (boxes.input 9 5)) runX
/--
info: no result at this input, since these can't hold together:
  guard 1: 6·x ≤ 3
  guard 1: 3 ≤ 6·x
with lid = 0: size: exactly 4 more is enough (12); exactly 2 less is enough (6)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_m172 lid := 0, size, boxes.replyAny (Request.any (boxes.input 8 5)) runX

/-! **No size has a box with a lid of 7**, and a lid of 3 is enough alone. -/
/--
info: no result at this input, since these can't hold together:
  guard 1: 6·x ≤ 4
  guard 1: 4 ≤ 6·x
with lid = 7: size: no number helps while the other inputs stay as they are
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_m172 lid := 7, size, boxes.replyAny (Request.any (boxes.input 9 5)) runX
/--
info: no result at this input, since these can't hold together:
  guard 1: 6·x ≤ 4
  guard 1: 4 ≤ 6·x
with lid = 3: no change of size is needed
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_m172 lid := 3, size, boxes.replyAny (Request.any (boxes.input 9 5)) runX

/-! There is a result today, so nothing has to change. -/
/--
info: has a result: 1, with x = 1
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_m172 lid := 0, size, boxes.replyAny (Request.any (boxes.input 9 3)) runX

/-! The same input twice. -/
/-- error: #logic_neg_find: the second input has to be another one -/
#guard_msgs in
#logic_m172 lid := 0, lid, boxes.replyAny (Request.any (boxes.input 9 5)) runX

section Search

open Lean Meta Elab Command

/-- What the search and the kernel say about input `y` once `x` is `b`, with these limits. -/
def line (e : TermElabM Term) (x : Name) (b : Nat) (y : Name) (lim : M92Joint.Limits) : TermElabM Unit := do
  let a ← NegShow.ask (← e)
  let named (x : Name) := NegFind.Change.named a x
  logInfo ((← M172Seek.second a ⟨← named x, b⟩ (← named y) lim).text (toString x) b (toString y))

/-! **A second search that is stopped gives no number**, with one bit for each. The first change is still said. -/
/-- info: with lid = 0: size: whether another number helps is undecided, since the fast search reached one of its own limits -/
#guard_msgs in
run_elab line `(boxes.replyAny (Request.any (boxes.input 9 5)) runX) `lid 0 `size { NegFind.limits with caps := { table := 1, rounds := 1, final := 1 } }
/-- info: with lbTue = 0: lbThu: whether another number helps is undecided, since the fast search reached one of its own limits -/
#guard_msgs in
run_elab line `(d424.plan) `lbTue 0 `lbThu { NegFind.limits with caps := { table := 1, rounds := 1, final := 1 } }

/-! **Written again by hand**, with a lid of 0: the installed command says the same numbers. -/
/--
info: no result at this input, since these can't hold together:
  guard 1: 6·x ≤ 9
  guard 1: 9 ≤ 6·x
size: exactly 3 more is enough (12); exactly 3 less is enough (6)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := size) boxes.replyAny (Request.any (boxes.input 9 0)) runX

end Search

/-! ## What the answer means -/

local notation "boxes!" => boxes.negQuery.body
/-- Lid 5 and size 9. The last input comes first. -/
def today : Nums [.nat, .nat] := .cons (some 5) (.cons (some 9) .nil)
def noLid : Given := ⟨0, 0⟩


/-- **By hand**: with no lid, no size from 9 to 11 will do. The rows are `6x ≤ size`, `size ≤ 6x`, `1 ≤ x`, `x ≤ 3`, `0 ≤ 4`, and then the range: `9 ≤ size` (row 5) and `size ≤ 11` (row 6). So `2 ≤ x` and `x ≤ 1`. -/
def above : Derivation := ⟨[⟨.sum [(1, .row 1), (1, .row 5)], ([-6, 0], 9)⟩, ⟨.div 6 (.line 0), ([-1, 0], 2)⟩, ⟨.sum [(1, .row 0), (1, .row 6)], ([6, 0], -11)⟩, ⟨.div 6 (.line 2), ([1, 0], -1)⟩, ⟨.sum [(1, .line 1), (1, .line 3)], ([0, 0], 1)⟩], .line 4⟩
/-- The same for the sizes from 7 to 9. -/
def beneath : Derivation := ⟨[⟨.sum [(1, .row 1), (1, .row 6)], ([-6, 0], 7)⟩, ⟨.div 6 (.line 0), ([-1, 0], 2)⟩, ⟨.sum [(1, .row 0), (1, .row 5)], ([6, 0], -9)⟩, ⟨.div 6 (.line 2), ([1, 0], -1)⟩, ⟨.sum [(1, .line 1), (1, .line 3)], ([0, 0], 1)⟩], .line 4⟩

theorem twelve : given? today boxes! noLid 1 .atLeast (.upTo 12 above (some [2])) = .ok (.exactly 12) := rfl
theorem six : given? today boxes! noLid 1 .atMost (.upTo 6 beneath (some [1])) = .ok (.exactly 6) := rfl

noncomputable abbrev here : Env [.nat, .nat] := Inp.env (boxes.input 9 5)
theorem reads : M50Numbers.Reads here today := M50Numbers.Reads.number (M50Numbers.Reads.number (ρ := .nil) (ns := .nil) (fun x => nomatch x) 9) 5

/-- **What the tie says**: 12 and 6 are results without a lid, and any other size that has one there is at least as far from 9. -/
theorem three_means : Nearest.Means noLid here boxes! 1 9 (.tie 12 6) := nearest_ok (given_ok reads twelve) (given_ok reads six)

/-- **Another first change needs less**: with a lid of 4 a size of 10 is enough, one more than today. So 3 isn't the least change of the size, and no answer about one lid is about another. -/
theorem other_first : Given.At ⟨0, 4⟩ here boxes! 1 10 := M50Numbers.anyResult (us := [1]) (NegFind.Change.reads_put (NegFind.Change.reads_put reads 0 4) 1 10) rfl

/-- **The pair, written as one request**: size 12 and no lid. -/
theorem pair : ∃ v, Total v ∧ Derives (Inp.env (boxes.input 12 0)) boxes! v := (given_ok reads twelve).pair

/-- Written again with no lid, the request gets the same answer from step M167's check. -/
theorem again : (M167Repair.answer? (Inp.env (boxes.input 9 0)) boxes! 1 .atLeast (.upTo 12 above (some [2]))).toOption = some (.exactly 12) := rfl

/-! ## What is refused -/

/-- The same input twice, an input that isn't there, a number that is too far or in the other direction, and evidence for another lid. -/
theorem refused : given? today boxes! ⟨1, 0⟩ 1 .atLeast (.upTo 12 above (some [2])) = .error .first ∧ given? today boxes! ⟨2, 0⟩ 1 .atLeast (.upTo 12 above (some [2])) = .error .first ∧
    given? today boxes! noLid 1 .atMost (.upTo 12 above (some [2])) = .error (.second .direction) ∧ (given? today boxes! noLid 1 .atLeast (.upTo 18 above (some [3]))).toOption = none ∧
    (given? today boxes! ⟨0, 4⟩ 1 .atLeast (.upTo 12 above (some [2]))).toOption = none := ⟨rfl, rfl, rfl, by decide +kernel, by decide +kernel⟩

/-- **Without a plan the answer is only "at least"**, and then nothing is said about which direction is nearer. -/
theorem no_plan : given? today boxes! noLid 1 .atLeast (.upTo 12 above none) = .ok (.atLeast 12) ∧ nearest 9 (.atLeast 12) (.exactly 6) = .open_ := ⟨rfl, rfl⟩

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M172Fixed.given_reading' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms given_reading
/-- info: 'Cleap.Bridge.M172Fixed.Given.Means.pair' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Given.Means.pair
/-- info: 'Cleap.Bridge.M172Fixed.reentered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms reentered
/-- info: 'Cleap.Bridge.M172Fixed.nearest_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms nearest_ok
/-- info: 'Cleap.Tests.M172Tests.three_means' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms three_means

end Cleap.Tests.M172Tests
