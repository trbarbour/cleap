import Cleap.Bridge.M180Client
import Cleap.Bridge.M191Client
import Cleap.Bridge.M8Client
import Cleap.Bridge.M9Client

/-!
# Cleap.Tests.M191Tests: how much a table's evidence excludes where the query has a choice (steps M191 and M191A)

doc/TASK-LEAN-AFTER-1440.md M191; doc/reports/REPORT-M191.md, doc/reports/REPORT-M191A.md. The explanations are computed again in each build. `scripts/m191` has all 126 answers of step M184 and more, and reads the texts back.
-/

open Cleap.Source (Total Derives Val)
open Cleap.Bridge Cleap.Bridge.NegTable
open Cleap.Bridge.M177Tree Cleap.Bridge.M191Parts Cleap.Bridge.M191Client

namespace Cleap.Tests.M191Tests

/-! ## Explanations -/

/-! **Opposed bounds.** One alternative excludes 5 and more, the other 5 and less. Together that is 5 alone. Each has a guard 1, and they are two guards of the query. -/
/--
info: certified: this value is excluded, by the rule alternatives (tree alternatives(valueGuard, valueGuard); witnessed at the canonical valuation of the input)
reason: each of the 2 alternatives excludes it:
  alternative 1 (left): the one preimage 5 of the private unknown fails guard 1: a ≤ low (5 ≤ 3) is false
  alternative 2 (right): the one preimage 5 of the private unknown fails guard 1: high ≤ a (7 ≤ 5) is false
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded: 5 is no result. This evidence says nothing about any other number
alternative 1 of 2: none is 5 or more, by guard 1:
  guard 1: a ≤ 3
  in 2 cases:
    if a ≤ 4: none is 5 or more
    if a ≥ 5: no result, by guard 1
alternative 2 of 2: none is 5 or less, by guard 1 (guard 2 of the query):
  guard 1: 7 ≤ a
  in 2 cases:
    if a ≤ 6: no result, by guard 1
    if a ≥ 7: none is 5 or less
checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_show (explaining) apart.reply (.value (apart.input 3 7) (.ofNat 5)) runA

/-! **An alternative without a result.** The table's evidence is about the number 5 only, and so is what is said of this alternative. -/
/--
info: certified: this value is excluded, by the rule alternatives (tree alternatives(valueClash(guard 1, private numbers at least 5, 6), valueClash(guard 1, private numbers at least 5, 0)); witnessed at the canonical valuation of the input)
reason: each of the 2 alternatives excludes it:
  alternative 1 (left): the value fixes one private unknown, and with it guard 1 fails at a = 5 and b = 6 and above, where the other guards allow nothing smaller
  alternative 2 (right): the value fixes one private unknown, and with it guard 1 fails at a = 5 and b = 0 and above, where the other guards allow nothing smaller
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded: 5 is no result. This evidence says nothing about any other number
alternative 1 of 2: none is 5, by guards 1 and 2:
  guard 1: b ≤ a
  guard 2: a + 1 ≤ b
  in 4 cases:
    if a ≤ 4: none is 5 or more
    if a ≥ 5 and b ≤ 5: no result, by guard 2
    if a = 5 and b ≥ 6: no result, by guard 1
    if a ≥ 6 and b ≥ 6: none is 5 or less
alternative 2 of 2: none is 5 or more, by guard 1 (guard 3 of the query):
  guard 1: a ≤ 3
  in 2 cases:
    if a ≤ 4: none is 5 or more
    if a ≥ 5: no result, by guard 1
checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_show (explaining) empty.reply (.value (empty.input 3) (.ofNat 5)) runE

/-! Where the evidence is about the guards alone, the alternative takes nothing away. -/
/--
info: certified: this value is excluded, by the rule alternatives (tree alternatives(valueClash(guard 1, private numbers at least 1, 0), guardsClash(guard 2, private numbers at least 0, 5)); witnessed at the canonical valuation of the input)
reason: each of the 2 alternatives excludes it:
  alternative 1 (left): the value fixes one private unknown, and with it guard 1 fails at a = 1 and b = 0 and above, where the other guards allow nothing smaller
  alternative 2 (right): no result, since guard 2 fails at private numbers 0, 5 and above, where the other guards allow nothing smaller
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded: no result is 1 or less
alternative 1 of 2: none is 1 or less, by guard 1:
  guard 1: 5 ≤ a
  in 2 cases:
    if a ≤ 4: no result, by guard 1
    if a ≥ 5: none is 1 or less
alternative 2 of 2: no result, by guards 1 and 2 (guards 3 and 4 of the query):
  guard 1: 5 ≤ b
  guard 2: b ≤ 3
  in 2 cases:
    if b ≤ 4: no result, by guard 1
    if b ≥ 5: no result, by guard 2
checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_show (explaining) M8Client.unreadSide.reply (.value (M8Client.unreadSide.input 5 3) (.ofNat 1)) M8Client.runU

/-! **A guard before the choice** has the same place for both, and the guards after it don't. -/
/--
info: certified: this value is excluded, by the rule alternatives (tree alternatives(valueClash(guard 1, private numbers at least 4, 0), valueClash(guard 2, private numbers at least 6, 4)); witnessed at the canonical valuation of the input)
reason: each of the 2 alternatives excludes it:
  alternative 1 (left): the value fixes one private unknown, and with it guard 1 fails at a = 4 and b = 0 and above, where the other guards allow nothing smaller
  alternative 2 (right): the value fixes one private unknown, and with it guard 2 fails at a = 6 and b = 4 and above, where the other guards allow nothing smaller
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded: no result is 4 or less
alternative 1 of 2: none is 4 or less, by guard 1:
  guard 1: 6 ≤ a
  in 2 cases:
    if a ≤ 5: no result, by guard 1
    if a ≥ 6: none is 4 or less
alternative 2 of 2: none is 4 or less, by guards 1 and 2 (guards 1 and 4 of the query):
  guard 1: 6 ≤ a
  guard 2: a ≤ b
  in 3 cases:
    if a ≤ 5: no result, by guard 1
    if a ≥ 6 and b ≤ 5: no result, by guard 2
    if a ≥ 6 and b ≥ 6: none is 4 or less
checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_show (explaining) before.reply (.value (before.input 6) (.ofNat 4)) runB

/-! **Three alternatives**, one with cases. The last one is the number `k` and has no guards. With `k = 5` a side is excluded, with `k = 0` only the number. -/
/--
info: certified: this value is excluded, by the rule alternatives (tree alternatives(valueClash(tree of 5 nodes, 4 cases refuted), valueClash(guard 1, private numbers at least 1, 0, 0), outsideImage); witnessed at the canonical valuation of the input)
reason: each of the 3 alternatives excludes it:
  alternative 1 (left): with the value's equation, each way to share out what a guard lacks is refuted (tree of 5 nodes, 4 cases refuted)
  alternative 2 (right, left): the value fixes one private unknown, and with it guard 1 fails at a = 1, x = 0 and y = 0 and above, where the other guards allow nothing smaller
  alternative 3 (right, right): no preimage: the one result at this input is 5
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded: no result is 1 or less
alternative 1 of 3: none is 1 or less, by guards 1, 2 and 3:
  guard 1: 3 ≤ x + y
  guard 2: x ≤ a
  guard 3: y ≤ a
  in 5 cases:
    if y ≤ 1 and x ≤ 1: no result, by guard 1
    if y ≤ 1 and x ≥ 2 and a ≤ 1: no result, by guard 2
    if y ≤ 1 and x ≥ 2 and a ≥ 2: none is 1 or less
    if y ≥ 2 and a ≤ 1: no result, by guard 3
    if y ≥ 2 and a ≥ 2: none is 1 or less
alternative 2 of 3: none is 1 or less, by guard 1 (guard 4 of the query):
  guard 1: 4 ≤ a
  in 2 cases:
    if a ≤ 3: no result, by guard 1
    if a ≥ 4: none is 1 or less
alternative 3 of 3: none is 1 or less, whatever its guards say
checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_show (explaining) three.reply (.value (three.input 5) (.ofNat 1)) runT
/--
info: certified: this value is excluded, by the rule alternatives (tree alternatives(valueClash(tree of 5 nodes, 4 cases refuted), valueClash(guard 1, private numbers at least 1, 0, 0), outsideImage); witnessed at the canonical valuation of the input)
reason: each of the 3 alternatives excludes it:
  alternative 1 (left): with the value's equation, each way to share out what a guard lacks is refuted (tree of 5 nodes, 4 cases refuted)
  alternative 2 (right, left): the value fixes one private unknown, and with it guard 1 fails at a = 1, x = 0 and y = 0 and above, where the other guards allow nothing smaller
  alternative 3 (right, right): no preimage: the one result at this input is 0
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded: 1 is no result. This evidence says nothing about any other number
alternative 1 of 3: none is 1 or less, by guards 1, 2 and 3:
  guard 1: 3 ≤ x + y
  guard 2: x ≤ a
  guard 3: y ≤ a
  in 5 cases:
    if y ≤ 1 and x ≤ 1: no result, by guard 1
    if y ≤ 1 and x ≥ 2 and a ≤ 1: no result, by guard 2
    if y ≤ 1 and x ≥ 2 and a ≥ 2: none is 1 or less
    if y ≥ 2 and a ≤ 1: no result, by guard 3
    if y ≥ 2 and a ≥ 2: none is 1 or less
alternative 2 of 3: none is 1 or less, by guard 1 (guard 4 of the query):
  guard 1: 4 ≤ a
  in 2 cases:
    if a ≤ 3: no result, by guard 1
    if a ≥ 4: none is 1 or less
alternative 3 of 3: none is 1 or more, whatever its guards say
checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_show (explaining) three.reply (.value (three.input 0) (.ofNat 1)) runT

/-! **Any result**, with a cycle in the second alternative that is one sum. -/
/--
info: certified: no result at this input, by the rule alternatives (tree alternatives(guardsClash(guard 2, private numbers at least 5, 0), guardsClash(cycle of 2 differences)); every total output excluded)
reason: none of the 2 alternatives has a result:
  alternative 1 (left): no result, since guard 2 fails at private numbers 5, 0 and above, where the other guards allow nothing smaller
  alternative 2 (right): no result, since the guards contradict one another: b ≥ a (guard 1), a ≥ b + 1 (guard 2); together b ≥ b + 1
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded: there is no result at all
alternative 1 of 2: no result, by guards 1 and 2:
  guard 1: 5 ≤ a
  guard 2: a ≤ 3
  in 2 cases:
    if a ≤ 4: no result, by guard 1
    if a ≥ 5: no result, by guard 2
alternative 2 of 2: no result, by guards 1 and 2 (guards 3 and 4 of the query):
  guard 1: a ≤ b
  guard 2: b + 1 ≤ a
checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_show (explaining) M8Client.sides.replyAny (Request.any (M8Client.sides.input 5 3)) M8Client.runD

/-! **One name for a choice**, read by both guards: the same guards say other things in each alternative. -/
/--
info: certified: this value is excluded, by the rule alternatives (tree alternatives(valueGuard, valueGuard); witnessed at the canonical valuation of the input)
reason: each of the 2 alternatives excludes it:
  alternative 1 (left): the one preimage 1 of the private unknown fails guard 2: lo + 1 ≤ a (3 + 1 ≤ 1) is false
  alternative 2 (right): the one preimage 0 of the private unknown fails guard 2: lo ≤ a (3 ≤ 0) is false
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded: no result is 1 or less
alternative 1 of 2: none is 1 or less, by guard 2:
  guard 2: 4 ≤ a
  in 2 cases:
    if a ≤ 3: no result, by guard 2
    if a ≥ 4: none is 1 or less
alternative 2 of 2: none is 1 or less, by guard 2:
  guard 2: 3 ≤ a
  in 2 cases:
    if a ≤ 2: no result, by guard 2
    if a ≥ 3: none is 1 or less
checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_show (explaining) M8Client.readTwice.reply (.value (M8Client.readTwice.input 3) (.ofNat 1)) M8Client.runR

/-! **The result of the second alternative is `x + x`.** Its evidence is read since step M201A (`M201Tests`). -/
/--
info: certified: this value is excluded, by the rule alternatives (tree alternatives(valueGuard, outsideImage); witnessed at the canonical valuation of the input)
reason: each of the 2 alternatives excludes it:
  alternative 1 (left): the one preimage 1 of the private unknown fails guard 2: 6 * x = size (6 * 1 = 0) is false
  alternative 2 (right): no preimage: every result at this input is a multiple of 2
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded: 1 is no result. This evidence says nothing about any other number
alternative 1 of 2: none is 1 or more, by guard 2:
  guard 2: 6·x = 0
  in 2 cases:
    if x = 0: none is 1 or more
    if x ≥ 1: no result, by guard 2
alternative 2 of 2: none is 1, whatever its guards say
  in 2 cases:
    if x = 0: none is 1 or more
    if x ≥ 1: none is 1 or less
checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_show (explaining) M180Client.boxes.reply (.value (M180Client.boxes.input 0) (.ofNat 1)) M180Client.run

/-! **Two guards that push each other up** without an end: with the number in place it comes to one. -/
/--
info: certified: this value is excluded, by the rule alternatives (tree alternatives(valueClash(guard 1, private numbers at least 5, 0), valueClash(guard 1, private numbers at least 5, 5)); witnessed at the canonical valuation of the input)
reason: each of the 2 alternatives excludes it:
  alternative 1 (left): the value fixes one private unknown, and with it guard 1 fails at a = 5 and b = 0 and above, where the other guards allow nothing smaller
  alternative 2 (right): the value fixes one private unknown, and with it guard 1 fails at a = 5 and b = 5 and above, where the other guards allow nothing smaller
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded: 5 is no result. This evidence says nothing about any other number
alternative 1 of 2: none is 5 or more, by guard 1:
  guard 1: a ≤ 3
  in 2 cases:
    if a ≤ 4: none is 5 or more
    if a ≥ 5: no result, by guard 1
alternative 2 of 2: none is 5, by guard 1 (guard 2 of the query):
  guard 1: 2·a = 2·b + 1
  in 4 cases:
    if a ≤ 4: none is 5 or more
    if a ≥ 5 and b ≤ 4: no result, by guard 1
    if a = 5 and b ≥ 5: no result, by guard 1
    if a ≥ 6 and b ≥ 5: none is 5 or less
checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_show (explaining) odd.reply (.value (odd.input 3) (.ofNat 5)) runO

/-! Where the number is a result there is no evidence, and nothing to explain. -/
/--
info: has a result: 2, with a = 2 (checked: every guard holds there, and the result is the requested value)
the result is alternative 1 of 2 (left)
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded isn't said: the table has no evidence at this request
-/
#guard_msgs in
#logic_neg_show (explaining) apart.reply (.value (apart.input 3 7) (.ofNat 2)) runA

section Damaged

open Lean Meta Elab Command

/-- The explanation of the answer `e` with other evidence. -/
def damaged (e : TermElabM Term) (change : List ValRule.LineCert → List ValRule.LineCert) : TermElabM Unit := do
  match ← M191Explain.explained (← NegShow.ask (← e)) change with
  | .ok x => logInfo x.text
  | .error w => logInfo w.text

/-! **A missing certificate, and one too many.** The kernel's check counts the alternatives itself. -/
/-- info: how much is excluded isn't said: there isn't one piece of evidence for each alternative -/
#guard_msgs in
run_elab damaged `(apart.reply (.value (apart.input 3 7) (.ofNat 5)) runA) (·.dropLast)
/-- info: how much is excluded isn't said: there isn't one piece of evidence for each alternative -/
#guard_msgs in
run_elab damaged `(apart.reply (.value (apart.input 3 7) (.ofNat 5)) runA) fun cs => cs ++ cs
/-! **Evidence of another kind**: a cycle that isn't there, and a value that the result could have as far as its form goes. -/
/--
info: how much is excluded isn't said, since not every alternative's evidence can be read:
  alternative 1 (guardsCycle): the guards contradict one another in a cycle, and that may take exact integer bound tightening, which adding up guards can't show
  alternative 2 (guardsCycle): the guards contradict one another in a cycle, and that may take exact integer bound tightening, which adding up guards can't show
-/
#guard_msgs in
run_elab damaged `(apart.reply (.value (apart.input 3 7) (.ofNat 5)) runA) fun cs => cs.map fun _ => .guardsCycle 0 [0, 1]
/--
info: how much is excluded isn't said, since not every alternative's evidence can be read:
  alternative 1 (outsideImage): the evidence goes over the numbers that give this one value, so it is about no other
  alternative 2 (outsideImage): the evidence goes over the numbers that give this one value, so it is about no other
-/
#guard_msgs in
run_elab damaged `(apart.reply (.value (apart.input 3 7) (.ofNat 5)) runA) fun cs => cs.map fun _ => .outsideImage

end Damaged

/-! ## By hand, for `apart` at 3 and 7 and the number 5

The rows of an alternative are its guard, then "the result is at most 5" and "at least 5". -/

local notation "apart!" => apart.negQuery.body
local notation "at37" => Inp.env (apart.input 3 7)
/-- From `a ≤ 3` and `5 ≤ a`. -/
def below : Bool × Tree := (true, .leaf ⟨[1, 0, 1], []⟩)
/-- From `7 ≤ a` and `a ≤ 5`. -/
def above : Bool × Tree := (true, .leaf ⟨[1, 1, 0], []⟩)

/-- What the check says of a list of trees: what is excluded together and by each, and the guards, with their numbers in the alternatives. -/
noncomputable def told (ts : List (Bool × Tree)) : Except Miss (M168Split.Joint × List (M168Split.Joint × List Nat)) :=
  (explainParts at37 apart! (.ofNat 5) ts).map fun xs => (joined xs, xs.map fun x => (x.scope, x.shown))

theorem opposed : told [below, above] = .ok (.only, [(.from, [0]), (.upTo, [0])]) := by with_unfolding_all rfl

/-- **The first guard of each alternative is another guard of the query.** -/
theorem two_places : placesOf 0 apart! = [[0], [1]] := by with_unfolding_all rfl

/-- **What it means**: 5 is no result. -/
theorem five_excluded : ¬ Derives at37 apart! (.ofNat 5) := fun hd => by
  cases h : explainParts at37 apart! (.ofNat 5) [below, above] with
  | error m => exact absurd (congrArg Except.toOption opposed) (by unfold told; rw [h]; nofun)
  | ok xs => exact (parts_ok h).query (Total.ofNat 5) (PairSound.num?_ofNat 5) (PairSound.num?_ofNat 5) out_self hd

/-- **3 and 7 are results**, so no more than 5 alone could be said from both sides. -/
theorem both_sides : Derives at37 apart! (.ofNat 3) ∧ Derives at37 apart! (.ofNat 7) := by
  constructor
  · exact .let_ (u := .ofNat 3) .free (.choiceL (.guard (.atom (s := -0) (by with_unfolding_all rfl) (by with_unfolding_all rfl)) (.var (Cleap.Source.Le.refl _))))
  · exact .let_ (u := .ofNat 7) .free (.choiceR (.guard (.atom (s := -0) (by with_unfolding_all rfl) (by with_unfolding_all rfl)) (.var (Cleap.Source.Le.refl _))))

/-- **Refused**: one tree missing, one too many, the two exchanged, and a tree of one alternative for both. -/
theorem refused : told [below] = .error .count ∧ told [below, above, above] = .error .count ∧ told [above, below] = .error (.refused 0 .wrong) ∧ told [below, below] = .error (.refused 1 .wrong) := by
  with_unfolding_all exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Refused**: "no result" where only the number is excluded. -/
theorem not_none : explainNone at37 apart! [.leaf ⟨[1], []⟩, .leaf ⟨[1], []⟩] = .error (.refused 0 .wrong) := by with_unfolding_all rfl

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M191Parts.places_alts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms places_alts
/-- info: 'Cleap.Bridge.M191Parts.place_there' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms place_there
/-- info: 'Cleap.Bridge.M191Parts.joined_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms joined_iff
/-- info: 'Cleap.Bridge.M191Parts.joined_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms joined_empty
/-- info: 'Cleap.Bridge.M191Parts.parts_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms parts_ok
/-- info: 'Cleap.Bridge.M191Parts.none_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms none_ok
/-- info: 'Cleap.Tests.M191Tests.five_excluded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms five_excluded

end Cleap.Tests.M191Tests
