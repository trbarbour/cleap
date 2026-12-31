import Cleap.Bridge.M180Client
import Cleap.Bridge.M201Client
import Cleap.Bridge.NegFind

/-!
# Cleap.Tests.M201Tests: how much is excluded where an alternative's result is a sum (steps M201 and M201A)

doc/TASK-LEAN-AFTER-1508.md M201; doc/reports/REPORT-M201.md, doc/reports/REPORT-M201A.md. The explanations are computed again in each build. `scripts/m201` has all 66 answers that step M191A left open and more, and reads the texts back.
-/

open Cleap.Source (Total Derives Val)
open Cleap.Bridge Cleap.Bridge.NegTable
open Cleap.Bridge.M177Tree Cleap.Bridge.M191Parts Cleap.Bridge.M201Sum Cleap.Bridge.M201Client

namespace Cleap.Tests.M201Tests

/-! ## Explanations

One of the 66: `x` from `6x = 6`, or `x + x`. Step M191 said nothing of the query, since it couldn't read the second alternative. -/

def runS : RunReport M180Client.boxes.ctx M180Client.boxes.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
/--
info: certified: this value is excluded, by the rule alternatives (tree alternatives(valueGuard, outsideImage); witnessed at the canonical valuation of the input)
reason: each of the 2 alternatives excludes it:
  alternative 1 (left): the one preimage 3 of the private unknown fails guard 2: 6 * x = size (6 * 3 = 6) is false
  alternative 2 (right): no preimage: every result at this input is a multiple of 2
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded: 3 is no result. This evidence says nothing about any other number
alternative 1 of 2: none is 3 or more, by guard 2:
  guard 2: 6·x = 6
  in 2 cases:
    if x ≤ 2: none is 3 or more
    if x ≥ 3: no result, by guard 2
alternative 2 of 2: none is 3, whatever its guards say
  in 2 cases:
    if x ≤ 1: none is 3 or more
    if x ≥ 2: none is 3 or less
checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_show (explaining) M180Client.boxes.reply (Request.value (M180Client.boxes.input 6) (.ofNat 3)) runS

/-! **Opposed.** `a + a` from 8 on, or `a` up to 2: the first excludes 6 and less, the second 6 and more. Together that is 6 alone. -/
/--
info: certified: this value is excluded, by the rule alternatives (tree alternatives(valueGuard, valueGuard); witnessed at the canonical valuation of the input)
reason: each of the 2 alternatives excludes it:
  alternative 1 (left): the one preimage 3 of the private unknown fails guard 1: low ≤ a (4 ≤ 3) is false
  alternative 2 (right): the one preimage 6 of the private unknown fails guard 1: a ≤ high (6 ≤ 2) is false
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded: 6 is no result. This evidence says nothing about any other number
alternative 1 of 2: none is 6 or less, by guard 1:
  guard 1: 4 ≤ a
  in 2 cases:
    if a ≤ 3: no result, by guard 1
    if a ≥ 4: none is 6 or less
alternative 2 of 2: none is 6 or more, by guard 1 (guard 2 of the query):
  guard 1: a ≤ 2
  in 2 cases:
    if a ≤ 5: none is 6 or more
    if a ≥ 6: no result, by guard 1
checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_show (explaining) opposed.reply (Request.value (opposed.input 4 2) (.ofNat 6)) runO

/-! **`x + y` isn't `x + x`.** For 5 the first is bounded by both of its guards, and the second can't be odd. -/
/--
info: certified: this value is excluded, by the rule alternatives (tree alternatives(fibreCover(guard 2, guard 1), outsideImage); witnessed at the canonical valuation of the input)
reason: each of the 2 alternatives excludes it:
  alternative 1 (left): each of the 6 preimages fails a guard (v is the value):
    x from 0 to 2 and y from 5 to 3: guard 2, y ≤ 2, fails (x from 0 to v - 3)
    x from 2 to 5 and y from 3 to 0: guard 1, x ≤ low, fails (x from low + 1 to v)
  alternative 2 (right): no preimage: every result at this input is a multiple of 2
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded: 5 is no result. This evidence says nothing about any other number
alternative 1 of 2: none is 5 or more, by guards 1 and 2:
  guard 1: x ≤ 1
  guard 2: y ≤ 2
  in 3 cases:
    if y ≤ 3 and x ≤ 1: none is 5 or more
    if y ≤ 3 and x ≥ 2: no result, by guard 1
    if y ≥ 4: no result, by guard 2
alternative 2 of 2: none is 5, whatever its guards say
  in 2 cases:
    if x ≤ 2: none is 5 or more
    if x ≥ 3: none is 5 or less
checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_show (explaining) beside.reply (Request.value (beside.input 1) (.ofNat 5)) runB

/-! **Another name for `x`** is still `x`: `x + same` can't be odd, but `x + y` can, and there two guards say that it is more than 5. -/
/--
info: certified: this value is excluded, by the rule alternatives (tree alternatives(outsideImage, fibreCover(guard 2, guard 1)); witnessed at the canonical valuation of the input)
reason: each of the 2 alternatives excludes it:
  alternative 1 (left): no preimage: every result at this input is a multiple of 2
  alternative 2 (right): each of the 6 preimages fails a guard (v is the value):
    x from 0 to 2 and y from 5 to 3: guard 2, low + 1 ≤ x, fails (x from 0 to low)
    x from 3 to 5 and y from 2 to 0: guard 1, low + 1 ≤ y, fails (x from v - low to v)
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded: 5 is no result. This evidence says nothing about any other number
alternative 1 of 2: none is 5, whatever its guards say
  in 2 cases:
    if x ≤ 2: none is 5 or more
    if x ≥ 3: none is 5 or less
alternative 2 of 2: none is 5 or less, by guards 1 and 2 (guards 3 and 4 of the query):
  guard 1: 3 ≤ y
  guard 2: 3 ≤ x
  in 3 cases:
    if y ≤ 2: no result, by guard 1
    if y ≥ 3 and x ≤ 2: no result, by guard 2
    if y ≥ 3 and x ≥ 3: none is 5 or less
checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_show (explaining) twin.reply (Request.value (twin.input 2) (.ofNat 5)) runT

/-! **A guard after a name, and a guard before the choice** have their own places. -/
/--
info: certified: this value is excluded, by the rule alternatives (tree alternatives(valueGuard, valueGuard); witnessed at the canonical valuation of the input)
reason: each of the 2 alternatives excludes it:
  alternative 1 (left): the one preimage 3 of the private unknown fails guard 2: x ≤ low (3 ≤ 2) is false
  alternative 2 (right): the one preimage 6 of the private unknown fails guard 1: 2 * low + 5 ≤ x (2 * 2 + 5 ≤ 6) is false
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded: 6 is no result. This evidence says nothing about any other number
alternative 1 of 2: none is 6 or more, by guard 2:
  guard 2: x ≤ 2
  in 2 cases:
    if x ≤ 2: none is 6 or more
    if x ≥ 3: no result, by guard 2
alternative 2 of 2: none is 6 or less, by guard 1 (guard 3 of the query):
  guard 1: 9 ≤ x
  in 2 cases:
    if x ≤ 8: no result, by guard 1
    if x ≥ 9: none is 6 or less
checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_show (explaining) later.reply (Request.value (later.input 2) (.ofNat 6)) runL
/--
info: certified: this value is excluded, by the rule alternatives (tree alternatives(fibreCover(guard 1), valueClash(guard 2, private numbers at least 1, 0)); witnessed at the canonical valuation of the input)
reason: each of the 2 alternatives excludes it:
  alternative 1 (left): each of the 3 preimages fails a guard (v is the value):
    x from 0 to 2 and y from 2 to 0: guard 1, x + y ≤ low, fails (x from 0 to v)
  alternative 2 (right): the value fixes one private unknown, and with it guard 2 fails at x = 1 and y = 0 and above, where the other guards allow nothing smaller
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded: 2 is no result. This evidence says nothing about any other number
alternative 1 of 2: none is 2 or more, by guard 1:
  guard 1: x + y ≤ 1
  in 5 cases:
    if y = 0 and x ≤ 1: none is 2 or more
    if y = 0 and x ≥ 2: no result, by guard 1
    if y = 1 and x = 0: none is 2 or more
    if y = 1 and x ≥ 1: no result, by guard 1
    if y ≥ 2: no result, by guard 1
alternative 2 of 2: none is 2 or less, by guard 2:
  guard 2: 3 ≤ x
  in 2 cases:
    if x ≤ 2: no result, by guard 2
    if x ≥ 3: none is 2 or less
checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_show (explaining) before.reply (Request.value (before.input 1) (.ofNat 2)) runF

/-! **Partly outside.** The second result adds a `match`. Its guards leave no result, so its value isn't needed. -/
/--
info: certified: this value is excluded, by the rule alternatives (tree alternatives(valueClash(guard 1, private numbers at least 2, 0), guardsClash(guard 1, private numbers at least 0, 4)); witnessed at the canonical valuation of the input)
reason: each of the 2 alternatives excludes it:
  alternative 1 (left): the value fixes one private unknown, and with it guard 1 fails at a = 2 and b = 0 and above, where the other guards allow nothing smaller
  alternative 2 (right): no result, since guard 1 fails at private numbers 0, 4 and above, where the other guards allow nothing smaller
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded: no result is 4 or less
alternative 1 of 2: none is 4 or less, by guard 1:
  guard 1: 3 ≤ a
  in 2 cases:
    if a ≤ 2: no result, by guard 1
    if a ≥ 3: none is 4 or less
alternative 2 of 2: no result, by guards 1 and 2 (guards 2 and 3 of the query):
  guard 1: b ≤ 3
  guard 2: 4 ≤ b
  in 2 cases:
    if b ≤ 3: no result, by guard 2
    if b ≥ 4: no result, by guard 1
checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_show (explaining) partly.reply (Request.value (partly.input 3) (.ofNat 4)) runP

/-! **Not enough evidence**: the table has none about three unknowns, or about `3x`. Nothing is searched for, and nothing is said. -/
/--
info: unanswered: no rule of the table applies (the checker is exact for the table at this input)
reason: alternative 1 is undecided: the result is not read (a sum of numbers that reads one private unknown, or each of two once)
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded isn't said: the table has no evidence at this request
-/
#guard_msgs in
#logic_neg_show (explaining) many.reply (Request.value (many.input 2) (.ofNat 5)) runM
/--
info: unanswered: no rule of the table applies (the checker is exact for the table at this input)
reason: alternative 1 is undecided: the result is not read (a sum of numbers that reads one private unknown, or each of two once)
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded isn't said: the table has no evidence at this request
-/
#guard_msgs in
#logic_neg_show (explaining) named.reply (Request.value (named.input 1) (.ofNat 1)) runN

/-! ## Wrong evidence, for `opposed` at 4 and 2 and the number 6

The kernel's check counts the pieces. Exchanged pieces don't fit, and evidence of another kind isn't turned into a tree where the sum can have the value. -/

open Lean Meta Elab in
/-- The explanation with other evidence. -/
def damaged (change : List ValRule.LineCert → List ValRule.LineCert) : TermElabM Unit := do
  match ← M191Explain.explained (← NegShow.ask (← `(opposed.reply (Request.value (opposed.input 4 2) (.ofNat 6)) runO))) change with
  | .ok x => logInfo x.text
  | .error w => logInfo w.text

/--
info: how much is excluded isn't said: there isn't one piece of evidence for each alternative
-/
#guard_msgs in
run_elab damaged (·.dropLast)
/--
info: how much is excluded isn't said: there isn't one piece of evidence for each alternative
-/
#guard_msgs in
run_elab damaged fun cs => cs ++ cs
/--
info: how much is excluded isn't said, since not every alternative's evidence can be read:
  alternative 1 (guardsCycle): the guards contradict one another in a cycle, and that may take exact integer bound tightening, which adding up guards can't show
  alternative 2 (guardsCycle): the guards contradict one another in a cycle, and that may take exact integer bound tightening, which adding up guards can't show
-/
#guard_msgs in
run_elab damaged fun cs => cs.map fun _ => .guardsCycle 0 [0, 1]

/-! ## What is read of a sum -/

local notation "twin!" => twin.negQuery.body
local notation "opposed!" => opposed.negQuery.body
/-- The inputs of `twin`. -/
abbrev at2 := NegTable.Inp.env (twin.input 2)

/-- **A coefficient for each unknown**, `y` first: `x + same` is `2x`, and `x + y` is a sum of two. -/
theorem read_apart : (Alts.lines twin!).map (fun l => (M170Value.planOf (M50Numbers.read at2) l.2).map (·.result.cs)) = [some [0, 2], some [1, 1]] := by with_unfolding_all rfl

/-! ## The check -/

abbrev at42 := NegTable.Inp.env (opposed.input 4 2)
/-- What is said of 6: what it excludes, and for each alternative what and by which guards. -/
noncomputable def told (ts : List Evidence) : Except Miss (M168Split.Joint × List (M168Split.Joint × List Nat)) := (explainPieces at42 opposed! (.ofNat 6) ts).map fun xs => (M201Sum.joined xs, xs.map fun x => (x.scope, x.shown))

/-- Twice `4 ≤ a` and "`2·a` is at most 6". The rows are the guard, "at most" and "at least". -/
def low : Evidence := .sum (.leaf ⟨[2, 1, 0], []⟩)
/-- `a ≤ 2` and "`a` is at least 6". -/
def high : Evidence := .plain true (.leaf ⟨[1, 0, 1], []⟩)

theorem both : told [low, high] = .ok (.only, [(.upTo, [0]), (.from, [0])]) := by with_unfolding_all rfl

/-- **Refused**: too few or too many, exchanged, a guard with too small a multiplier, both rows of the value, a multiplier for a row that isn't there, and a guard left out. -/
theorem refused : told [low] = .error .count ∧ told [low, high, high] = .error .count ∧ told [high, low] = .error (.refused 0 .unread) ∧
    told [.sum (.leaf ⟨[1, 1, 0], []⟩), high] = .error (.refused 0 .wrong) ∧ told [.sum (.leaf ⟨[0, 1, 1], []⟩), high] = .error (.refused 0 .wrong) ∧
    told [.sum (.leaf ⟨[2, 1, 0, 1], []⟩), high] = .error (.refused 0 .wrong) ∧ told [.sum (.leaf ⟨[0, 1, 0], []⟩), high] = .error (.refused 0 .wrong) := by with_unfolding_all exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **So 6 isn't a result of the query itself.** -/
theorem six_excluded : ¬ Derives at42 opposed! (.ofNat 6) := fun hd => by
  cases h : explainPieces at42 opposed! (.ofNat 6) [low, high] with
  | error m => exact absurd (congrArg Except.toOption both) (by unfold told; rw [h]; nofun)
  | ok xs => exact (pieces_ok h).query (Total.ofNat 6) (PairSound.num?_ofNat 6) (PairSound.num?_ofNat 6) out_self hd

/-! ## The theorems -/

/--
info: 'Cleap.Bridge.M201Sum.accepted_means' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms accepted_means
/--
info: 'Cleap.Bridge.M201Sum.sum_ok' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms sum_ok
/--
info: 'Cleap.Bridge.M201Sum.pieces_ok' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms pieces_ok
/--
info: 'Cleap.Bridge.M191Parts.place_there' depends on axioms: [propext, Quot.sound]
---
info: 'Cleap.Bridge.M201Sum.place_there' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms place_there
/--
info: 'Cleap.Tests.M201Tests.six_excluded' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms six_excluded

end Cleap.Tests.M201Tests
