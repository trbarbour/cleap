import Cleap.Bridge.M7Client
import Cleap.Bridge.M214Client
import Cleap.Bridge.M214Explain
import Cleap.Bridge.NegFind

/-!
# Cleap.Tests.M214Tests: how much is excluded where the result of a query without a choice is a sum (step M214)

doc/TASK-LEAN-AFTER-1570.md M214; doc/reports/REPORT-M214.md. The explanations are computed again in each build. `scripts/m214` has 2,847 requests and reads the texts back.
-/

open Cleap.Source (Total Derives)
open Cleap.Bridge Cleap.Bridge.NegTable
open Cleap.Bridge.M201Sum Cleap.Bridge.M214Client

namespace Cleap.Tests.M214Tests

/-! ## `x + x` and `x + y`

`double` and `pair` have the same guards about `x`: at least 1 and at most 3. Asked for 5, `x + x` is above 5 or below it, but never 5, and nothing is said of other numbers. -/

/--
info: certified: this value is excluded, by the rule outsideImage (tree outsideImage; witnessed at the canonical valuation of the input)
reason: no preimage: every result at this input is a multiple of 2
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded: 5 is no result. This evidence says nothing about any other number
in 2 cases:
  if x ≤ 2: none is 5 or more
  if x ≥ 3: none is 5 or less
checked by the kernel on the query itself
-/
#guard_msgs in
#m214_show double.reply (Request.value (double.input 1 3) (.ofNat 5)) runD

/-! `x + y`, with `y` at most 1, is at most 4. So for 5 every larger number is excluded too, and by other guards. -/
/--
info: certified: this value is excluded, by the rule fibreCover (tree fibreCover(guard 3, guard 2); witnessed at the canonical valuation of the input)
reason: each of the 6 preimages fails a guard (v is the value):
  x from 0 to 3 and y from 5 to 2: guard 3, y ≤ 1, fails (x from 0 to v - 2)
  x from 4 to 5 and y from 1 to 0: guard 2, x ≤ high, fails (x from high + 1 to v)
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded: no result is 5 or more
by guards 2 and 3 alone:
  guard 2: x ≤ 3
  guard 3: y ≤ 1
in 3 cases:
  if y ≤ 1 and x ≤ 3: none is 5 or more
  if y ≤ 1 and x ≥ 4: no result, by guard 2
  if y ≥ 2: no result, by guard 3
checked by the kernel on the query itself
-/
#guard_msgs in
#m214_show pair.reply (Request.value (pair.input 1 3) (.ofNat 5)) runP

/-! `double` is at most 6. For 8 that is said, by guard 2. -/
/--
info: certified: this value is excluded, by the rule valueGuard (tree valueGuard; witnessed at the canonical valuation of the input)
reason: the one preimage 4 of the private unknown fails guard 2: x ≤ high (4 ≤ 3) is false
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded: no result is 8 or more
by guard 2 alone:
  guard 2: x ≤ 3
in 2 cases:
  if x ≤ 3: none is 8 or more
  if x ≥ 4: no result, by guard 2
checked by the kernel on the query itself
-/
#guard_msgs in
#m214_show double.reply (Request.value (double.input 1 3) (.ofNat 8)) runD

/-! **Less than is true.** The least result is 2, so 0 is none either, but the evidence is only that 1 is odd. -/
/--
info: certified: this value is excluded, by the rule outsideImage (tree outsideImage; witnessed at the canonical valuation of the input)
reason: no preimage: every result at this input is a multiple of 2
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded: 1 is no result. This evidence says nothing about any other number
in 2 cases:
  if x = 0: none is 1 or more
  if x ≥ 1: none is 1 or less
checked by the kernel on the query itself
-/
#guard_msgs in
#m214_show double.reply (Request.value (double.input 1 3) (.ofNat 1)) runD

/-! **An absence rule** has no guards to add up. That stays. -/
/--
info: certified: no result at this input, by the rule letFree (tree letFree(guardJoint); witnessed at the canonical valuation of the input); uses library rules not enabled at the root: guardJoint (a table selects roots; subproofs come from the library)
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded isn't said (absence): the evidence is an absence rule, which has no guards to add up
-/
#guard_msgs in
#m214_show double.reply (Request.value (double.input 4 3) (.ofNat 5)) runD

/-! **A cycle of guards as they are written** is one sum of them, as step M191 reads it for a choice. -/
/--
info: certified: no result at this input, by the rule guardsClash (tree guardsClash(cycle of 2 differences); every total output excluded)
reason: the guards contradict one another: b ≥ a (guard 2), a ≥ b + 1 (guard 3); together b ≥ b + 1
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded: there is no result at all
by guards 2 and 3 alone:
  guard 2: a ≤ b
  guard 3: b + 1 ≤ a
checked by the kernel on the query itself
-/
#guard_msgs in
#m214_show M7Client.climb.replyAny (Request.any (M7Client.climb.input 2)) ⟨0, defaultSchedule, 2⟩

/-! ## What keeps its reply

The reason of `#logic_neg_show (explaining)` stays where these readers have no explanation either. Here `k ≤ a + b` and `a + b ≤ 1` contradict one another as they are, but raising one least number at a time doesn't show it. -/
/--
info: certified: this value is excluded, by the rule fibreCover (tree fibreCover(guard 1); witnessed at the canonical valuation of the input)
reason: each of the 2 preimages fails a guard (v is the value):
  a from 0 to 1 and b from 1 to 0: guard 1, k ≤ a + b, fails (a from 0 to v)
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded isn't said (fibreCover): the evidence goes over the numbers that give this one value, so it is about no other
-/
#guard_msgs in
#m214_show M7Client.together.reply (Request.value (M7Client.together.input 2) (.ofNat 1)) ⟨0, defaultSchedule, 2⟩

/-! `2a = 2b + 1`: a cycle that isn't a sum of guards. -/
/--
info: certified: no result at this input, by the rule guardsClash (tree guardsClash(cycle of 2 differences); every total output excluded)
reason: the guards contradict one another: b ≥ a (guard 2 divided by 2), a ≥ b + 1 (guard 2 divided by 2); together b ≥ b + 1
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded isn't said (guardsCycle): the guards contradict one another in a cycle, and that may take exact integer bound tightening, which adding up guards can't show
-/
#guard_msgs in
#m214_show M7Client.parity.replyAny (Request.any (M7Client.parity.input 0)) ⟨0, defaultSchedule, 2⟩

/-! **No evidence**: about names, about a sum of three unknowns, and where there is a result. -/
/--
info: unanswered: no rule of the table applies (the checker is exact for the table at this input)
reason: undecided: the result is not read (a sum of numbers that reads one private unknown, or each of two once)
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded isn't said: the table has no evidence at this request
-/
#guard_msgs in
#m214_show renamed.reply (Request.value (renamed.input 1 3) (.ofNat 5)) runR
/--
info: unanswered: no rule of the table applies (the checker is exact for the table at this input)
reason: undecided: the result is not read (a sum of numbers that reads one private unknown, or each of two once)
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded isn't said: the table has no evidence at this request
-/
#guard_msgs in
#m214_show total.reply (Request.value (total.input 1 5) (.ofNat 1)) runB
/--
info: unanswered: no rule of the table applies (the checker is exact for the table at this input)
reason: undecided: the result is not read (a sum of numbers that reads one private unknown, or each of two once)
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded isn't said: the table has no evidence at this request
-/
#guard_msgs in
#m214_show triple.reply (Request.value (triple.input 1 3) (.ofNat 7)) runT
/--
info: unanswered: no rule of the table applies (the checker is exact for the table at this input)
reason: undecided: the result is not read (a sum of numbers that reads one private unknown, or each of two once)
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded isn't said: the table has no evidence at this request
-/
#guard_msgs in
#m214_show thrice.reply (Request.value (thrice.input 1 3) (.ofNat 5)) run3
/--
info: has a result: 4, with x = 2 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded isn't said: the table has no evidence at this request
-/
#guard_msgs in
#m214_show double.reply (Request.value (double.input 1 3) (.ofNat 4)) runD

/-! **An explanation that there is today** has the same words. -/
/--
info: certified: no result at this input, by the rule guardsClash (tree guardsClash(guard 2, private numbers at least 4, 0, 0); every total output excluded)
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded: there is no result at all
by guards 1 and 2 alone:
  guard 1: 4 ≤ x
  guard 2: x ≤ 3
in 2 cases:
  if x ≤ 3: no result, by guard 1
  if x ≥ 4: no result, by guard 2
checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_show (explaining) triple.replyAny (Request.any (triple.input 4 3)) runT
/--
info: certified: no result at this input, by the rule guardsClash (tree guardsClash(guard 2, private numbers at least 4, 0, 0); every total output excluded)
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded: there is no result at all
by guards 1 and 2 alone:
  guard 1: 4 ≤ x
  guard 2: x ≤ 3
in 2 cases:
  if x ≤ 3: no result, by guard 1
  if x ≥ 4: no result, by guard 2
checked by the kernel on the query itself
-/
#guard_msgs in
#m214_show triple.replyAny (Request.any (triple.input 4 3)) runT

/-! ## Wrong evidence

A missing or a second piece isn't evidence for one alternative, and evidence of another kind doesn't become an explanation. -/

open Lean Meta Elab in
/-- The explanation of 8 with other evidence. -/
def damaged (change : List ValRule.LineCert → List ValRule.LineCert) : TermElabM Unit := do
  let a ← NegShow.ask (← `(double.reply (Request.value (double.input 1 3) (.ofNat 8)) runD))
  logInfo ((← M214Explain.oneText a change).getD "nothing")

/--
info: nothing
-/
#guard_msgs in
run_elab damaged (·.dropLast)
/--
info: nothing
-/
#guard_msgs in
run_elab damaged fun cs => cs ++ cs
/--
info: nothing
-/
#guard_msgs in
run_elab damaged fun cs => cs.map fun _ => .guardsCycle 0 [0, 1]

/-! ## The readers could read names

**The table is what stops at a name**, not the explanation. The coefficients of `x + same` are those of `x + x`, and with evidence written by hand the check accepts the same explanation for both. -/

local notation "double!" => double.negQuery.body
local notation "renamed!" => renamed.negQuery.body
local notation "pair!" => pair.negQuery.body
abbrev atD := NegTable.Inp.env (double.input 1 3)
abbrev atR := NegTable.Inp.env (renamed.input 1 3)
abbrev atP := NegTable.Inp.env (pair.input 1 3)

theorem read_apart : (M170Value.planOf (M50Numbers.read atD) double!).map (·.result.cs) = some [2] ∧ (M170Value.planOf (M50Numbers.read atR) renamed!).map (·.result.cs) = some [2] ∧
    (M170Value.planOf (M50Numbers.read atP) pair!).map (·.result.cs) = some [1, 1] := by with_unfolding_all exact ⟨rfl, rfl, rfl⟩

/-- Twice `x ≤ 3` and "`2·x` is at least 8". The rows are the two guards, "at most" and "at least". -/
def above : Evidence := .sum (.leaf ⟨[0, 2, 0, 1], []⟩)
/-- What is said of 8, and by which guards. -/
noncomputable def told {Γ : Cleap.Source.Ctx} (ρ : Cleap.Source.Env Γ) (e : Cleap.Source.Tm Γ .nat) (t : Evidence) := (explainPieces ρ e (.ofNat 8) [t]).map fun xs => (joined xs, xs.map (·.shown))

theorem same : told atD double! above = .ok (.from, [[1]]) ∧ told atR renamed! above = .ok (.from, [[1]]) := by with_unfolding_all exact ⟨rfl, rfl⟩

/-- **So 8 isn't a result of the query with the name**, and neither is 9. -/
theorem renamed_excluded {n : Nat} (hn : 8 ≤ n) : ¬ Derives atR renamed! (.ofNat n) := fun hd => by
  cases h : explainPieces atR renamed! (.ofNat 8) [above] with
  | error m => exact absurd (congrArg Except.toOption same.2) (by unfold told; rw [h]; nofun)
  | ok xs =>
    have hj : joined xs = .from := by have := same.2; unfold told at this; rw [h] at this; injection this with this; exact (Prod.mk.inj this).1
    exact (pieces_ok h).query (Total.ofNat n) (PairSound.num?_ofNat 8) (PairSound.num?_ofNat n) (hj ▸ hn) hd

/--
info: 'Cleap.Tests.M214Tests.renamed_excluded' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms renamed_excluded

end Cleap.Tests.M214Tests
