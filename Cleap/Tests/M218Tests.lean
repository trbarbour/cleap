import Cleap.Bridge.M218Client
import Cleap.Bridge.M218Explain
import Cleap.Bridge.M6Client
import Cleap.Bridge.M7Client

/-!
# Cleap.Tests.M218Tests: a guard about a whole sum excludes a side (step M218)

doc/TASK-LEAN-AFTER-1635.md M218; doc/reports/REPORT-M218.md. `scripts/m218` counts more requests and judges them without Lean.
-/

open Cleap.Source (Total Derives)
open Cleap.Bridge Cleap.Bridge.NegTable
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M201Sum (Evidence explainPieces)
open Cleap.Bridge.M218Client Cleap.Bridge.M218Joint

namespace Cleap.Tests.M218Tests

/-! ## `a + b ≥ 3` -/

/-! Asked for 2. -/
/--
info: certified: this value is excluded, by the rule fibreCover (tree fibreCover(guard 1); witnessed at the canonical valuation of the input)
reason: each of the 3 preimages fails a guard (v is the value):
  a from 0 to 2 and b from 2 to 0: guard 1, k ≤ a + b, fails (a from 0 to v)
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded: no result is 2 or less
by guard 1 alone:
  guard 1: 3 ≤ a + b
checked by the kernel on the query itself
-/
#guard_msgs in
#m218_show M7Client.together.reply (Request.value (M7Client.together.input 3) (.ofNat 2)) M7Client.runG
/-! Today there is a reason only. -/
/--
info: certified: this value is excluded, by the rule fibreCover (tree fibreCover(guard 1); witnessed at the canonical valuation of the input)
reason: each of the 3 preimages fails a guard (v is the value):
  a from 0 to 2 and b from 2 to 0: guard 1, k ≤ a + b, fails (a from 0 to v)
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded isn't said (fibreCover): the evidence goes over the numbers that give this one value, so it is about no other
-/
#guard_msgs in
#logic_neg_show (explaining) M7Client.together.reply (Request.value (M7Client.together.input 3) (.ofNat 2)) M7Client.runG
/-! **3 is a result**, so nothing is excluded. -/
/--
info: has a result: 3, with a = 0 and b = 3 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded isn't said: the table has no evidence at this request
-/
#guard_msgs in
#m218_show M7Client.together.reply (Request.value (M7Client.together.input 3) (.ofNat 3)) M7Client.runG
/-! **Swapped**: the result is `b + a`. -/
/--
info: certified: this value is excluded, by the rule fibreCover (tree fibreCover(guard 1); witnessed at the canonical valuation of the input)
reason: each of the 3 preimages fails a guard (v is the value):
  a from 0 to 2 and b from 2 to 0: guard 1, k ≤ a + b, fails (a from 0 to v)
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded: no result is 2 or less
by guard 1 alone:
  guard 1: 3 ≤ a + b
checked by the kernel on the query itself
-/
#guard_msgs in
#m218_show swapped.reply (Request.value (swapped.input 3) (.ofNat 2)) runA
/-! **Strict**: with `3 < a + b` also 3 is excluded. -/
/--
info: certified: this value is excluded, by the rule fibreCover (tree fibreCover(guard 1); witnessed at the canonical valuation of the input)
reason: each of the 4 preimages fails a guard (v is the value):
  a from 0 to 3 and b from 3 to 0: guard 1, k + 1 ≤ a + b, fails (a from 0 to v)
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded: no result is 3 or less
by guard 1 alone:
  guard 1: 4 ≤ a + b
checked by the kernel on the query itself
-/
#guard_msgs in
#m218_show strict.reply (Request.value (strict.input 3) (.ofNat 3)) runS
/-! **Scaled**: the value is taken three times. -/
/--
info: certified: this value is excluded, by the rule fibreCover (tree fibreCover(guard 1); witnessed at the canonical valuation of the input)
reason: each of the 3 preimages fails a guard (v is the value):
  a from 0 to 2 and b from 2 to 0: guard 1, 3 * k ≤ 2 * a + 3 * b + a, fails (a from 0 to v)
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded: no result is 2 or less
by guard 1 alone:
  guard 1: 9 ≤ 3·a + 3·b
checked by the kernel on the query itself
-/
#guard_msgs in
#m218_show scaled.reply (Request.value (scaled.input 3) (.ofNat 2)) runC
/-! **An equation with other coefficients**: `2a + 3b = 6`, and the result is 2 or more. -/
/--
info: certified: this value is excluded, by the rule fibreCover (tree fibreCover(guard 1); witnessed at the canonical valuation of the input)
reason: each of the 2 preimages fails a guard (v is the value):
  a from 0 to 1 and b from 1 to 0: guard 1, 2 * a + 3 * b = k, fails (a from 0 to v)
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded: no result is 1 or less
by guard 1 alone:
  guard 1: 2·a + 3·b = 6
checked by the kernel on the query itself
-/
#guard_msgs in
#m218_show M6Client.coins.reply (Request.value (M6Client.coins.input 6) (.ofNat 1)) M6Client.runK
/-! **Other coefficients**: `7 ≤ a + 2b` excludes 3, and not 4. -/
/--
info: certified: this value is excluded, by the rule fibreCover (tree fibreCover(guard 1); witnessed at the canonical valuation of the input)
reason: each of the 4 preimages fails a guard (v is the value):
  a from 0 to 3 and b from 3 to 0: guard 1, k ≤ a + 2 * b, fails (a from 0 to v)
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded: no result is 3 or less
by guard 1 alone:
  guard 1: 7 ≤ a + 2·b
checked by the kernel on the query itself
-/
#guard_msgs in
#m218_show uneven.reply (Request.value (uneven.input 7) (.ofNat 3)) runU
/--
info: has a result: 4, with a = 0 and b = 4 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded isn't said: the table has no evidence at this request
-/
#guard_msgs in
#m218_show uneven.reply (Request.value (uneven.input 7) (.ofNat 4)) runU

/-! ## What stays open -/

/-! **Two guards are needed**, so no single one is enough. -/
/--
info: certified: this value is excluded, by the rule fibreCover (tree fibreCover(guard 2, guard 1); witnessed at the canonical valuation of the input)
reason: each of the 4 preimages fails a guard (v is the value):
  a from 0 to 1 and b from 3 to 2: guard 2, k ≤ 2 * a + b, fails (a from 0 to k - v - 1)
  a from 2 to 3 and b from 1 to 0: guard 1, k ≤ a + 2 * b, fails (a from 2 * v - k + 1 to v)
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded isn't said (fibreCover): the evidence goes over the numbers that give this one value, so it is about no other
-/
#guard_msgs in
#m218_show crossed.reply (Request.value (crossed.input 5) (.ofNat 3)) runX

/-! ## A guard in one alternative -/

/-! The guard `k ≤ a + b` excludes 2 and less, but only in its own alternative. The second excludes 4 and less, and the query what both do. -/
/--
info: certified: this value is excluded, by the rule alternatives (tree alternatives(fibreCover(guard 1), valueClash(guard 1, private numbers at least 2, 0)); witnessed at the canonical valuation of the input)
reason: each of the 2 alternatives excludes it:
  alternative 1 (left): each of the 3 preimages fails a guard (v is the value):
    a from 0 to 2 and b from 2 to 0: guard 1, k ≤ a + b, fails (a from 0 to v)
  alternative 2 (right): the value fixes one private unknown, and with it guard 1 fails at a = 2 and b = 0 and above, where the other guards allow nothing smaller
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded: no result is 2 or less
alternative 1 of 2: none is 2 or less, by guard 1:
  guard 1: 3 ≤ a + b
alternative 2 of 2: none is 2 or less, by guard 1 (guard 2 of the query):
  guard 1: 5 ≤ a
  in 2 cases:
    if a ≤ 4: no result, by guard 1
    if a ≥ 5: none is 2 or less
checked by the kernel on the query itself
-/
#guard_msgs in
#m218_show local_.reply (Request.value (local_.input 3 5) (.ofNat 2)) runL
/-! **The other alternative has 2**, so nothing is said of the query. -/
/--
info: has a result: 2, with a = 2 and b = 0 (checked: every guard holds there, and the result is the requested value)
the result is alternative 2 of 2 (right)
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded isn't said: the table has no evidence at this request
-/
#guard_msgs in
#m218_show local_.reply (Request.value (local_.input 3 1) (.ofNat 2)) runL

/-! ## Wrong evidence

The table's answer for `3 ≤ a + b` and 2, with its evidence changed. -/

open Lean Meta Elab in
def damaged (change : List ValRule.LineCert → List ValRule.LineCert) : TermElabM Unit := do
  let a ← NegShow.ask (← `(M7Client.together.reply (Request.value (M7Client.together.input 3) (.ofNat 2)) M7Client.runG))
  logInfo ((← M218Explain.oneText a change).getD "nothing")

/--
info: how much is excluded: no result is 2 or less
by guard 1 alone:
  guard 1: 3 ≤ a + b
checked by the kernel on the query itself
-/
#guard_msgs in
run_elab damaged id
/-! Nothing, twice, no guard named, another guard named. -/
/-- info: nothing -/
#guard_msgs in
run_elab damaged (·.dropLast)
/-- info: nothing -/
#guard_msgs in
run_elab damaged fun cs => cs ++ cs
/-- info: nothing -/
#guard_msgs in
run_elab damaged fun cs => cs.map fun _ => .fibreCover []
/-- info: nothing -/
#guard_msgs in
run_elab damaged fun cs => cs.map fun | .fibreCover ps => .fibreCover (ps.map fun p => { p with guard := 2 }) | c => c

open Lean Meta Elab in
/-- The same for a query with a choice: `local_` at 3 and 5, asked for 2. -/
def damagedChoice (change : List ValRule.LineCert → List ValRule.LineCert) : TermElabM Unit := do
  let a ← NegShow.ask (← `(local_.reply (Request.value (local_.input 3 5) (.ofNat 2)) runL))
  logInfo (match ← M218Explain.explained a M191Explain.certsOf change with | .ok _ => "explained" | .error _ => "nothing")

/-- info: explained -/
#guard_msgs in
run_elab damagedChoice id
/-! One alternative's evidence missing, all of it twice, the two exchanged, no guard named. -/
/-- info: nothing -/
#guard_msgs in
run_elab damagedChoice (·.dropLast)
/-- info: nothing -/
#guard_msgs in
run_elab damagedChoice fun cs => cs ++ cs
/-- info: nothing -/
#guard_msgs in
run_elab damagedChoice (·.reverse)
/-- info: nothing -/
#guard_msgs in
run_elab damagedChoice fun cs => cs.map fun _ => .fibreCover []

/-! ## An unknown twice, and a scale -/

local notation "repeated!" => repeated.negQuery.body
abbrev atR := NegTable.Inp.env (repeated.input 5)

/-- What the check says of 4 for `a + (a + b)` with `5 ≤ 2a + b`, for a leaf with these multipliers of the guard and of "the result is at most 4". -/
noncomputable def told (l m : Int) := (explainPieces atR repeated! (.ofNat 4) [.sum (.leaf (leafOf 1 0 false l m))]).map fun xs => (M201Sum.joined xs, xs.map (·.shown))

/-- **The same multipliers are right, and so are twice these.** With a wrong one the check refuses: more of the guard leaves `-a`, and less of it gives no contradiction. -/
theorem multipliers : told 1 1 = .ok (.upTo, [[0]]) ∧ told 2 2 = .ok (.upTo, [[0]]) ∧ told 2 1 = .error (.refused 0 .wrong) ∧ told 1 2 = .error (.refused 0 .wrong) ∧ told 0 1 = .error (.refused 0 .wrong) ∧ told (-1) (-1) = .error (.refused 0 .wrong) := by
  with_unfolding_all exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The reader finds that leaf**, if evidence names the guard. Here it is written by hand. -/
theorem found : (M201Sum.rowsOf atR repeated! (.ofNat 4)).map (fun x => x.map fun (n, gs, vs) => (jointTree n gs vs (.valueClash 1 [])).toOption) = [some (some (.leaf (leafOf 1 0 false 1 1)))] := by with_unfolding_all rfl

/-- **So no number up to 4 is a result**, by `whole_sum`, without any evidence. -/
theorem none_below {n : Nat} (hn : n ≤ 4) : ¬ Derives atR repeated! (.ofNat n) :=
  have hp : M170Value.planOf (M50Numbers.read atR) repeated! = some ⟨2, [⟨1, [-1, -2], 5⟩], ⟨[1, 2], 0⟩⟩ := by with_unfolding_all rfl
  whole_sum (t := 1) (m := 4) (M50Numbers.reads_read atR) hp (.head _)
    (fun y _ => by match y with | [] | [_] | _ :: _ :: _ => simp only [LeastPoint.dot, M163Plan.dotN]; omega) (by decide) (PairSound.num?_ofNat n) hn

/-! Two rows by themselves. `3 ≤ a + b` and the value: with "at most 2" they clash, with "at most 3" no multipliers do. -/
def guard : Con := ⟨1, [-1, -1], 3⟩
theorem at_two : Clash guard ⟨0, [1, 1], -2⟩ 1 1 := ⟨by decide, by decide, by decide, by decide⟩
theorem at_three {l m : Int} : ¬ Clash guard ⟨0, [1, 1], -3⟩ l m := fun h => by
  have h1 := h.left (l * -1 + m * 1) (.head _); have h2 : 0 < l * 3 + m * -3 := h.const; omega
/-- With another coefficient, `3 ≤ a + 2b`, 1 is excluded and 2 isn't. -/
theorem uneven_one : Clash ⟨1, [-1, -2], 3⟩ ⟨0, [1, 1], -1⟩ 1 2 := ⟨by decide, by decide, by decide, by decide⟩
theorem uneven_two {l m : Int} : ¬ Clash ⟨1, [-1, -2], 3⟩ ⟨0, [1, 1], -2⟩ l m := fun h => by
  have h1 := h.left (l * -2 + m * 1) (.tail _ (.head _)); have h2 : 0 < l * 3 + m * -2 := h.const; have := h.first; omega

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M218Joint.weights_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms weights_complete
/-- info: 'Cleap.Bridge.M218Joint.joint_found' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms joint_found
/-- info: 'Cleap.Bridge.M218Joint.whole_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms whole_sum
/-- info: 'Cleap.Tests.M218Tests.multipliers' depends on axioms: [propext] -/
#guard_msgs in
#print axioms multipliers
/-- info: 'Cleap.Tests.M218Tests.none_below' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms none_below

end Cleap.Tests.M218Tests
