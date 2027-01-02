import Cleap.Bridge.M227Client
import Cleap.Bridge.M227Explain

/-!
# Cleap.Tests.M227Tests: two guards exclude a sum together (step M227)

doc/TASK-LEAN-AFTER-1702.md M227; doc/reports/REPORT-M227.md. `scripts/m227` counts more requests and judges them without Lean.
-/

open Cleap.Bridge Cleap.Bridge.NegTable
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M201Sum (explainPieces)
open Cleap.Bridge.M227Client Cleap.Bridge.M227Three

namespace Cleap.Tests.M227Tests

/-! ## `k ≤ a + 2b` and `k ≤ 2a + b`, for `k = 2` -/

/-! **Asked for 1.** The evidence names both guards, each for one of the two ways. -/
/--
info: certified: this value is excluded, by the rule fibreCover (tree fibreCover(guard 2, guard 1); witnessed at the canonical valuation of the input)
reason: each of the 2 preimages fails a guard (v is the value):
  a = 0 and b = 1: guard 2, k ≤ 2 * a + b, fails (a from 0 to k - v - 1)
  a = 1 and b = 0: guard 1, k ≤ a + 2 * b, fails (a from 2 * v - k + 1 to v)
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded: no result is 1 or less
by guards 1 and 2 alone:
  guard 1: 2 ≤ a + 2·b
  guard 2: 2 ≤ 2·a + b
checked by the kernel on the query itself
-/
#guard_msgs in
#m227_show crossed.reply (Request.value (crossed.input 2) (.ofNat 1)) crossedRun
/-! Today there is a reason only. -/
/--
info: certified: this value is excluded, by the rule fibreCover (tree fibreCover(guard 2, guard 1); witnessed at the canonical valuation of the input)
reason: each of the 2 preimages fails a guard (v is the value):
  a = 0 and b = 1: guard 2, k ≤ 2 * a + b, fails (a from 0 to k - v - 1)
  a = 1 and b = 0: guard 1, k ≤ a + 2 * b, fails (a from 2 * v - k + 1 to v)
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded isn't said (fibreCover): the evidence goes over the numbers that give this one value, so it is about no other
-/
#guard_msgs in
#logic_neg_show (explaining) crossed.reply (Request.value (crossed.input 2) (.ofNat 1)) crossedRun
/-! **The neighbour 2 is a result**, so nothing is excluded. -/
/--
info: has a result: 2, with a = 0 and b = 2 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded isn't said: the table has no evidence at this request
-/
#guard_msgs in
#m227_show crossed.reply (Request.value (crossed.input 2) (.ofNat 2)) crossedRun
/-! **Each guard alone allows 1**: without the second, -/
/--
info: has a result: 1, with a = 0 and b = 1 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded isn't said: the table has no evidence at this request
-/
#guard_msgs in
#m227_show first.reply (Request.value (first.input 2) (.ofNat 1)) firstRun
/-! and without the first. -/
/--
info: has a result: 1, with a = 1 and b = 0 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded isn't said: the table has no evidence at this request
-/
#guard_msgs in
#m227_show second.reply (Request.value (second.input 2) (.ofNat 1)) secondRun
/-- **What the two guards say together is all there is to say**: twice `k` is at most three times the result. -/
theorem crossed_iff (k v : Nat) : Graph.selGraph crossed.sel crossed.body (Cleap.Source.Val.ofNat k, ()) (Cleap.Source.Val.ofNat v) ↔ 2 * k ≤ 3 * v := by
  rw [crossed.graph_iff]
  exact ⟨fun h => by obtain ⟨a, b, h1, h2, h3⟩ := h; omega, fun h => ⟨k - v, v - (k - v), by omega, by omega, by omega⟩⟩

/-! ## Other pairs -/

/-! **Different weights**: once the first guard and twice the second. -/
/--
info: certified: this value is excluded, by the rule fibreCover (tree fibreCover(guard 2, guard 1); witnessed at the canonical valuation of the input)
reason: each of the 5 preimages fails a guard (v is the value):
  a from 0 to 2 and b from 4 to 2: guard 2, k ≤ 2 * a + b, fails (a from 0 to k - v - 1)
  a from 3 to 4 and b from 1 to 0: guard 1, k ≤ a + 3 * b, fails (a from 3 to v)
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded: no result is 4 or less
by guards 1 and 2 alone:
  guard 1: 7 ≤ a + 3·b
  guard 2: 7 ≤ 2·a + b
checked by the kernel on the query itself
-/
#guard_msgs in
#m227_show uneven.reply (Request.value (uneven.input 7) (.ofNat 4)) unevenRun
/-! An equation is one of the two. -/
/--
info: certified: this value is excluded, by the rule fibreCover (tree fibreCover(guard 2, guard 1); witnessed at the canonical valuation of the input)
reason: each of the 4 preimages fails a guard (v is the value):
  a from 0 to 1 and b from 3 to 2: guard 2, k ≤ 2 * a + b, fails (a from 0 to k - v - 1)
  a from 2 to 3 and b from 1 to 0: guard 1, a + 2 * b = k, fails (a from 2 * v - k + 1 to v)
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded: no result is 3 or less
by guards 1 and 2 alone:
  guard 1: a + 2·b = 5
  guard 2: 5 ≤ 2·a + b
checked by the kernel on the query itself
-/
#guard_msgs in
#m227_show equation.reply (Request.value (equation.input 5) (.ofNat 3)) equationRun
/-! **Large results.** Here today's reader goes through the numbers of `b`, and its words stay. -/
/--
info: certified: this value is excluded, by the rule fibreCover (tree fibreCover(guard 1, guard 2); witnessed at the canonical valuation of the input)
reason: each of the 3 preimages fails a guard (v is the value):
  a from 0 to 1 and b from 2 to 1: guard 1, a + 2 * b ≤ k, fails (a from 0 to 2 * v - k - 1)
  a from 1 to 2 and b from 1 to 0: guard 2, 2 * a + b ≤ k, fails (a from k - v + 1 to v)
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded: no result is 2 or more
by guards 1 and 2 alone:
  guard 1: a + 2·b ≤ 2
  guard 2: 2·a + b ≤ 2
in 5 cases:
  if b = 0 and a ≤ 1: none is 2 or more
  if b = 0 and a ≥ 2: no result, by guard 2
  if b = 1 and a = 0: none is 2 or more
  if b = 1 and a ≥ 1: no result, by guard 1
  if b ≥ 2: no result, by guard 1
checked by the kernel on the query itself
-/
#guard_msgs in
#m227_show above.reply (Request.value (above.input 2) (.ofNat 2)) aboveRun
/-! ## Alternatives -/

/-! **The guards are in different alternatives**: 1 is a result of each. -/
/--
info: has a result: 1, with a = 0 and b = 1 (checked: every guard holds there, and the result is the requested value)
the result is alternative 1 of 2 (left)
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded isn't said: the table has no evidence at this request
-/
#guard_msgs in
#m227_show apart.reply (Request.value (apart.input 2) (.ofNat 1)) apartRun
/-! Asked for 0, each alternative is excluded by its own guard, and the two are never added. -/
/--
info: certified: this value is excluded, by the rule alternatives (tree alternatives(fibreCover(guard 1), fibreCover(guard 1)); witnessed at the canonical valuation of the input)
reason: each of the 2 alternatives excludes it:
  alternative 1 (left): the one preimage fails a guard (v is the value):
    a = 0 and b = 0: guard 1, k ≤ a + 2 * b, fails (a from 0 to v)
  alternative 2 (right): the one preimage fails a guard (v is the value):
    a = 0 and b = 0: guard 1, k ≤ 2 * a + b, fails (a from 0 to v)
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded: no result is 0 or less
alternative 1 of 2: none is 0 or less, by guard 1:
  guard 1: 2 ≤ a + 2·b
alternative 2 of 2: none is 0 or less, by guard 1 (guard 2 of the query):
  guard 1: 2 ≤ 2·a + b
checked by the kernel on the query itself
-/
#guard_msgs in
#m227_show apart.reply (Request.value (apart.input 2) (.ofNat 0)) apartRun
/-! **Both in the first alternative**, and the second has a guard that is enough. -/
/--
info: certified: this value is excluded, by the rule alternatives (tree alternatives(fibreCover(guard 2, guard 1), valueClash(guard 1, private numbers at least 1, 0)); witnessed at the canonical valuation of the input)
reason: each of the 2 alternatives excludes it:
  alternative 1 (left): each of the 2 preimages fails a guard (v is the value):
    a = 0 and b = 1: guard 2, k ≤ 2 * a + b, fails (a from 0 to k - v - 1)
    a = 1 and b = 0: guard 1, k ≤ a + 2 * b, fails (a from 2 * v - k + 1 to v)
  alternative 2 (right): the value fixes one private unknown, and with it guard 1 fails at a = 1 and b = 0 and above, where the other guards allow nothing smaller
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded: no result is 1 or less
alternative 1 of 2: none is 1 or less, by guards 1 and 2:
  guard 1: 2 ≤ a + 2·b
  guard 2: 2 ≤ 2·a + b
alternative 2 of 2: none is 1 or less, by guard 1 (guard 3 of the query):
  guard 1: 2 ≤ a
  in 2 cases:
    if a ≤ 1: no result, by guard 1
    if a ≥ 2: none is 1 or less
checked by the kernel on the query itself
-/
#guard_msgs in
#m227_show beside.reply (Request.value (beside.input 2) (.ofNat 1)) besideRun
/-! ## What stays open

**Whole numbers only**: with a half for each unknown, both guards of `halves` hold for 2 and the sum is 1. So no multipliers exist (`halves_open`), although 1 isn't a result (`halves_none`). -/

/--
info: certified: this value is excluded, by the rule fibreCover (tree fibreCover(guard 2, guard 1); witnessed at the canonical valuation of the input)
reason: each of the 2 preimages fails a guard (v is the value):
  a = 0 and b = 1: guard 2, k ≤ 3 * a + b, fails (a from 0 to 0)
  a = 1 and b = 0: guard 1, k ≤ a + 3 * b, fails (a from 1 to v)
cuts of the round, beside the outcome: budget cut at stage 2
how much is excluded isn't said (fibreCover): the evidence goes over the numbers that give this one value, so it is about no other
-/
#guard_msgs in
#m227_show halves.reply (Request.value (halves.input 2) (.ofNat 1)) halvesRun
/-- The rows of two guards `k ≤ p·a + q·b`, and of "the result is at most `v`". -/
def atLeast (g : Nat) (p q k : Int) : Con := ⟨g, [-p, -q], k⟩
def atMost (v : Int) : Con := ⟨0, [1, 1], -v⟩
/-- The signs of the three multipliers, and what they leave. -/
theorem facts {p q p' q' k v : Int} {l : Three} (h : Clash (atLeast 1 p q k) (atLeast 2 p' q' k) (atMost v) l) :
    0 ≤ l.x ∧ 0 ≤ l.y ∧ 0 ≤ l.z ∧ 0 ≤ (Three.mk (-p) (-p') 1).dot l ∧ 0 ≤ (Three.mk (-q) (-q') 1).dot l ∧ 0 < (Three.mk k k (-v)).dot l := by
  have h1 := h.sign _ (.head _); have h2 := h.sign _ (.tail _ (.head _)); have h3 := h.sign _ (.tail _ (.tail _ (.head _)))
  have h4 := h.left _ (.head _); have h5 := h.left _ (.tail _ (.head _)); have h6 := h.const
  simp only [Three.dot] at h1 h2 h3
  exact ⟨by omega, by omega, by omega, h4, h5, h6⟩
theorem halves_open {l : Three} : ¬ Clash (atLeast 1 1 3 2) (atLeast 2 3 1 2) (atMost 1) l := fun h => by
  obtain ⟨_, _, _, h4, h5, h6⟩ := facts h
  simp only [Three.dot] at h4 h5 h6; omega
theorem halves_none : ¬ Graph.selGraph halves.sel halves.body (Cleap.Source.Val.ofNat 2, ()) (Cleap.Source.Val.ofNat 1) := by
  rw [halves.graph_iff]; exact fun h => by obtain ⟨a, b, h1, h2, h3⟩ := h; omega

/-! ## The multipliers

`crossed` for 2: with "at most 1" one of each row is a contradiction, with "at most 2" nothing is, and neither is one guard without the other. -/
theorem both_at_one : Clash (atLeast 1 1 2 2) (atLeast 2 2 1 2) (atMost 1) ⟨1, 1, 3⟩ := ⟨by decide, by decide, by decide⟩
theorem at_two {l : Three} : ¬ Clash (atLeast 1 1 2 2) (atLeast 2 2 1 2) (atMost 2) l := fun h => by
  obtain ⟨_, _, _, h4, h5, h6⟩ := facts h
  simp only [Three.dot] at h4 h5 h6; omega
theorem one_guard {l : Three} (h0 : l.x = 0 ∨ l.y = 0) : ¬ Clash (atLeast 1 1 2 2) (atLeast 2 2 1 2) (atMost 1) l := fun h => by
  obtain ⟨_, _, _, h4, h5, h6⟩ := facts h
  simp only [Three.dot] at h4 h5 h6
  rcases h0 with h0 | h0 <;> omega

local notation "crossed!" => crossed.negQuery.body
abbrev at2 := NegTable.Inp.env (crossed.input 2)
/-- What the check says of 1 for a leaf with these multipliers: the first guard, the second, and "the result is at most 1". -/
noncomputable def told (l : Three) := (explainPieces at2 crossed! (.ofNat 1) [.sum (.leaf (leafOf 2 0 1 false l))]).map fun xs => (M201Sum.joined xs, xs.map (·.shown))
/-- **With a wrong one the check refuses**: one guard more, one less, none, too little of the value, and negative ones. -/
theorem multipliers : told ⟨1, 1, 3⟩ = .ok (.upTo, [[0, 1]]) ∧ told ⟨2, 2, 6⟩ = .ok (.upTo, [[0, 1]]) ∧ told ⟨2, 1, 3⟩ = .error (.refused 0 .wrong) ∧ told ⟨1, 0, 3⟩ = .error (.refused 0 .wrong)
    ∧ told ⟨0, 1, 3⟩ = .error (.refused 0 .wrong) ∧ told ⟨1, 1, 2⟩ = .error (.refused 0 .wrong) ∧ told ⟨-1, -1, -3⟩ = .error (.refused 0 .wrong) := by
  with_unfolding_all exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Wrong evidence

The table's answer for `crossed` at 2 and 1, with its evidence changed. -/

open Lean Meta Elab in
def damaged (change : List ValRule.LineCert → List ValRule.LineCert) : TermElabM Unit := do
  let a ← NegShow.ask (← `(crossed.reply (Request.value (crossed.input 2) (.ofNat 1)) crossedRun))
  logInfo ((← M227Explain.oneText a change).getD "nothing")

/--
info: how much is excluded: no result is 1 or less
by guards 1 and 2 alone:
  guard 1: 2 ≤ a + 2·b
  guard 2: 2 ≤ 2·a + b
checked by the kernel on the query itself
-/
#guard_msgs in
run_elab damaged id
/-! Nothing, twice, and only one of the two guards named. -/
/-- info: nothing -/
#guard_msgs in
run_elab damaged (·.dropLast)
/-- info: nothing -/
#guard_msgs in
run_elab damaged fun cs => cs ++ cs
/-- info: nothing -/
#guard_msgs in
run_elab damaged fun cs => cs.map fun | .fibreCover ps => .fibreCover (ps.filter (·.guard == 1)) | c => c
/-- info: nothing -/
#guard_msgs in
run_elab damaged fun cs => cs.map fun | .fibreCover ps => .fibreCover (ps.filter (·.guard == 2)) | c => c
open Lean Meta Elab in
/-- The same for a query with a choice: `beside` at 2, asked for 1. -/
def damagedChoice (change : List ValRule.LineCert → List ValRule.LineCert) : TermElabM Unit := do
  let a ← NegShow.ask (← `(beside.reply (Request.value (beside.input 2) (.ofNat 1)) besideRun))
  logInfo (match ← M227Explain.explained a M191Explain.certsOf change with | .ok _ => "explained" | .error _ => "nothing")

/-- info: explained -/
#guard_msgs in
run_elab damagedChoice id
/-! One alternative's evidence missing, all of it twice, and the two exchanged. -/
/-- info: nothing -/
#guard_msgs in
run_elab damagedChoice (·.dropLast)
/-- info: nothing -/
#guard_msgs in
run_elab damagedChoice fun cs => cs ++ cs
/-- info: nothing -/
#guard_msgs in
run_elab damagedChoice (·.reverse)
/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M227Three.corner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms corner
/-- info: 'Cleap.Bridge.M227Three.triples_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms triples_complete
/-- info: 'Cleap.Bridge.M227Three.pair_found' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pair_found
/-- info: 'Cleap.Tests.M227Tests.crossed_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms crossed_iff
/-- info: 'Cleap.Tests.M227Tests.halves_open' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms halves_open
/-- info: 'Cleap.Tests.M227Tests.halves_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms halves_none
/-- info: 'Cleap.Tests.M227Tests.at_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms at_two
/-- info: 'Cleap.Tests.M227Tests.one_guard' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms one_guard
/-- info: 'Cleap.Tests.M227Tests.multipliers' depends on axioms: [propext] -/
#guard_msgs in
#print axioms multipliers

end Cleap.Tests.M227Tests
