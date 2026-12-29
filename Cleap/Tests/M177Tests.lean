import Cleap.Bridge.M168Tests
import Cleap.Bridge.M177Client
import Cleap.Bridge.M177Never
import Cleap.Bridge.M6Client
import Cleap.Bridge.M7Client
import Cleap.Bridge.M9Client

/-!
# Cleap.Tests.M177Tests: the tables' evidence by cases as trees of splits (step M177)

doc/TASK-LEAN-AFTER-1314.md M177; doc/reports/REPORT-M177.md. The first part starts from answers of the tables. **The trees in the parts after it are written or damaged by hand and say nothing about what the tables find.** Unknowns count from the innermost one, 0.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge Cleap.Bridge.NegTable
open Cleap.Bridge.AbsRules (Excl)
open Cleap.Bridge.LeastPoint (system valueCons Step)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M177Tree Cleap.Bridge.M177Client

namespace Cleap.Tests.M177Tests

/-! ## What the tables answer -/

/-! **A gap.** The results are 0, 1, 5, 6, … Two branches exclude opposite sides of 3, so the tree says no more than "not 3". -/
/--
info: valueClash, 1 nodes: 4 leaves, at most 3 assumptions
excluded: only 3, by guards 1, 2, whatever the others are
- if unknown 1 ≤ 2: guards none, excludes every result from 3 on
- if unknown 1 ≥ 3, unknown 0 ≤ 0: guards 2, excludes every result
- if unknown 1 ≥ 3, unknown 0 ≥ 1, unknown 1 ≤ 4: guards 1, excludes every result
- if unknown 1 ≥ 3, unknown 0 ≥ 1, unknown 1 ≥ 5: guards none, excludes every result up to 3
-/
#guard_msgs in
#logic_m177 gap.reply (.value gap.input (.ofNat 3)) runG

/-! **One side that all leaves exclude.** Each leaf excludes 0 too. -/
/--
info: valueTree, 5 nodes: 5 leaves, at most 3 assumptions
excluded: every result up to 1, by guards 1, 2, 3, whatever the others are
- if unknown 0 ≤ 1, unknown 1 ≤ 1: guards 1, excludes every result
- if unknown 0 ≤ 1, unknown 1 ≥ 2, unknown 2 ≤ 1: guards 2, excludes every result
- if unknown 0 ≤ 1, unknown 1 ≥ 2, unknown 2 ≥ 2: guards none, excludes every result up to 1
- if unknown 0 ≥ 2, unknown 2 ≤ 1: guards 3, excludes every result
- if unknown 0 ≥ 2, unknown 2 ≥ 2: guards none, excludes every result up to 1
-/
#guard_msgs in
#logic_m177 least.reply (.value least.input (.ofNat 1)) runL

/-! **Places.** Guards 1, 4 and 5 are skipped, and 4 and 5 are the same as 3 and 2. -/
/--
info: valueTree, 5 nodes: 5 leaves, at most 3 assumptions
excluded: every result up to 1, by guards 2, 3, 6, whatever the others are
- if unknown 0 ≤ 1, unknown 1 ≤ 1: guards 2, excludes every result
- if unknown 0 ≤ 1, unknown 1 ≥ 2, unknown 2 ≤ 1: guards 3, excludes every result
- if unknown 0 ≤ 1, unknown 1 ≥ 2, unknown 2 ≥ 2: guards none, excludes every result up to 1
- if unknown 0 ≥ 2, unknown 2 ≤ 1: guards 6, excludes every result
- if unknown 0 ≥ 2, unknown 2 ≥ 2: guards none, excludes every result up to 1
-/
#guard_msgs in
#logic_m177 repeated.reply (.value repeated.input (.ofNat 1)) runR

/-! **Two guards that aren't above each other**, and opposite sides again. -/
/--
info: valueTree, 3 nodes: 5 leaves, at most 3 assumptions
excluded: only 4, by guards 1, 2, 3, whatever the others are
- if unknown 2 ≤ 3: guards none, excludes every result from 4 on
- if unknown 2 ≥ 4, unknown 0 ≤ 0, unknown 1 ≤ 0: guards 1, excludes every result
- if unknown 2 ≥ 4, unknown 0 ≤ 0, unknown 1 ≥ 1: guards 2, excludes every result
- if unknown 2 ≥ 4, unknown 0 ≥ 1, unknown 2 ≤ 6: guards 3, excludes every result
- if unknown 2 ≥ 4, unknown 0 ≥ 1, unknown 2 ≥ 7: guards none, excludes every result up to 4
-/
#guard_msgs in
#logic_m177 twoWays.reply (.value (twoWays.input 1) (.ofNat 4)) runT

/-! **One guard on the result**, `a ≤ 1`. -/
/--
info: valueGuard, 1 nodes: 2 leaves, at most 1 assumptions
excluded: every result from 2 on, by guards 1, whatever the others are
- if unknown 0 ≤ 1: guards none, excludes every result from 2 on
- if unknown 0 ≥ 2: guards 1, excludes every result
-/
#guard_msgs in
#logic_m177 M9Client.upTo.reply (.value M9Client.upTo.input (.ofNat 2)) M9Client.runO

/-! **No result at all**, asked with and without a value. -/
/--
info: guardsTree, 7 nodes: 3 leaves, at most 2 assumptions
excluded: every result, by guards 1, 2, 3, whatever the others are
- if unknown 0 ≤ 3, unknown 1 ≤ 1: guards 1
- if unknown 0 ≤ 3, unknown 1 ≥ 2: guards 2
- if unknown 0 ≥ 4: guards 3
-/
#guard_msgs in
#logic_m177 M9Client.part.replyAny (Request.any (M9Client.part.input 5 1 1)) M9Client.runP
/--
info: guardsTree, 7 nodes: 3 leaves, at most 2 assumptions
excluded: every result, by guards 1, 2, 3, whatever the others are
- if unknown 0 ≤ 3, unknown 1 ≤ 1: guards 1
- if unknown 0 ≤ 3, unknown 1 ≥ 2: guards 2
- if unknown 0 ≥ 4: guards 3
-/
#guard_msgs in
#logic_m177 M9Client.part.reply (.value (M9Client.part.input 5 1 1) (.ofNat 2)) M9Client.runP

/-! **What isn't converted**: a cycle, below cases and alone, a choice, a value that is gone over in pieces, one without rows, and one that is a result. -/
/-- info: guardsTree with a cycle: not converted: a cycle among the guards may use rounded bounds, and no sum of rows does -/
#guard_msgs in
#logic_m177 M9Client.chase.reply (.value M9Client.chase.input (.ofNat 2)) M9Client.runC
/-- info: guardsCycle: not converted: a cycle among the guards may use rounded bounds, and no sum of rows does -/
#guard_msgs in
#logic_m177 M7Client.parity.replyAny (Request.any (M7Client.parity.input 1)) M7Client.runP
/-- info: alternatives: not converted: the evidence is for the alternatives of a choice, and each has its own guards -/
#guard_msgs in
#logic_m177 M9Client.underOr.reply (.value (M9Client.underOr.input 5 1) (.ofNat 2)) M9Client.runA
/-- info: fibreCover: not converted: this rule goes over the numbers that give the value, so there is no climb to follow -/
#guard_msgs in
#logic_m177 M6Client.coins.reply (.value (M6Client.coins.input 7) (.ofNat 5)) M6Client.runK
/-- info: valueClash: not converted: the result isn't an unknown, or one more or less, so the value has no rows -/
#guard_msgs in
#logic_m177 M7Client.twiceBeside.reply (.value (M7Client.twiceBeside.input 1) (.ofNat 2)) M7Client.runB
/-- info: no evidence: not converted: the table has no evidence against this value -/
#guard_msgs in
#logic_m177 gap.reply (.value gap.input (.ofNat 5)) runG

/-! ## The gap, step by step -/

noncomputable abbrev gapTerm := gap.negQuery.body
noncomputable abbrev gapEnv := Inp.env gap.input

/-- The tree of the table's evidence for 3. The rows are the two guards, `a ≤ 3` and `3 ≤ a`. -/
def gapTree : Tree := .split 1 2 (.leaf ⟨[0, 0, 0, 1], [1]⟩) (.split 0 0 (.leaf ⟨[0, 1, 0, 0], [1, 5]⟩) (.split 1 4 (.leaf ⟨[1, 0, 0, 0], [0, 5, 1]⟩) (.leaf ⟨[0, 0, 1, 0], [0, 0, 1]⟩)))

/-- **The evidence is the table's.** -/
theorem gap_evidence : (gap.reply (.value gap.input (.ofNat 3)) runG).outcome.status = .certified (.inr (.valueClash 1 [3, 1])) .notAsked := by decide +kernel

theorem gap_converted : (adapt 2 (system (numIx gapEnv) 0 gapTerm).2 (valueCons gapEnv gapTerm (.ofNat 3)) (.inr (.valueClash 1 [3, 1])) |>.toOption) = some (true, gapTree) := by decide +kernel

theorem gap_said : explain gapEnv gapTerm (.ofNat 3) gapTree = .ok ⟨⟨[0, 1], true⟩, .only, [⟨[⟨1, false, 2⟩], [], .from⟩, ⟨[⟨1, true, 2⟩, ⟨0, false, 0⟩], [1], .every⟩, ⟨[⟨1, true, 2⟩, ⟨0, true, 0⟩, ⟨1, false, 4⟩], [0], .every⟩,
    ⟨[⟨1, true, 2⟩, ⟨0, true, 0⟩, ⟨1, true, 4⟩], [], .upTo⟩], gapTree⟩ := rfl

theorem gap_out : ¬ Derives gapEnv gapTerm (.ofNat 3) := (explain_ok gap_said).excluded rfl (.ofNat 3)

/-- 1 and 5 are results. **So every tree for 3, however deep, says "only 3"**, and has leaves for both sides. -/
theorem gap_neighbours : Derives gapEnv gapTerm (.ofNat 1) ∧ Derives gapEnv gapTerm (.ofNat 5) :=
  ⟨M50Numbers.valueResult (us := [1, 0]) (M50Numbers.reads_read .nil) rfl, M50Numbers.valueResult (us := [5, 1]) (M50Numbers.reads_read .nil) rfl⟩

theorem gap_always {t : Tree} (h : valueOk gapEnv gapTerm (.ofNat 3) t = true) (hn : t.Apart gapEnv gapTerm) :
    t.joint gapEnv gapTerm = .only ∧ (∃ ls ∈ t.rows, M158Value.scope gapEnv gapTerm ls = .upTo) ∧ ∃ ls ∈ t.rows, M158Value.scope gapEnv gapTerm ls = .from :=
  have h := between_only h hn rfl rfl rfl (by decide) (by decide) (.ofNat 1) (.ofNat 5) gap_neighbours.1 gap_neighbours.2
  ⟨h, only_sides h⟩

/-! ## Damaged trees -/

noncomputable abbrev check (t : Tree) : Except Refused M177Tree.Finding := explain gapEnv gapTerm (.ofNat 3) t

/-- The same tree with another last branch, the third below the first split. -/
def withLast (x : Tree) : Tree := .split 1 2 (.leaf ⟨[0, 0, 0, 1], [1]⟩) (.split 0 0 (.leaf ⟨[0, 1, 0, 0], [1, 5]⟩) (.split 1 4 (.leaf ⟨[1, 0, 0, 0], [0, 5, 1]⟩) x))

/-- **One wrong branch, deep in the tree, refuses all**: no multipliers, only zeros, those of the branch beside it, one multiplier too few or too many, a multiplier moved from a row to an assumption, and a negative one. -/
theorem malformed : check (withLast (.leaf ⟨[], []⟩)) = .error .wrong ∧ check (withLast (.leaf ⟨[0, 0, 0, 0], [0, 0, 0]⟩)) = .error .wrong ∧ check (withLast (.leaf ⟨[1, 0, 0, 0], [0, 5, 1]⟩)) = .error .wrong ∧
    check (withLast (.leaf ⟨[0, 0, 1, 0], [0, 0]⟩)) = .error .wrong ∧ check (withLast (.leaf ⟨[0, 0, 1, 0], [0, 0, 1, 0]⟩)) = .error .wrong ∧ check (withLast (.leaf ⟨[0, 0, 1], [0, 0, 0, 1]⟩)) = .error .wrong ∧
    check (withLast (.leaf ⟨[0, 0, 1, -1], [0, 0, 1]⟩)) = .error .wrong ∧ check (withLast (.leaf ⟨[0, 0, 1, 0], [0, 0, 1]⟩)) = check gapTree := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A split at another number, at an unknown that isn't there, and one with its branches exchanged. -/
theorem wrong_split : check (withLast (.split 0 9 (.leaf ⟨[0, 0, 1, 0], [0, 0, 1, 0]⟩) (.leaf ⟨[0, 0, 1, 0], [0, 0, 1, 0]⟩))) ≠ .error .wrong ∧ check (withLast (.split 2 9 (.leaf ⟨[0, 0, 1, 0], [0, 0, 1, 0]⟩) (.leaf ⟨[0, 0, 1, 0], [0, 0, 1, 0]⟩))) = .error .wrong ∧
    check (.split 1 3 (.leaf ⟨[0, 0, 0, 1], [1]⟩) (.leaf ⟨[0, 0, 1, 0], [1]⟩)) = .error .wrong ∧ check (.split 1 2 (.leaf ⟨[0, 0, 1, 0], [1]⟩) (.leaf ⟨[0, 0, 0, 1], [1]⟩)) = .error .wrong := ⟨nofun, rfl, rfl, rfl⟩

/-- **A leaf that takes both rows of the value** says nothing about a side, and is told apart. -/
theorem both_rows : check (.split 1 2 (.leaf ⟨[0, 0, 1, 2], [1]⟩) (.split 0 0 (.leaf ⟨[0, 1, 0, 0], [1, 5]⟩) (.split 1 4 (.leaf ⟨[1, 0, 0, 0], [0, 5, 1]⟩) (.leaf ⟨[0, 0, 1, 0], [0, 0, 1]⟩)))) = .error .bothRows := rfl

/-- **Evidence with a node too many, too few, or for another guard** isn't converted. -/
theorem nodes_wrong : let convert ss := (adapt 3 (system (numIx (Inp.env least.input)) 0 least.negQuery.body).2 (valueCons (Inp.env least.input) least.negQuery.body (.ofNat 1)) (.inr (.valueTree ss))).toOption
    (convert (.split 0 false :: List.replicate 4 .climb)).isSome = true ∧ convert (.split 0 false :: List.replicate 5 .climb) = none ∧ convert (.split 0 false :: List.replicate 3 .climb) = none ∧
    convert (.split 1 false :: List.replicate 4 .climb) = none ∧ convert [.climb] = none := by decide +kernel

/-! ## What no tree can say -/

/-- `2a = 2b + 1` with `a` at least `lo`, step M7's query. The fractions `a = b + 1/2` satisfy its guards, as large as one likes. -/
theorem parity_far (lo : Nat) : FarFractions 2 [⟨1, [0, -1], lo⟩, ⟨2, [-2, 2], -1⟩, ⟨2, [2, -2], 1⟩] 2 := fun b => by
  refine ⟨[2 * (b + lo), 2 * (b + lo) + 1], rfl, fun j hj => ?_, fun g hg => ?_⟩
  · match j, hj with
    | 0, _ => show 2 * b ≤ 2 * (b + lo); omega
    | 1, _ => show 2 * b ≤ 2 * (b + lo) + 1; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> simp only [LeastPoint.dot] <;> omega

/-- **The table knows that there is no result, and no tree of splits does**, of any depth. -/
theorem parity_never (t : Tree) : guardsOk (Inp.env (M7Client.parity.input 1)) M7Client.parity.negQuery.body t = false := no_tree (by decide) (parity_far 1) t

theorem parity_excluded : Excl (Inp.env (M7Client.parity.input 1)) M7Client.parity.negQuery.body :=
  ValRule.ValCert.noResult (v := .bot) (c := .guardsCycle 1 [3, 4]) rfl (by decide +kernel)

/-- **For another cycle there is a tree**, but not from the table's nodes: the guards of `chase` add up to a contradiction at once. So `cycle` says that nothing is converted, not that nothing could be. -/
theorem chase_sum : (explainAll (Inp.env M9Client.chase.input) M9Client.chase.negQuery.body (.leaf ⟨[1, 1, 1], []⟩)).map (·.shown) = some [0, 1, 2] := rfl

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M177Tree.explain_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms explain_ok
/-- info: 'Cleap.Bridge.M177Tree.explainAll_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms explainAll_ok
/-- info: 'Cleap.Bridge.M177Tree.joint_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms joint_iff
/-- info: 'Cleap.Bridge.M177Tree.no_tree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms no_tree
/-- info: 'Cleap.Tests.M177Tests.gap_always' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms gap_always
/-- info: 'Cleap.Tests.M177Tests.parity_never' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms parity_never

end Cleap.Tests.M177Tests
