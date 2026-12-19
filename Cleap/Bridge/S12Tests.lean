import KicsLean.S9Matrix
import KicsLean.IntervalCloser
import KicsLean.Counters
import KicsLean.BranchDelivery

/-!
# Cleap.Bridge.S12Tests: one decision in the pruned visit (step S12)

doc/TASK-S12.md. `KicsLean.bdecide` (`KicsLean/BranchSearch.lean`) decides a node once: the
children of its probe and the refusal it records, with one evaluation of `preparePost` at a post.
The reference visit `bvisit` and the pruned visit `pvisit` (`KicsLean/BranchPrune.lean`) both call
it; so do the ghost counters `pvisitI` (`KicsLean/Counters.lean`) and `pvisitC`
(`KicsLean/BranchDelivery.lean`). H1 (`pvisit_eq`) states that the pruned visit, as a whole pair,
is the visit before step S12. Here:

* **T1** `t1_pruned`: a post that opens the pair `p` and whose child is then refuted and pruned
  (`p.0 + 1 ≤ 0`, with `p.0` a number); `t1_kept`: a post that opens `p` and whose child is kept.
* **T2** `t2_refused`: a refusal (a wrong type) arriving at a result that already holds one.
* **T3** `t3_zero`, `t3_zero_refutable`: zero credit at the node; the child pays no fee, is not
  checked, and is kept with nothing.
* **H3** `h3_counters`: the two ghost counters at T1's node equal their definitions before.

Each visit is pinned by computation (`rfl`, both sides evaluated) twice: equal to the reference
visit `refPVisit` (the body of `pvisit` before step S12, spelled out), and equal to its expected
value, with the residual credit of each child, the spent fuel and the calls. The result passed in
already holds a refusal, five nodes, three units of spent fuel and two calls, so order and
accounting are checked, not only presence. **T4** is the unchanged tables of rounds (K7's
`Cleap/Tests/K7Rounds.lean`, P11's, S9's and S10's) and every counter pin, which build with no edit
to a statement. Nothing here is a claim about cost or evaluation counts (F5).
-/

namespace Cleap.Bridge.S12Tests

open KicsLean KicsLean.DecisionMap KicsLean.Linear KicsLean.S6 KicsLean.S7 KicsLean.S8 KicsLean.S9

/-- A result with history: one refusal (a clash at `gb`), five nodes, a narrowing cut, three units
of spent fuel, two calls. -/
def r0 : PResult N.L := ⟨[], Flags.cut, [⟨gb, .clash⟩], 5, 3, 2⟩

/-- The map with the pair `p` opened. -/
def Dp : DecisionMap := [(p, .ctor 0 2)]

/-- `p.0 + 1 ≤ 0`: false for the number `p.0`. -/
def neg : LinAtom := ⟨[(p0, 1)], 1, .le⟩

/-- Post `p.0 + 1 ≤ 0`, then zero. -/
def tO : N.L := .guard g (.atom neg) .zero

/-- A solver that refutes `p.0 + 1 ≤ 0` (the interval closer). -/
def sv : List Atom → Verdict := refSolverC intervalCloser 1

/-- The pruned visit before step S12: the children of the probe, pruned, and the record of the
probe, with the fuel spent and the calls made by pruning. -/
def refPVisit (solver : List Atom → Verdict) (slice : FeePolicy) (u : N.L) (n : Branch × Nat)
    (r : PResult N.L) : List (Branch × Nat) × PResult N.L :=
  let pr := BranchProbe.bprobe n.1 u
  let kids := bchildren ctx n.1 pr
  let q := prune ctx solver slice kids (split n.2 kids.length)
  let r' := precord ctx n r pr
  (q.1, ⟨r'.answers, r'.flags, r'.refused, r'.nodes, r'.spent + q.2.1, r'.calls + q.2.2⟩)

/-- **T1, opened then pruned**: the post opens `p`; its one child takes the whole credit 4, pays
the fee 2, is refuted and dropped. No child; no refusal; one node, two units of fuel and one call
more. -/
theorem t1_pruned :
    pvisit ctx sv 2 tO (Branch.root, 4) r0 = refPVisit sv 2 tO (Branch.root, 4) r0 ∧
    pvisit ctx sv 2 tO (Branch.root, 4) r0 = ([], ⟨[], Flags.cut, [⟨gb, .clash⟩], 6, 5, 3⟩) :=
  ⟨rfl, rfl⟩

/-- **T1, opened and kept**: `p.0 ≥ 1` opens `p`; the child pays 2 of its 4, is not refuted, and is
kept with 2. -/
theorem t1_kept :
    pvisit ctx sv 2 (t g) (Branch.root, 4) r0 = refPVisit sv 2 (t g) (Branch.root, 4) r0 ∧
    pvisit ctx sv 2 (t g) (Branch.root, 4) r0 =
      ([(⟨Dp, [(g, ge1 p0)]⟩, 2)], ⟨[], Flags.cut, [⟨gb, .clash⟩], 6, 5, 3⟩) :=
  ⟨rfl, rfl⟩

/-- **T2, a refusal at a result with refusals**: `p ≥ 1` with `p` a pair is a wrong type. No child,
so nothing is pruned or spent; the new refusal goes in front of the earlier one. -/
theorem t2_refused :
    pvisit ctx sv 2 tP (Branch.root, 4) r0 = refPVisit sv 2 tP (Branch.root, 4) r0 ∧
    pvisit ctx sv 2 tP (Branch.root, 4) r0 =
      ([], ⟨[], Flags.cut, [⟨g, .wrongType⟩, ⟨gb, .clash⟩], 6, 3, 2⟩) :=
  ⟨rfl, rfl⟩

/-- **T3, zero credit**: the child's share is 0, so its fee is 0, no check is made (no call), and
it is kept with 0. -/
theorem t3_zero :
    pvisit ctx sv 2 (t g) (Branch.root, 0) r0 = refPVisit sv 2 (t g) (Branch.root, 0) r0 ∧
    pvisit ctx sv 2 (t g) (Branch.root, 0) r0 =
      ([(⟨Dp, [(g, ge1 p0)]⟩, 0)], ⟨[], Flags.cut, [⟨gb, .clash⟩], 6, 3, 2⟩) :=
  ⟨rfl, rfl⟩

/-- **T3, zero credit on a refutable child**: T1's child, with no credit, is not checked and so is
kept. -/
theorem t3_zero_refutable :
    pvisit ctx sv 2 tO (Branch.root, 0) r0 = refPVisit sv 2 tO (Branch.root, 0) r0 ∧
    pvisit ctx sv 2 tO (Branch.root, 0) r0 =
      ([(⟨Dp, [(g, neg)]⟩, 0)], ⟨[], Flags.cut, [⟨gb, .clash⟩], 6, 3, 2⟩) :=
  ⟨rfl, rfl⟩

/-- **H3 at T1's node**: the invocation counter and the charged-children counter, on the shared
decision, equal their definitions before step S12 (the visit beside a count over `bchildren`). -/
theorem h3_counters :
    pvisitI ctx sv 2 tO (Branch.root, 4) (r0, 7) =
      ((refPVisit sv 2 tO (Branch.root, 4) r0).1, ((refPVisit sv 2 tO (Branch.root, 4) r0).2,
        7 + pruneInv ctx 2 (bchildren ctx Branch.root (BranchProbe.bprobe Branch.root tO))
          (split 4 1))) ∧
    pvisitC ctx sv 2 tO (Branch.root, 4) (r0, 7) =
      ((refPVisit sv 2 tO (Branch.root, 4) r0).1, ((refPVisit sv 2 tO (Branch.root, 4) r0).2,
        7 + chargedAt ctx tO (Branch.root, 4))) ∧
    (pvisitC ctx sv 2 tO (Branch.root, 4) (r0, 7)).2.2 = 8 :=
  ⟨rfl, rfl, rfl⟩

/-! ## Axioms (pinned) -/

/-- info: 'KicsLean.pvisit_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms pvisit_eq

/-- info: 'KicsLean.bdecide_eq' does not depend on any axioms -/
#guard_msgs in #print axioms bdecide_eq

/-- info: 'KicsLean.pvisitI_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms pvisitI_eq

/-- info: 'KicsLean.pvisitC_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms pvisitC_eq

end Cleap.Bridge.S12Tests
