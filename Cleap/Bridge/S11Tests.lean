import KicsLean.S9Matrix

/-!
# Cleap.Bridge.S11Tests: one preparation per visited post (step S11)

doc/TASK-S11.md. `KicsLean.bvisit` (`KicsLean/BranchSearch.lean`) evaluates `preparePost` once
at a post and takes both the child and the refusal from that one result. W1 (`bvisit_eq`) states
that the visit, as a whole pair, is the children and the record of the probe (the visit before
step S11). Here:

* **T1** `t1_refused`, `t1_opens`, `t1_dead`, `t1_decided`, `t1_value`: a post whose preparation
  refuses (a wrong type), one that opens a parent, one on a dead field, one whose reference is
  already reachable (the map unchanged), and a value. Each is pinned by computation (`rfl`, the
  kernel evaluating both sides) twice: equal to the reference pair `(bchildren, brecord)`, and
  equal to its expected value. The result passed in already holds a refusal and nodes, so the
  order of refusals and the node count are checked, not only their presence.
* **T2** is the unchanged tables of rounds of steps S9, S10 and P11 (`KicsLean.S9.i2`, `i4`,
  `Cleap.Bridge.S10Tests.i6_search`, ...), which build against the new visit with no edit.
-/

namespace Cleap.Bridge.S11Tests

open KicsLean KicsLean.DecisionMap KicsLean.Linear KicsLean.S6 KicsLean.S7 KicsLean.S8 KicsLean.S9

/-- A result that already holds an answer-free history: one refusal (a clash at `gb`), five nodes,
a narrowing cut (`Flags.cut`). -/
def r0 : BResult N.L := ⟨[], Flags.cut, [⟨gb, .clash⟩], 5⟩

/-- The reference visit (the visit before step S11): the children and the record of the probe. -/
def refVisit (u : N.L) (b : Branch) (r : BResult N.L) : List Branch × BResult N.L :=
  (bchildren ctx b (BranchProbe.bprobe b u), brecord ctx b r (BranchProbe.bprobe b u))

/-- The map with the pair `p` opened. -/
def Dp : DecisionMap := [(p, .ctor 0 2)]

/-- **T1, a post whose preparation refuses**: `p ≥ 1` with `p` a pair is a wrong type. No child;
the refusal goes first, before the earlier one; one node more. -/
theorem t1_refused :
    bvisit ctx tP Branch.root r0 = refVisit tP Branch.root r0 ∧
    bvisit ctx tP Branch.root r0 =
      ([], ⟨[], Flags.cut, [⟨g, .wrongType⟩, ⟨gb, .clash⟩], 6⟩) :=
  ⟨rfl, rfl⟩

/-- **T1, a post that opens a parent**: `p.0 ≥ 1` with `p` undecided opens `p` and logs the
atom; nothing is refused. -/
theorem t1_opens :
    bvisit ctx (t g) Branch.root r0 = refVisit (t g) Branch.root r0 ∧
    bvisit ctx (t g) Branch.root r0 =
      ([⟨Dp, [(g, ge1 p0)]⟩], ⟨[], Flags.cut, [⟨gb, .clash⟩], 6⟩) :=
  ⟨rfl, rfl⟩

/-- **T1, a post on a dead field**: `x.0 ≥ 1` with the number root `x` undecided (two
constructors): no child, a dead field. -/
theorem t1_dead :
    bvisit ctx tX Branch.root r0 = refVisit tX Branch.root r0 ∧
    bvisit ctx tX Branch.root r0 =
      ([], ⟨[], Flags.cut, [⟨g, .deadField⟩, ⟨gb, .clash⟩], 6⟩) :=
  ⟨rfl, rfl⟩

/-- **T1, a post whose reference is already reachable**: with `p` opened, `p.0 ≥ 1` leaves the
map as it is. -/
theorem t1_decided :
    bvisit ctx (t g) ⟨Dp, []⟩ r0 = refVisit (t g) ⟨Dp, []⟩ r0 ∧
    bvisit ctx (t g) ⟨Dp, []⟩ r0 =
      ([⟨Dp, [(g, ge1 p0)]⟩], ⟨[], Flags.cut, [⟨gb, .clash⟩], 6⟩) :=
  ⟨rfl, rfl⟩

/-- **T1, a value**: visited by `bchildren` and `brecord` as before; the answer is recorded. -/
theorem t1_value :
    bvisit ctx .zero ⟨Dp, [(g, ge1 p0)]⟩ r0 = refVisit .zero ⟨Dp, [(g, ge1 p0)]⟩ r0 ∧
    bvisit ctx .zero ⟨Dp, [(g, ge1 p0)]⟩ r0 =
      ([], ⟨[⟨.zero, ⟨Dp, [(g, ge1 p0)]⟩⟩], Flags.cut, [⟨gb, .clash⟩], 6⟩) :=
  ⟨rfl, rfl⟩

/-! ## Axioms (pinned) -/

/-- info: 'KicsLean.bvisit_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms bvisit_eq

end Cleap.Bridge.S11Tests
