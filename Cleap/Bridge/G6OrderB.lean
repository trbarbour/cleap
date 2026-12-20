import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.GraphGen
-- These tests pin the long reports (step U1.3: the short mode is the default).
set_option cleap.messages.long true

/-!
# Cleap.Bridge.G6OrderB: the graph commands with the two route modules imported, the pair route's module first (G6 T1)

doc/TASK-G6.md T1. `Cleap/Bridge/G6OrderA.lean` and `Cleap/Bridge/G6OrderB.lean` are the same file but
for the order of their two imports and this line; their pinned messages are the same but for the
namespace (`scripts/test-checks.sh` compares them). Since step G6.3 each graph command has one
elaborator (`Cleap.Bridge.GraphGenPair`), so the order can't choose between two.
-/

namespace Cleap.Bridge.G6OrderB

open Cleap.Std (N)

noncomputable section

/-- A number input. -/
@[logic] def qn : N := let x : N := free; atom!(1 ≤ x) &> x

/--
info: #logic_graph Cleap.Bridge.G6OrderB.qn: 1 public binder(s), in source order (the order of the public environment):
  x: leading unknown 0, root [0]
private leading unknowns: []
names: read off the binders of `LogicSkel.Cleap.Bridge.G6OrderB.qn`, as the elaborator recorded them; positions and roots are checked by the kernel (`Cleap.Bridge.G6OrderB.qn.opened`, `Cleap.Bridge.G6OrderB.qn.pubsTyped`)
qn.graph_iff: at the input x, the result v is in the graph exactly when 1 ≤ x ∧ v = Source.Val.ofNat x
added: [Cleap.Bridge.G6OrderB.qn.pubs,
 Cleap.Bridge.G6OrderB.qn.sel,
 Cleap.Bridge.G6OrderB.qn.body,
 Cleap.Bridge.G6OrderB.qn.opened,
 Cleap.Bridge.G6OrderB.qn.graph,
 Cleap.Bridge.G6OrderB.qn.pubsTyped,
 Cleap.Bridge.G6OrderB.qn.pubsNodup,
 Cleap.Bridge.G6OrderB.qn.pub,
 Cleap.Bridge.G6OrderB.qn.pubTyped,
 Cleap.Bridge.G6OrderB.qn.graph_iff]
-/
#guard_msgs in
#logic_graph qn public x
/--
info: #logic_graph_sound Cleap.Bridge.G6OrderB.qn: public roots [[0]]
Cleap.Bridge.G6OrderB.qn.sndAt: 4 rule applications: Cleap.Bridge.PairSound.Snd.atom ×1, Cleap.Bridge.PairSound.OpsRel.cons ×1, Cleap.Bridge.PairSound.OpsRel.nil ×1, Cleap.Bridge.PairSound.Snd.var ×1
Cleap.Bridge.G6OrderB.qn.snd: derived from Cleap.Bridge.G6OrderB.qn.sndAt by the `let` rule (snd_of_openN)
added: [Cleap.Bridge.G6OrderB.qn.sndAt,
 Cleap.Bridge.G6OrderB.qn.graphSound,
 Cleap.Bridge.G6OrderB.qn.soundAt,
 Cleap.Bridge.G6OrderB.qn.snd,
 Cleap.Bridge.G6OrderB.qn.soundAtRead]
-/
#guard_msgs in
#logic_graph_sound qn
/--
info: #logic_graph_covers Cleap.Bridge.G6OrderB.qn at Cleap.Bridge.defaultSchedule: public roots [[0]]
route: resource growth and the solver's progress along a leaf
Cleap.Bridge.G6OrderB.qn.cmpAt: 3 rule applications: Cleap.Bridge.PairRoute.CmpF.atom ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×1, Cleap.Bridge.PairComplete.Cmp.var ×1
Cleap.Bridge.G6OrderB.qn.cmpF: derived from Cleap.Bridge.G6OrderB.qn.cmpAt by the `let` rule (cmpF_of_openN; each public value completed at its own root)
added: [Cleap.Bridge.G6OrderB.qn.cmpAt,
 Cleap.Bridge.G6OrderB.qn.cmpF,
 Cleap.Bridge.G6OrderB.qn.graphCovers,
 Cleap.Bridge.G6OrderB.qn.coversAt,
 Cleap.Bridge.G6OrderB.qn.coversAtRead]
-/
#guard_msgs in
#logic_graph_covers qn

/-- A pair input. -/
@[logic] def qp : N × N := let p : N × N := free; atom!(1 ≤ p.1) &> p

/--
info: Cleap.Bridge.G6OrderB.qp.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G6OrderB.qp.guard_shape; realisation: binding 1: free, the pair hole on [0]
guard: an atom on field 0 of the pair on [0] (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
#logic_pair_source qp
/--
info: #logic_graph Cleap.Bridge.G6OrderB.qp: 1 public binder, a pair (step G4; the joint route):
  p: leading unknown 0, root [0], read by the pair hole (`Cleap.Bridge.Graph.pairAt`)
private leading unknowns: []
readers: the joint readers of `#logic_pair_source`, keyed by `Cleap.Bridge.G6OrderB.qp.guard_shape`; the environment reads only the public root (`Cleap.Bridge.G6OrderB.qp.envReads`)
qp.graph_iff: at the input (k, j), the result v is in the graph exactly when 1 ≤ k ∧ v = Source.Val.pair (Source.Val.ofNat k) (Source.Val.ofNat j)
added: [Cleap.Bridge.G6OrderB.qp.sel,
 Cleap.Bridge.G6OrderB.qp.body,
 Cleap.Bridge.G6OrderB.qp.opened,
 Cleap.Bridge.G6OrderB.qp.pub,
 Cleap.Bridge.G6OrderB.qp.env,
 Cleap.Bridge.G6OrderB.qp.envReads,
 Cleap.Bridge.G6OrderB.qp.graph,
 Cleap.Bridge.G6OrderB.qp.pubTyped,
 Cleap.Bridge.G6OrderB.qp.real,
 Cleap.Bridge.G6OrderB.qp.realTyped,
 Cleap.Bridge.G6OrderB.qp.realNodup,
 Cleap.Bridge.G6OrderB.qp.envReal,
 Cleap.Bridge.G6OrderB.qp.graph_iff]
-/
#guard_msgs in
#logic_graph qp public p
/--
info: #logic_graph_sound Cleap.Bridge.G6OrderB.qp: a public pair at [0]; one application of `Cleap.Bridge.Graph.graphSound_of_readers` to the joint readers
Cleap.Bridge.G6OrderB.qp.soundOfGraph: the closed source soundness, by hiding the input (`sourceSound_of_graphSound_real`)
added: [Cleap.Bridge.G6OrderB.qp.graphSound,
 Cleap.Bridge.G6OrderB.qp.soundAt,
 Cleap.Bridge.G6OrderB.qp.soundOfGraph,
 Cleap.Bridge.G6OrderB.qp.soundAtRead]
-/
#guard_msgs in
#logic_graph_sound qp
/--
info: #logic_graph_covers Cleap.Bridge.G6OrderB.qp at Cleap.Bridge.defaultSchedule: a public pair at [0]; one application of `Cleap.Bridge.Graph.graphCovers_of_readers` to the joint readers, which keep the valuation (`Keeps`, M1), from the schedule facts `Cleap.Bridge.defaultSchedule_resource` and `Cleap.Bridge.defaultSchedule_leaf`
Cleap.Bridge.G6OrderB.qp.coveredOfGraph: the closed coverage, by hiding the input (`covered_of_graphCovers_real`)
added: [Cleap.Bridge.G6OrderB.qp.graphCovers,
 Cleap.Bridge.G6OrderB.qp.coversAt,
 Cleap.Bridge.G6OrderB.qp.coveredOfGraph,
 Cleap.Bridge.G6OrderB.qp.coversAtRead]
-/
#guard_msgs in
#logic_graph_covers qp

/-- A pair among two public inputs: refused by name in step G6 (U7); since step G7.3 read by the
joint route, in either import order. -/
@[logic] def qm : N × N := let p : N × N := free; let x : N := free; atom!(x ≤ p.1) &> p

/--
info: Cleap.Bridge.G6OrderB.qm.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G6OrderB.qm.guard_shape; realisation: binding 1: free, the pair hole on [0], binding 2: free, the hole on [1]
guard: an atom of 2 terms (the number on [1], field 0; fields of the pair on [0]) (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
#logic_pair_source qm
/--
info: #logic_graph Cleap.Bridge.G6OrderB.qm: 2 public binder(s), in source order (step G7; the joint route): p (leading unknown 0, the pair hole on [0], read by `pairAt`), x (leading unknown 1, the number hole on [1], read by `numAt`)
private binder: none
readers: the joint readers of `#logic_pair_source`, keyed by `Cleap.Bridge.G6OrderB.qm.guard_shape`; the environment reads only the public roots (`Cleap.Bridge.G6OrderB.qm.envReads`)
qm.graph_iff: at the input p₁, p₂, x, the result v is in the graph exactly when x ≤ p₁ ∧ v = Source.Val.pair (Source.Val.ofNat p₁) (Source.Val.ofNat p₂)
added: [Cleap.Bridge.G6OrderB.qm.sel,
 Cleap.Bridge.G6OrderB.qm.body,
 Cleap.Bridge.G6OrderB.qm.opened,
 Cleap.Bridge.G6OrderB.qm.iface,
 Cleap.Bridge.G6OrderB.qm.env,
 Cleap.Bridge.G6OrderB.qm.envReads,
 Cleap.Bridge.G6OrderB.qm.graph,
 Cleap.Bridge.G6OrderB.qm.pubTyped,
 Cleap.Bridge.G6OrderB.qm.graph_iff]
-/
#guard_msgs in
#logic_graph qm public p x
/--
info: #logic_graph_sound Cleap.Bridge.G6OrderB.qm: the joint route, 2 public binder(s); one application of `Cleap.Bridge.Graph.graphSound_of_readers` to the joint readers; the user's statement by D2 (`soundAt_binders`)
  qm.soundAtRead: the same, read through qm.graph_iff
  qm.soundOfGraph: the closed soundness, by hiding the input
added: [Cleap.Bridge.G6OrderB.qm.graphSound,
 Cleap.Bridge.G6OrderB.qm.soundAt,
 Cleap.Bridge.G6OrderB.qm.soundOfGraph,
 Cleap.Bridge.G6OrderB.qm.soundAtRead]
-/
#guard_msgs in
#logic_graph_sound qm
/--
info: #logic_graph_covers Cleap.Bridge.G6OrderB.qm at Cleap.Bridge.defaultSchedule: the joint route, 2 public binder(s); one application of `Cleap.Bridge.Graph.graphCovers_of_readers` to the joint readers, which keep the valuation (`Keeps`), from the schedule facts `Cleap.Bridge.defaultSchedule_resource` and `Cleap.Bridge.defaultSchedule_leaf`; the user's statement by D2 (`coversAt_binders_dec`)
  qm.coversAtRead: the same, read through qm.graph_iff
  qm.coveredOfGraph: the closed coverage, by hiding the input
added: [Cleap.Bridge.G6OrderB.qm.graphCovers,
 Cleap.Bridge.G6OrderB.qm.coversAt,
 Cleap.Bridge.G6OrderB.qm.coveredOfGraph,
 Cleap.Bridge.G6OrderB.qm.coversAtRead]
-/
#guard_msgs in
#logic_graph_covers qm

end

end Cleap.Bridge.G6OrderB
