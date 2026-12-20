import Cleap.Bridge.GraphGenPair

/-!
# Tutorial: a query with a public pair (step G4)

doc/TASK-G4.md, acceptance criterion 3, and T2. The query, its commands and the statements a user
reads, in one module that imports only the generator's pair route (`Cleap.Bridge.GraphGenPair`): no
proof about the query, no comparison.

**The query.** `qa` takes a pair of numbers `p` and returns it when its first field is at least 1.
With `p` public, its graph at the input `(k, j)` holds exactly for the output `(k, j)` when `k ≥ 1`
(proved from the source semantics in `Cleap/Bridge/G4Query.lean`, `qa.graph_iff`).

**The commands**, in order: the joint source theorem (step V11), the closed claims (step B8), the
graph with `p` public, its soundness, and its coverage at the default schedule.
-/

namespace Cleap.Bridge.G4Tutorial

open KicsLean Cleap.Bridge Cleap.Bridge.Graph
open Cleap.Source (Val)
open Cleap.Tests (N)

/-- **The query**: a pair whose first field is at least 1. -/
@[logic] def qa : N × N := let p : N × N := free; atom!(1 ≤ p.1) &> p

/--
info: Cleap.Bridge.G4Tutorial.qa.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G4Tutorial.qa.guard_shape; realisation: binding 1: free, the pair hole on [0]
guard: an atom on field 0 of the pair on [0] (GSA, GCA; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in #logic_pair_source qa
/--
info: #logic_derive_claims Cleap.Bridge.G4Tutorial.qa at Cleap.Bridge.defaultSchedule:
  route: the registered joint source theorem `Cleap.Bridge.G4Tutorial.qa.sourceA` (`SourceLevelA`)
  Cleap.Bridge.G4Tutorial.qa.certified: added, registered as `certified`
  Cleap.Bridge.G4Tutorial.qa.sound: added, registered as `sound`
  Cleap.Bridge.G4Tutorial.qa.covered: added, registered as `covered`
  Cleap.Bridge.G4Tutorial.qa.covered: at `Cleap.Bridge.defaultSchedule` (closer: Linear.intervalCloser), from the schedule facts `Cleap.Bridge.defaultSchedule_resource` and `Cleap.Bridge.defaultSchedule_leaf`; it gives each observation a witnessed label and a representing valuation, not a displayed model (C7 of doc/TASK-B8.md)
  Cleap.Bridge.G4Tutorial.qa.correct: added
-/
#guard_msgs in #logic_derive_claims qa
/--
info: #logic_graph Cleap.Bridge.G4Tutorial.qa: 1 public binder, a pair (step G4; the joint route):
  p: leading unknown 0, root [0], read by the pair hole (`Cleap.Bridge.Graph.pairAt`)
private leading unknowns: []
readers: the joint readers of `#logic_pair_source`, keyed by `Cleap.Bridge.G4Tutorial.qa.guard_shape`; the environment reads only the public root (`Cleap.Bridge.G4Tutorial.qa.envReads`)
added: [Cleap.Bridge.G4Tutorial.qa.sel,
 Cleap.Bridge.G4Tutorial.qa.body,
 Cleap.Bridge.G4Tutorial.qa.opened,
 Cleap.Bridge.G4Tutorial.qa.pub,
 Cleap.Bridge.G4Tutorial.qa.env,
 Cleap.Bridge.G4Tutorial.qa.envReads,
 Cleap.Bridge.G4Tutorial.qa.graph,
 Cleap.Bridge.G4Tutorial.qa.pubTyped]
-/
#guard_msgs in #logic_graph qa public p
/--
info: #logic_graph_sound Cleap.Bridge.G4Tutorial.qa: a public pair at [0]; one application of `Cleap.Bridge.Graph.graphSound_of_readers` to the joint readers
Cleap.Bridge.G4Tutorial.qa.soundOfGraph: the closed source soundness, by hiding the input (`sourceSound_of_graphSound_real`)
added: [Cleap.Bridge.G4Tutorial.qa.graphSound,
 Cleap.Bridge.G4Tutorial.qa.soundAt,
 Cleap.Bridge.G4Tutorial.qa.soundOfGraph]
-/
#guard_msgs in #logic_graph_sound qa
/--
info: #logic_graph_covers Cleap.Bridge.G4Tutorial.qa at Cleap.Bridge.defaultSchedule: a public pair at [0]; one application of `Cleap.Bridge.Graph.graphCovers_of_readers` to the joint readers, which keep the valuation (`Keeps`, M1), from the schedule facts `Cleap.Bridge.defaultSchedule_resource` and `Cleap.Bridge.defaultSchedule_leaf`
Cleap.Bridge.G4Tutorial.qa.coveredOfGraph: the closed coverage, by hiding the input (`covered_of_graphCovers_real`)
added: [Cleap.Bridge.G4Tutorial.qa.graphCovers,
 Cleap.Bridge.G4Tutorial.qa.coversAt,
 Cleap.Bridge.G4Tutorial.qa.coveredOfGraph]
-/
#guard_msgs in #logic_graph_covers qa

/-! ## The statements a user reads

`pairAt σ qa.pub` is the public pair at the valuation `σ`. `selGraph qa.sel qa.body (u, ()) v` is
the graph at the input `u`: `v` is total, and the body derives it with `p := u`. -/

/-- Soundness at an input: a value the search represents where the public pair is `(k, j)` is in
the graph at `(k, j)`. -/
example (k j : Nat) (σ : Valuation) (v : Val (.pair .nat .nat))
    (hp : pairAt σ qa.pub = .pair (.ofNat k) (.ofNat j))
    (hr : CandRep qa.ctx qa.L scalarView σ v) :
    selGraph qa.sel qa.body (.pair (.ofNat k) (.ofNat j), ()) v :=
  qa.soundAt k j σ v hp hr

/-- Coverage at an input: every value of the graph at `(k, j)` is represented late, at a valuation
of the domain whose public pair is `(k, j)`. -/
example (k j : Nat) (v : Val (.pair .nat .nat))
    (hg : selGraph qa.sel qa.body (.pair (.ofNat k) (.ofNat j), ()) v) :
    ∃ σ, Dom qa.ctx (iface qa.pub) σ ∧ pairAt σ qa.pub = .pair (.ofNat k) (.ofNat j) ∧
      LateRep qa.ctx defaultSchedule qa.L scalarView σ v :=
  qa.coversAt k j v hg

/-- The closed claims, by hiding the input: V11's statements. -/
example : SourceSound qa.ctx (source% qa) scalarView qa.L := qa.soundOfGraph
example : Covered qa.ctx defaultSchedule (source% qa) scalarView qa.L := qa.coveredOfGraph

/-- info: 'Cleap.Bridge.G4Tutorial.qa.coversAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms qa.coversAt

end Cleap.Bridge.G4Tutorial
