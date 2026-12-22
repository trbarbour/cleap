import Cleap.Bridge.GraphGenPair

/-!
# Tutorial: a query with a public pair (steps G4, U1.5)

The query, its commands and the statements a user reads, importing only the generator's pair route
(`Cleap.Bridge.GraphGenPair`): no proof about the query, no comparison, no test namespace.

**The query.** `qa` takes a pair of numbers `p` and returns it when its first field is at least 1.

**The commands**, in order: the source term, the source theorem and the closed claims, then the
graph with `p` public, its soundness, and its coverage at the default schedule. The graph's request
also states the graph in arithmetic (`qa.graph_iff`), and the two others restate their claims
through it (`qa.soundAtRead`, `qa.coversAtRead`). The messages are short;
`set_option cleap.messages.long true` gives every lemma.
-/

namespace Cleap.Bridge.G4Tutorial

open KicsLean Cleap.Bridge Cleap.Bridge.Graph
open Cleap.Source (Val)
open Cleap.Std (N)

/-- **The query**: a pair whose first field is at least 1. -/
@[logic] def qa : N × N := let p : N × N := free; atom!(1 ≤ p.1) &> p

/--
info: qa := let p := free; atom!(1 ≤ p.1) &> p
-/
#guard_msgs in #logic_print qa
/--
info: qa.sourceA: the answers of `Cleap.Bridge.G4Tutorial.qa` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; atom!(1 ≤ p.1) &> p
-/
#guard_msgs in #logic_pair_source qa
/--
info: #logic_derive_claims Cleap.Bridge.G4Tutorial.qa (from its source theorem qa.sourceA):
  certified: qa.certified
  sound: qa.sound
  covered: qa.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: qa.correct
-/
#guard_msgs in #logic_derive_claims qa
/--
info: #logic_graph Cleap.Bridge.G4Tutorial.qa: public input p : N × N; private bindings: none
observation: the result, of type N × N
qa.graph: the graph, relating each public input to the results it admits
qa.graph_iff: at the input (k, j), the result v is in the graph exactly when 1 ≤ k ∧ v = Val.pair (Val.ofNat k) (Val.ofNat j)
-/
#guard_msgs in #logic_graph qa public p
/--
info: #logic_graph_sound Cleap.Bridge.G4Tutorial.qa:
  qa.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
  qa.soundOfGraph: the closed soundness, by hiding the input
  qa.soundAtRead: the same, read through qa.graph_iff
-/
#guard_msgs in #logic_graph_sound qa
/--
info: #logic_graph_covers Cleap.Bridge.G4Tutorial.qa at `Cleap.Bridge.defaultSchedule`:
  qa.coversAt: at each public input, every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  qa.coveredOfGraph: the closed coverage, by hiding the input
  qa.coversAtRead: the same, read through qa.graph_iff
-/
#guard_msgs in #logic_graph_covers qa

/-! ## The statements a user reads

`selGraph qa.sel qa.body (u, ()) v` is the graph at the input `u`; `pairAt σ qa.pub` is the public
pair at the valuation `σ`. -/

/-- The graph at `(k, j)`: exactly `(k, j)`, when `k ≥ 1`. -/
example (k j : Nat) (v : Val (.pair .nat .nat)) :
    selGraph qa.sel qa.body (.pair (.ofNat k) (.ofNat j), ()) v ↔
      1 ≤ k ∧ v = .pair (.ofNat k) (.ofNat j) :=
  qa.graph_iff k j v

/-- Soundness at an input: what the search represents where the public pair is `(k, j)` is
`(k, j)`, and `k ≥ 1`. It holds at every schedule. -/
example (k j : Nat) (σ : Valuation) (v : Val (.pair .nat .nat))
    (hp : pairAt σ qa.pub = .pair (.ofNat k) (.ofNat j))
    (hr : CandRep qa.ctx qa.L scalarView σ v) : 1 ≤ k ∧ v = .pair (.ofNat k) (.ofNat j) :=
  qa.soundAtRead k j σ v hp hr

/-- Coverage at an input: for `k ≥ 1`, `(k, j)` is represented late at a valuation of the domain
whose public pair is `(k, j)`. -/
example (k j : Nat) (hk : 1 ≤ k) :
    ∃ σ, Dom qa.ctx (iface qa.pub) σ ∧ pairAt σ qa.pub = .pair (.ofNat k) (.ofNat j) ∧
      LateRep qa.ctx defaultSchedule qa.L scalarView σ (.pair (.ofNat k) (.ofNat j)) :=
  qa.coversAtRead k j _ ⟨hk, rfl⟩

/-- The closed claims, by hiding the input. -/
example : SourceSound qa.ctx (source% qa) scalarView qa.L := qa.soundOfGraph
example : Covered qa.ctx defaultSchedule (source% qa) scalarView qa.L := qa.coveredOfGraph

/-- info: 'Cleap.Bridge.G4Tutorial.qa.coversAtRead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms qa.coversAtRead

end Cleap.Bridge.G4Tutorial
