import Cleap.Bridge.G4Query
import Cleap.Bridge.Binder
-- These tests pin the long reports (step U1.3: the short mode is the default).
set_option cleap.messages.long true

/-!
# Cleap.Bridge.G6Tests: one representation of a public binder (step G6.3, G6.4 tests)

doc/TASK-G6.md T3, T4; Fable's rulings on the owner scan (`/mnt/project-files/g6/` in the project's
files; recorded in `doc/reports/REPORT-G6.md`).

* **The owner's bridge part** (G6.3): the pair's `HoleScalar` instance, in the reusable-bridge module
  `Cleap.Bridge.PairEnvKit`, is reported as the owner's bridge part, not flagged; the decision's other
  cases (a runtime class there, a bridge class elsewhere) are still flagged (`ownerDecision`).
* **No `HoleScalar` in a registered statement** (G6.3): the generated `q.env` (and so `q.graph`)
  reaches no constant of the class: it is stated by the pair binder's decoder `pairAt`.
* **T3**: a recognised pair request whose proof fails gives that request's error (the injected kernel
  failure at `q.graphCovers`, whose proof uses the result reader's completeness `jp.cR`), not
  "unsupported" and not the number route's message; a pair request the joint readers refuse carries
  the graph command's name.
* **T4**: after that failure, nothing of the covers request is left, the claims of the successful
  sibling requests (`#logic_pair_source`, `#logic_graph`, `#logic_graph_sound`) stay, and the retry
  succeeds.
-/

namespace Cleap.Bridge.G6Tests

open Lean Meta Elab
open Cleap.Tests (N)

/-! ## The owner's bridge part (G6.3) -/

/-- The owner scan's decision for the owner of the lifted pairs. -/
def prodDecision (home : Name) (scope : Cleap.Meta.InstScope) (bridgeClass : Bool) : Option (Bool × Bool) :=
  (Cleap.Meta.liftOwners.find? (·.type == ``Prod)).map fun o =>
    Cleap.Meta.ownerDecision o home scope bridgeClass

-- The pair's `HoleScalar` instance, in the owner's bridge part: not flagged, reported as such.
#guard prodDecision `Cleap.Bridge.PairEnvKit .global true == some (false, true)
-- A runtime (non-bridge) class in the bridge part: flagged (J5's threat is covered as before).
#guard prodDecision `Cleap.Bridge.PairEnvKit .global false == some (true, false)
-- A bridge class from a module outside the bridge part (a competing `HoleScalar` instance): flagged.
#guard prodDecision `Cleap.Bridge.GraphPair .global true == some (true, false)
#guard prodDecision `Cleap.Bridge.PairEnvKit (.scoped `X) false == some (true, false)
-- The owner's own modules, and a local instance anywhere: not flagged, not the bridge part.
#guard prodDecision `Cleap.Std.ProdInst .global false == some (false, false)
#guard prodDecision `Cleap.Bridge.GraphPair .local true == some (false, false)

/-- What the scan reports for `instHolePair`. -/
def holePairFinding : MetaM String := do
  let fs ← Cleap.Meta.ownerScan
  let some f := fs.find? (·.inst == ``Cleap.Bridge.PairEnvKit.instHolePair) | return "not found"
  return f.describe (← getEnv).mainModule

/--
info: "owner's bridge part: `Cleap.Bridge.PairEnvKit.instHolePair`, a global instance of `Cleap.Bridge.PairEnvKit.HoleScalar` for the owned lift `Prod.L`, from the module `Cleap.Bridge.PairEnvKit`"
-/
#guard_msgs in
#eval holePairFinding

/-! ## No `HoleScalar` in a registered statement (G6.3) -/

/-- The constants a definition's value reaches, unfolding the definitions (not the theorems) of
`Cleap.Bridge`. -/
def reachedConsts (root : Name) (fuel : Nat := 2000) : MetaM NameSet := do
  let mut seen : NameSet := {}
  let mut todo : List Name := [root]
  let mut n := fuel
  while n > 0 do
    n := n - 1
    match todo with
    | [] => break
    | c :: rest =>
      todo := rest
      if seen.contains c then continue
      seen := seen.insert c
      -- Definitions only: a proof inside a bundle (the graph's invariance) is not its statement.
      if (`Cleap.Bridge).isPrefixOf c || c == root then
        if let some (.defnInfo ci) := (← getEnv).find? c then
          todo := ci.value.getUsedConstants.toList ++ ci.type.getUsedConstants.toList ++ todo
  return seen

/-- Whether a constant belongs to the class `HoleScalar` (the class, its fields, its instances). -/
def isHoleScalar (c : Name) : Bool :=
  (``Cleap.Bridge.PairEnvKit.HoleScalar).isPrefixOf c || c == ``Cleap.Bridge.PairEnvKit.instHolePair

/-- info: true -/
#guard_msgs in
#eval do
  let cs ← reachedConsts ``Cleap.Bridge.G4Query.qp.graph
  return cs.contains ``Cleap.Bridge.Graph.pairAt && !cs.toList.any isHoleScalar

/-- info: true -/
#guard_msgs in
#eval do
  let cs ← reachedConsts ``Cleap.Bridge.G4Tutorial.qa.graph
  return !cs.toList.any isHoleScalar

-- The joint readers' realisation does reach it (which is why `q.env` no longer is it).
/-- info: true -/
#guard_msgs in
#eval do
  let cs ← reachedConsts ``Cleap.Bridge.PairEnvKit.Real.env
  return cs.toList.any isHoleScalar

/-! ## T3 and T4 -/

/-- The query of T3 and T4: one public pair, as `Cleap.Bridge.G4Query.qp`. -/
@[logic] def qg : N × N := let p : N × N := free; atom!(3 ≤ p.1) &> p

#logic_pair_source qg
#logic_graph qg public p
#logic_graph_sound qg

-- The claims before the covers request.
/--
info: Cleap.Bridge.G6Tests.qg:
  certified: proved by Cleap.Bridge.Certified.of_good_typed (Cleap.Bridge.G6Tests.qg.good, Cleap.Bridge.G6Tests.qg.typed), derived; typed certification: the conjunction with typing (`Cleap.Bridge.G6Tests.qg.typed`, generated)
  covered: unsupported: no coverage theorem registered at `Cleap.Bridge.defaultSchedule`; the schedule's evidence is registered, so a derivation gives one (`#logic_derive_claims` for a generated query; `Cleap.Bridge.coversObs_of_run` for each observation)
  sound: unsupported: no source soundness theorem registered (the soundness direction of the bridge with soundness of the search gives one, `Cleap.Bridge.SourceSound.of_semA`)
  certified and covered: not derived: needs both claims
-/
#guard_msgs in
#logic_claims qg

-- T3: the recognised covers request whose proof from the readers fails gives its own error.
set_option cleap.test.injectAt "readers" in
/--
error: #logic_graph_covers: the coverage of `Cleap.Bridge.G6Tests.qg` from the joint readers (`Cleap.Bridge.G6Tests.qg.graphCovers`) failed:
  cleap.test: injected kernel failure: (kernel) declaration type mismatch, 'Cleap.Meta.Atomic.injected' has type
    True
  but it is expected to have type
    False
-/
#guard_msgs in
#logic_graph_covers qg

-- T4: nothing of it is left; the sibling claims stay.
/--
info: [false, false, false]
-/
#guard_msgs in
#eval show MetaM _ from do
  let env ← getEnv
  return [`graphCovers, `coversAt, `coveredOfGraph].map fun n => env.contains (`Cleap.Bridge.G6Tests.qg ++ n)

/--
info: Cleap.Bridge.G6Tests.qg:
  certified: proved by Cleap.Bridge.Certified.of_good_typed (Cleap.Bridge.G6Tests.qg.good, Cleap.Bridge.G6Tests.qg.typed), derived; typed certification: the conjunction with typing (`Cleap.Bridge.G6Tests.qg.typed`, generated)
  covered: unsupported: no coverage theorem registered at `Cleap.Bridge.defaultSchedule`; the schedule's evidence is registered, so a derivation gives one (`#logic_derive_claims` for a generated query; `Cleap.Bridge.coversObs_of_run` for each observation)
  sound: unsupported: no source soundness theorem registered (the soundness direction of the bridge with soundness of the search gives one, `Cleap.Bridge.SourceSound.of_semA`)
  certified and covered: not derived: needs both claims
-/
#guard_msgs in
#logic_claims qg

-- The rollback check at the new injection point (step E9.2's mechanism), then the retry succeeds.
/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraphCovers`: the injected kernel failure at its checkpoint "readers" left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 4 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraphCovers at "readers" in
#logic_graph_covers qg

/--
info: #logic_graph_covers Cleap.Bridge.G6Tests.qg at Cleap.Bridge.defaultSchedule: a public pair at [0]; one application of `Cleap.Bridge.Graph.graphCovers_of_readers` to the joint readers, which keep the valuation (`Keeps`, M1), from the schedule facts `Cleap.Bridge.defaultSchedule_resource` and `Cleap.Bridge.defaultSchedule_leaf`
Cleap.Bridge.G6Tests.qg.coveredOfGraph: the closed coverage, by hiding the input (`covered_of_graphCovers_real`)
added: [Cleap.Bridge.G6Tests.qg.graphCovers,
 Cleap.Bridge.G6Tests.qg.coversAt,
 Cleap.Bridge.G6Tests.qg.coveredOfGraph,
 Cleap.Bridge.G6Tests.qg.coversAtRead]
-/
#guard_msgs in
#logic_graph_covers qg

/-! ### T3: a refusal of the joint readers carries the graph command's name -/

/-- An atom on fields of two pairs: the joint readers refuse it. (Until step G7 the fixture was an
atom on the second binder, G5.0's shape, which the joint route now reads.) -/
@[logic] def qs : N × N := let p : N × N := free; let r : N × N := free; atom!(p.1 ≤ r.1) &> p

/--
error: #logic_graph: the pair's joint readers (as for `#logic_pair_source`) refuse: an atom on fields of two pairs (the joint route reads one pair per atom)
-/
#guard_msgs in
#logic_graph qs public p -- pin

end Cleap.Bridge.G6Tests
