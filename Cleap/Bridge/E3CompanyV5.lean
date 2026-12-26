import Cleap.Bridge.E3Isolation
import Cleap.Tests.Audit
import Cleap.Tests.CapabilityRecordChecked
import Cleap.Tests.AuditCycle
import Cleap.Tests.BodyUses
import Cleap.Tests.E7Shape
import Cleap.Tests.E7ShapeInst
import Cleap.Tests.E7ShapeGen
import Cleap.Tests.Operators
import Cleap.Tests.OpenAnswer
import Cleap.Tests.SortedAnswers
import Cleap.Tests.ScopedProducts
import Cleap.Tests.ScopedConservation
import Cleap.Tests.SumTo
import Cleap.Tests.Fairness
import Cleap.Tests.Cost
import Cleap.Tests.Solver
import Cleap.Tests.Exhibits
import Cleap.Tests.Constrained
import Cleap.Tests.ExactStore
import Cleap.Tests.Capsule
import Cleap.Tests.CapsuleCount
import Cleap.Tests.CountDerivations
import Cleap.Tests.TraceCount
import Cleap.Tests.TraceReader
import Cleap.Tests.GeneratedTrace
import Cleap.Tests.BagObserve
import Cleap.Tests.M19Tests
import Cleap.Tests.REP16Cases
import Cleap.Tests.REP16Needed
import Cleap.Tests.REP2Labels
import Cleap.Tests.REP2Follows
import Cleap.Tests.REP3Boundary
import Cleap.Tests.REP3Projection
import Cleap.Tests.REP6Match
import Cleap.Tests.REP10Branch
import Cleap.Tests.REP13Rename
import Cleap.Tests.REP15Cond
import Cleap.Tests.REP14Cases
import Cleap.Tests.REP19Label
import Cleap.Tests.REP22Alias
import Cleap.Tests.REP23Separate
import Cleap.Tests.REP24Worlds
import Cleap.Tests.REP25Rename
import Cleap.Tests.REP4Map
import Cleap.Tests.REP4Store
import Cleap.Tests.REP18Open
import Cleap.Tests.REP21Calls
import Cleap.Tests.REP27Env
import Cleap.Tests.REP28Guards
import Cleap.Tests.REP29Three
import Cleap.Tests.REP33Separate
import Cleap.Tests.REP32Three
import Cleap.Tests.REP31Links
import Cleap.Tests.REP5Calibration
import Cleap.Tests.REP5Independent
import Cleap.Tests.REP5Regressions
import Cleap.Tests.REP7Read
import Cleap.Tests.REP7Refused
import Cleap.Tests.REP8Read
import Cleap.Tests.REP8Refused
import Cleap.Tests.REP9Independent
import Cleap.Tests.REP9Sequences
import Cleap.Tests.REP11Queries
import Cleap.Tests.REP11Witnesses
import Cleap.Tests.REP20Mix
import Cleap.Tests.REP26Five
import Cleap.Tests.REP30Origin
import Cleap.Tests.REP34Five
import Cleap.Tests.REP34Registration
import Cleap.Tests.REP12Sites
import Cleap.Tests.REP17Constructor
import Cleap.Tests.Parallel
import Cleap.Tests.Capability
import Cleap.Tests.Precondition
import Cleap.Tests.RigidInstances
import Cleap.Tests.Grounding
import Cleap.Tests.Branch
import Cleap.Tests.Prune
import Cleap.Tests.Rounds
import Cleap.Tests.ParPrune
import Cleap.Tests.AtomSurface
import Cleap.Tests.ParallelTasks
import Cleap.Tests.ResourceContracts
import Cleap.Tests.ReservePolicy
import Cleap.Tests.SolverProgress
import Cleap.Tests.LocalDiscovery
import Cleap.Tests.IndexedRounds
import Cleap.Tests.RunTheorem
import Cleap.Tests.RunGenerated
import Cleap.Tests.StoreBuilt
import Cleap.Tests.Derive
import Cleap.Tests.EmptyLog
import Cleap.Tests.S5Evidence
import Cleap.Tests.S5Legal
import Cleap.Tests.S5Keys
import Cleap.Tests.I15Client
import Cleap.Tests.I18Client
import Cleap.Tests.I18Run
import Cleap.Tests.I20Client
import Cleap.Tests.I20Run
import Cleap.Tests.I22Client
import Cleap.Tests.I22Run
import Cleap.Tests.I24Registration
import Cleap.Tests.I25Binding
import Cleap.Tests.I25Walk
import Cleap.Tests.I26FlatTests
import Cleap.Tests.I31WalkTests
import Cleap.Tests.IntervalCloser
import Cleap.Tests.IntervalRefine
import Cleap.Tests.K7Rounds
import Cleap.Tests.AltBound
import Cleap.Tests.DeliveryPolicy
import Cleap.Tests.Prediction
import Cleap.Tests.Counters
import Cleap.Tests.ProdP4
import Cleap.Tests.ProdP5
import Cleap.Tests.Negation
import Cleap.Tests.NegProjection
import Cleap.Bridge.AtomPairedGen
import Cleap.Bridge.OpenPaired
import Cleap.Bridge.CheckedPaired
import Cleap.Bridge.PairCheckedEx
import Cleap.Bridge.PairRecGen
import Cleap.Bridge.V2Regressions
import Cleap.Bridge.PairGenReg
import Cleap.Bridge.ClaimsTests
import Cleap.Bridge.B6Tests
import Cleap.Bridge.V7Tests
import Cleap.Bridge.P6Client

/-!
# Cleap.Bridge.E3CompanyV5: step V5's client among unrelated examples (step E3.4, test C4)

doc/TASK-E3.md C4. Written by `scripts/gen-e3-company.py`; don't edit by hand. The source of
`Cleap.Bridge.V5Client`, with its namespace renamed under `Cleap.Bridge.E3Company`, is elaborated again
here, where the examples and regressions listed in the imports are in scope (every module of the
test tree as `CleapTests` lists it, without the fixtures, the pairing examples, and modules that register claims). After the
copy, `#e3_check` compares its census (`Cleap.Bridge.E3Census`: the hash of each type, the
instances named, the axioms) with the original's, recorded in `Cleap.Bridge.E3Isolation`. The
copy's pinned messages are the original's with the names renamed.
-/

section

-- These tests pin the long reports (step U1.3: the short mode is the default).
set_option cleap.messages.long true

/-!
# V5.5: a fresh client (the acceptance test, I4, G6)

A module that imports the framework (`Cleap.Meta.PairGen`) and nothing else, defines its own
recursion and its own query over `Cleap.Std.N`, and asks for the claims: one `@[logic]`
declaration, `#logic_pairing`, `#logic_claims`, and `q.correct` follows. No lemma about `add`
or any other library function is used; no theorem is proved by hand.
-/

open Cleap.Std (N)
open Cleap.Std.N

namespace Cleap.Bridge.E3Company.V5Client

/-- `6 * x + y`, by recursion on `x` with `y` fixed: the client's own function (V4's recursion
table is one recursion with one fixed parameter). -/
@[logic] def sixPlus : N → N → N
  | .zero, y => y
  | .succ x, y => N.succ (N.succ (N.succ (N.succ (N.succ (N.succ (sixPlus x y))))))

/-- The query: `6 * free`. -/
@[logic] def sixFree : N := let x : N := free; sixPlus x N.zero

/--
info: Cleap.Bridge.E3Company.V5Client.sixFree.cmpF: 32 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×2, Cleap.Bridge.PairCompleteF.Cmp.toF ×4, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.PairComplete.Cmp.nzero ×1, Cleap.Bridge.PairComplete.Supp.zero ×1, Cleap.Bridge.PairRec.CmpF.recNat ×1, Cleap.Bridge.PairComplete.Cmp.var ×3, Cleap.Bridge.PairRecGen.CmpF.succ ×6, Cleap.Bridge.PairComplete.Supp.succ ×6, KicsLean.N.L.Approx.succ ×6
Cleap.Bridge.E3Company.V5Client.sixFree.snd: 14 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×2, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.nzero ×1, Cleap.Bridge.PairRec.Snd.recNat ×1, Cleap.Bridge.PairSound.Snd.var ×3, Cleap.Bridge.PairSound.Snd.succ ×6
reference forms: [Cleap.Bridge.E3Company.V5Client.sixPlus.toRef_rec]
-/
#guard_msgs in
#logic_pairing sixFree

/--
info: #logic_derive_claims Cleap.Bridge.E3Company.V5Client.sixFree at Cleap.Bridge.defaultSchedule:
  Cleap.Bridge.E3Company.V5Client.sixFree.certified: added, registered as `certified`
  Cleap.Bridge.E3Company.V5Client.sixFree.sound: added, registered as `sound`
  Cleap.Bridge.E3Company.V5Client.sixFree.covered: added, registered as `covered`
  Cleap.Bridge.E3Company.V5Client.sixFree.correct: added
-/
#guard_msgs in
#logic_derive_claims sixFree

/-- **G6.** The generated correctness claim of the fresh query, at its type. -/
example : Cleap.Bridge.Correct sixFree.ctx Cleap.Bridge.defaultSchedule (source% sixFree)
    Cleap.Bridge.scalarView sixFree.L := sixFree.correct

/--
info: 'Cleap.Bridge.E3Company.V5Client.sixFree.correct' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms sixFree.correct

/--
info: Cleap.Bridge.E3Company.V5Client.sixFree: program Cleap.Bridge.E3Company.V5Client.sixFree.L; typing context: generated (Cleap.Bridge.E3Company.V5Client.sixFree.ctx)
  relation proved: joint (certified, covered, sound)
  classification (the reader's, of the query): binding
  certified: Cleap.Bridge.E3Company.V5Client.sixFree.certified; scope: every witnessed entry, at every schedule, stopping mode, list of indices and fee slice; typed certification: the conjunction with typing (`Cleap.Bridge.E3Company.V5Client.sixFree.typed`, generated); declaration: generated by `#logic_derive_claims`; registration: by `#logic_derive_claims`; evidence by hand: [Cleap.Bridge.E3Company.V5Client.sixFree.certified]; generated: [Cleap.Bridge.E3Company.V5Client.sixFree.good, Cleap.Bridge.E3Company.V5Client.sixFree.typed]; kind: an instance of the universal theorem `Cleap.Bridge.Certified.of_good_typed` at `Cleap.Bridge.E3Company.V5Client.sixFree.good`, `Cleap.Bridge.E3Company.V5Client.sixFree.typed`; direct premises (one application of `Cleap.Bridge.Certified.of_good_typed`): generated 2, schedule evidence 0, by hand 0; transitive: generated 2, reusable 0, by hand for the query 0; axioms: propext + Quot.sound; typed certification axioms (with `Cleap.Bridge.E3Company.V5Client.sixFree.typed`): propext + Quot.sound
  covered: Cleap.Bridge.E3Company.V5Client.sixFree.covered; specification: the reader's term `source% Cleap.Bridge.E3Company.V5Client.sixFree` with the registered encoding; observations: every observation of the specification (a universal statement); schedule: Cleap.Bridge.defaultSchedule (closer: KicsLean.Linear.intervalCloser); threshold: per observation and fee slice; it gives a witnessed label and a representing valuation, not a displayed model; declaration: generated by `#logic_derive_claims`; registration: by `#logic_derive_claims`; evidence by hand: [Cleap.Bridge.E3Company.V5Client.sixFree.covered, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Bridge.E3Company.V5Client.sixFree.R, Cleap.Bridge.E3Company.V5Client.sixFree.cmpF, Cleap.Bridge.E3Company.V5Client.sixFree.natOnly, Cleap.Bridge.E3Company.V5Client.sixFree.good, Cleap.Bridge.E3Company.V5Client.sixFree.typed, Cleap.Bridge.E3Company.V5Client.sixFree.keyCons, Cleap.Bridge.E3Company.V5Client.sixFree.legal, Cleap.Bridge.E3Company.V5Client.sixFree.bbranching]; kind: an instance of the universal theorem `Cleap.Bridge.PairRoute.covered_of_pairing_at` at `Cleap.Bridge.defaultSchedule_resource`, `Cleap.Bridge.defaultSchedule_leaf`, `Cleap.Bridge.E3Company.V5Client.sixFree.R`, `Cleap.Bridge.E3Company.V5Client.sixFree.cmpF`, `Cleap.Bridge.E3Company.V5Client.sixFree.natOnly`, `Cleap.Bridge.E3Company.V5Client.sixFree.good`, `Cleap.Bridge.E3Company.V5Client.sixFree.typed`, `Cleap.Bridge.E3Company.V5Client.sixFree.keyCons`, `Cleap.Bridge.E3Company.V5Client.sixFree.legal`, `Cleap.Bridge.E3Company.V5Client.sixFree.bbranching`; direct premises (one application of `Cleap.Bridge.PairRoute.covered_of_pairing_at`): generated 7, schedule evidence 2, by hand 0; transitive: generated 8, reusable 1, by hand for the query 0 (estimated where no `@[logic_evidence]` states it); axioms: propext + Quot.sound
  sound: Cleap.Bridge.E3Company.V5Client.sixFree.sound; specification: the reader's term `source% Cleap.Bridge.E3Company.V5Client.sixFree` with the registered encoding; candidates: every candidate of every round, at every schedule and fee slice, under every valuation and instance it represents; declaration: generated by `#logic_derive_claims`; registration: by `#logic_derive_claims`; evidence by hand: [Cleap.Bridge.E3Company.V5Client.sixFree.sound, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Bridge.E3Company.V5Client.sixFree.good, Cleap.Bridge.E3Company.V5Client.sixFree.typed, Cleap.Bridge.E3Company.V5Client.sixFree.snd]; kind: an instance of the universal theorem `Cleap.Bridge.PairRoute.sourceSound_of_snd` at `Cleap.Bridge.E3Company.V5Client.sixFree.good`, `Cleap.Bridge.E3Company.V5Client.sixFree.typed`, `Cleap.Bridge.E3Company.V5Client.sixFree.snd`; direct premises (one application of `Cleap.Bridge.PairRoute.sourceSound_of_snd`): generated 3, schedule evidence 0, by hand 0; transitive: generated 3, reusable 1, by hand for the query 0 (estimated where no `@[logic_evidence]` states it); axioms: propext + Quot.sound
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_covered`), for every observation, not registered
  correct: correct for the reader's relation (`source% Cleap.Bridge.E3Company.V5Client.sixFree` with the registered encoding); schedule: Cleap.Bridge.defaultSchedule; assembled: Cleap.Bridge.Correct.of_claims Cleap.Bridge.E3Company.V5Client.sixFree.certified Cleap.Bridge.E3Company.V5Client.sixFree.sound Cleap.Bridge.E3Company.V5Client.sixFree.covered; axioms: propext + Quot.sound
-/
#guard_msgs in
#logic_record sixFree

/-! ## I4: the four counts (J7), and what the client imported -/

/-- The counts of a generated claim `q.c`, by the record's own rule (`Cleap.Meta.claimMeasure`, Y8
of doc/TASK-B6.md): the registration that survives in its slot, its generated premises, schedule
evidence and premises by hand, and whether its registration was by hand. -/
def counts (q c : Lean.Name) : Lean.MetaM (Nat × Nat × Nat × Bool) := do
  let slot? := match c with
    | `certified => some (Cleap.Meta.Capability.certified.key q)
    | `sound => some (Cleap.Meta.soundKey q false)
    | `covered => some (Cleap.Meta.coveredKey q false 0 ``Cleap.Bridge.defaultSchedule)
    | _ => none
  let (thm, d?, regHand) ← Cleap.Meta.claimMeasure slot? (q ++ c)
  unless Cleap.Meta.isGeneratedDecl (← Lean.getEnv) thm do throwError "`{thm}` is not generated"
  let some d := d? | throwError "`{thm}` is not one application of a theorem"
  return (d.generated, d.schedule, d.byHand, regHand)

/--
info: [(certified, (2, (0, (0, false)))),
 (sound, (3, (0, (0, false)))),
 (covered, (7, (2, (0, false)))),
 (correct, (3, (0, (0, false))))]
-/
#guard_msgs in
run_meta do
  let q := `Cleap.Bridge.E3Company.V5Client.sixFree
  let mut out : List (Lean.Name × Nat × Nat × Nat × Bool) := []
  for c in [`certified, `sound, `covered, `correct] do
    out := out ++ [(c, ← counts q c)]
  Lean.logInfo m!"{out}"

-- (The client's check that it imports no example module: left out of the company copy.)

/-! ## I5: the same query with soundness alone requested -/

/-- `6 * free` again, under another name, for the soundness half alone. -/
@[logic] def sixFreeS : N := let x : N := free; sixPlus x N.zero

/--
info: Cleap.Bridge.E3Company.V5Client.sixFreeS.snd: 14 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×2, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.nzero ×1, Cleap.Bridge.PairRec.Snd.recNat ×1, Cleap.Bridge.PairSound.Snd.var ×3, Cleap.Bridge.PairSound.Snd.succ ×6
reference forms: [Cleap.Bridge.E3Company.V5Client.sixPlus.toRef_rec]
-/
#guard_msgs in
#logic_pairing_snd sixFreeS

/--
info: #logic_derive_claims Cleap.Bridge.E3Company.V5Client.sixFreeS at Cleap.Bridge.defaultSchedule:
  Cleap.Bridge.E3Company.V5Client.sixFreeS.certified: added, registered as `certified`
  Cleap.Bridge.E3Company.V5Client.sixFreeS.sound: added, registered as `sound`
  Cleap.Bridge.E3Company.V5Client.sixFreeS.covered: absent (missing [Cleap.Bridge.E3Company.V5Client.sixFreeS.cmpF]; the completeness half is available but not requested)
  Cleap.Bridge.E3Company.V5Client.sixFreeS.correct: absent (needs all three claims)
-/
#guard_msgs in
#logic_derive_claims sixFreeS

/--
info: [(snd, true), (cmpF, false), (natOnly, false), (sound, true), (covered, false), (correct, false)]
-/
#guard_msgs in
run_meta do
  let env ← Lean.getEnv
  let q := `Cleap.Bridge.E3Company.V5Client.sixFreeS
  Lean.logInfo m!"{[`snd, `cmpF, `natOnly, `sound, `covered, `correct].map fun c =>
    (c, env.contains (q ++ c))}"

/--
info: Cleap.Bridge.E3Company.V5Client.sixFreeS: program Cleap.Bridge.E3Company.V5Client.sixFreeS.L; typing context: generated (Cleap.Bridge.E3Company.V5Client.sixFreeS.ctx)
  relation proved: joint (certified, sound)
  classification (the reader's, of the query): binding
  certified: Cleap.Bridge.E3Company.V5Client.sixFreeS.certified; scope: every witnessed entry, at every schedule, stopping mode, list of indices and fee slice; typed certification: the conjunction with typing (`Cleap.Bridge.E3Company.V5Client.sixFreeS.typed`, generated); declaration: generated by `#logic_derive_claims`; registration: by `#logic_derive_claims`; evidence by hand: [Cleap.Bridge.E3Company.V5Client.sixFreeS.certified]; generated: [Cleap.Bridge.E3Company.V5Client.sixFreeS.good, Cleap.Bridge.E3Company.V5Client.sixFreeS.typed]; kind: an instance of the universal theorem `Cleap.Bridge.Certified.of_good_typed` at `Cleap.Bridge.E3Company.V5Client.sixFreeS.good`, `Cleap.Bridge.E3Company.V5Client.sixFreeS.typed`; direct premises (one application of `Cleap.Bridge.Certified.of_good_typed`): generated 2, schedule evidence 0, by hand 0; transitive: generated 2, reusable 0, by hand for the query 0; axioms: propext + Quot.sound; typed certification axioms (with `Cleap.Bridge.E3Company.V5Client.sixFreeS.typed`): propext + Quot.sound
  covered: not registered
  sound: Cleap.Bridge.E3Company.V5Client.sixFreeS.sound; specification: the reader's term `source% Cleap.Bridge.E3Company.V5Client.sixFreeS` with the registered encoding; candidates: every candidate of every round, at every schedule and fee slice, under every valuation and instance it represents; declaration: generated by `#logic_derive_claims`; registration: by `#logic_derive_claims`; evidence by hand: [Cleap.Bridge.E3Company.V5Client.sixFreeS.sound, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Bridge.E3Company.V5Client.sixFreeS.good, Cleap.Bridge.E3Company.V5Client.sixFreeS.typed, Cleap.Bridge.E3Company.V5Client.sixFreeS.snd]; kind: an instance of the universal theorem `Cleap.Bridge.PairRoute.sourceSound_of_snd` at `Cleap.Bridge.E3Company.V5Client.sixFreeS.good`, `Cleap.Bridge.E3Company.V5Client.sixFreeS.typed`, `Cleap.Bridge.E3Company.V5Client.sixFreeS.snd`; direct premises (one application of `Cleap.Bridge.PairRoute.sourceSound_of_snd`): generated 3, schedule evidence 0, by hand 0; transitive: generated 3, reusable 1, by hand for the query 0 (estimated where no `@[logic_evidence]` states it); axioms: propext + Quot.sound
-/
#guard_msgs in
#logic_record sixFreeS

end Cleap.Bridge.E3Company.V5Client

end

/-- info: E3 census under Cleap.Bridge.E3Company.V5Client: 105 declarations, as recorded in Cleap.Bridge.E3Isolation.v5 -/
#guard_msgs in
#e3_check Cleap.Bridge.E3Isolation.v5 in Cleap.Bridge.E3Company.V5Client
