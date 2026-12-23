import Cleap.Bridge.P11Query
import Cleap.Bridge.B7FastA
import Audit.RegistrationCheck
import Cleap.Meta.PairEnvEmit
-- These tests pin the long reports (step U1.3: the short mode is the default).
set_option cleap.messages.long true

/-!
# Step B8.2: the claims of the milestone query, derived from its registered joint source theorem

doc/TASK-B8.md. This client imports the query (`Cleap.Bridge.P11Query`, whose claim declarations
are references only, registered nowhere) and a second schedule, asks `#logic_pair_source` for the
joint source theorem `qa.sourceA` (generated and registered as the query's `source` since step
V11.4; before it, the hand proof `qa_sourceA` was registered here), and asks `#logic_derive_claims`.
It writes no proof about `qa` (T1; step V11, K5: **this closes P11.6**).

* **H2**: certification, soundness, and coverage and correctness at the default schedule are emitted
  by the command; their statements are the hand declarations' of step P11 (`rfl` on the types).
* **H5**: the emitted proofs don't use P11's hand claim declarations, by their dependencies.
* **H3, T2**: the command again is a no-op with a message; at a second schedule it emits that
  schedule's two declarations and leaves the first's alone.
* **T3**: at a schedule with resource growth and no leaf progress, coverage is absent and names the
  missing fact; certification and soundness are there.
* **H4**: axioms of every emitted declaration.
* **I7** of step P11: the query's record.
* **B8.4**: the joint route's first request runs under step E5's registration check: every
  declaration it emits is recorded; so does the emitter's (step V11.4).
-/

namespace Cleap.Bridge.B8Client

open KicsLean Cleap.Bridge
open Cleap.Bridge.P11Query

/--
info: Cleap.Bridge.P11Query.qa.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.P11Query.qa.guard_shape; realisation: binding 1: free, the pair hole on [0]
guard: an atom on field 0 of the pair on [0] (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
---
info: registration: command `Cleap.Meta.PairEnvEmit.elabLogicPairSource`: recorded 2, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.P11Query.qa.guard_shape (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.P11Query.qa.sourceA (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Meta.PairEnvEmit.elabLogicPairSource in
#logic_pair_source qa

-- K4 of step V11: the generated theorem has the statement of P11's hand proof, which stays in
-- `Cleap.Bridge.P11Query` as the reference (and as the hand fixture of step B8's refusals).
example : type_of% @qa.sourceA = type_of% @qa_sourceA := rfl

/-! ## H2: the claims at the default schedule -/

/--
info: #logic_derive_claims Cleap.Bridge.P11Query.qa at Cleap.Bridge.defaultSchedule:
  route: the registered joint source theorem `Cleap.Bridge.P11Query.qa.sourceA` (`SourceLevelA`)
  Cleap.Bridge.P11Query.qa.certified: added, registered as `certified`
  Cleap.Bridge.P11Query.qa.sound: added, registered as `sound`
  Cleap.Bridge.P11Query.qa.covered: added, registered as `covered`
  Cleap.Bridge.P11Query.qa.covered: at `Cleap.Bridge.defaultSchedule` (closer: Linear.intervalCloser), from the schedule facts `Cleap.Bridge.defaultSchedule_resource` and `Cleap.Bridge.defaultSchedule_leaf`; it gives each observation a witnessed label and a representing valuation, not a displayed model (C7 of doc/TASK-B8.md)
  Cleap.Bridge.P11Query.qa.correct: added
---
info: registration: command `Cleap.Meta.PairGen.elabLogicDeriveClaims`: recorded 4, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.P11Query.qa.certified (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.P11Query.qa.correct (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.P11Query.qa.covered (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.P11Query.qa.sound (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Meta.PairGen.elabLogicDeriveClaims in
#logic_derive_claims qa

/-- The emitted statements are P11's hand declarations' (H2). -/
example : type_of% @qa.certified = type_of% @qa_certified := rfl
example : type_of% @qa.sound = type_of% @qa_sound := rfl
example : type_of% @qa.covered = type_of% @qa_covered := rfl
example : type_of% @qa.correct =
    Correct qa.ctx defaultSchedule (source% qa) scalarView qa.L := rfl

/-! ## H5: the emitted proofs don't use P11's hand claims

The constants reachable from a declaration's value, followed through the query's own namespace
(nothing outside `Cleap.Bridge.P11Query` can refer back into it: the library doesn't import the
query). Two proofs of one proposition are equal by `rfl` whatever derived them, so provenance is
checked here, not by comparing proofs. -/

/-- The constants of `Cleap.Bridge.P11Query` that the value of `n` reaches. -/
def reachIn (env : Lean.Environment) (n : Lean.Name) : Array Lean.Name := Id.run do
  let pre := `Cleap.Bridge.P11Query
  let mut seen : Array Lean.Name := #[]
  let mut todo : Array Lean.Name := #[n]
  while h : todo.size > 0 do
    let c := todo.back
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.push c
    let some ci := env.find? c | continue
    for d in (ci.type.getUsedConstants ++ ((Cleap.Meta.valueOrProof? ci).map (·.getUsedConstants)).getD #[]) do
      if pre.isPrefixOf d && !seen.contains d then todo := todo.push d
  return seen

/-- Which of P11's hand claims, and its hand joint source theorem, each emitted claim reaches: none
(step V11, K5). -/
def handReached : Lean.Elab.Command.CommandElabM (List (Lean.Name × List Lean.Name)) := do
  let env ← Lean.getEnv
  let hand := [``qa_certified, ``qa_sound, ``qa_covered, ``qa_sourceA]
  return [``qa.certified, ``qa.sound, ``qa.covered, ``qa.correct].map fun n =>
    (n, hand.filter (reachIn env n).contains)

/--
info: [(`Cleap.Bridge.P11Query.qa.certified, []), (`Cleap.Bridge.P11Query.qa.sound, []),
  (`Cleap.Bridge.P11Query.qa.covered, []), (`Cleap.Bridge.P11Query.qa.correct, [])]
-/
#guard_msgs in #eval handReached

-- The emitted coverage reaches the generated joint source theorem (the route it took).
/-- info: true -/
#guard_msgs in #eval do
  return (reachIn (← Lean.getEnv) ``qa.covered).contains `Cleap.Bridge.P11Query.qa.sourceA

/-! ## H3, T2: again, and at a second schedule -/

/--
info: #logic_derive_claims Cleap.Bridge.P11Query.qa at Cleap.Bridge.defaultSchedule:
  route: the registered joint source theorem `Cleap.Bridge.P11Query.qa.sourceA` (`SourceLevelA`)
  Cleap.Bridge.P11Query.qa.certified: reused (generated by this command earlier, same statement, still registered)
  Cleap.Bridge.P11Query.qa.sound: reused (generated by this command earlier, same statement, still registered)
  Cleap.Bridge.P11Query.qa.covered: reused (generated by this command earlier, same statement, still registered)
  Cleap.Bridge.P11Query.qa.covered: at `Cleap.Bridge.defaultSchedule` (closer: Linear.intervalCloser), from the schedule facts `Cleap.Bridge.defaultSchedule_resource` and `Cleap.Bridge.defaultSchedule_leaf`; it gives each observation a witnessed label and a representing valuation, not a displayed model (C7 of doc/TASK-B8.md)
  Cleap.Bridge.P11Query.qa.correct: reused (generated by this command earlier, same statement, still registered)
-/
#guard_msgs in
#logic_derive_claims qa

/--
info: #logic_derive_claims Cleap.Bridge.P11Query.qa at Cleap.Bridge.B7FastA.fast:
  route: the registered joint source theorem `Cleap.Bridge.P11Query.qa.sourceA` (`SourceLevelA`)
  Cleap.Bridge.P11Query.qa.certified: reused (generated by this command earlier, same statement, still registered)
  Cleap.Bridge.P11Query.qa.sound: reused (generated by this command earlier, same statement, still registered)
  Cleap.Bridge.P11Query.qa.covered_at.Cleap.Bridge.B7FastA.fast: added, registered as `covered`
  Cleap.Bridge.P11Query.qa.covered_at.Cleap.Bridge.B7FastA.fast: at `Cleap.Bridge.B7FastA.fast` (closer: not stated: `Cleap.Bridge.B7FastA.fast` is not a reference schedule `KicsLean.refSchedule c`), from the schedule facts `Cleap.Bridge.B7FastA.fast_resource` and `Cleap.Bridge.B7FastA.fast_leaf`; it gives each observation a witnessed label and a representing valuation, not a displayed model (C7 of doc/TASK-B8.md)
  Cleap.Bridge.P11Query.qa.correct_at.Cleap.Bridge.B7FastA.fast: added
-/
#guard_msgs in
#logic_derive_claims qa at Cleap.Bridge.B7FastA.fast

example : type_of% @qa.covered_at.Cleap.Bridge.B7FastA.fast =
    Covered qa.ctx Cleap.Bridge.B7FastA.fast (source% qa) scalarView qa.L := rfl

/-- The first schedule's coverage is untouched by the second request. -/
example : type_of% @qa.covered = type_of% @qa_covered := rfl

/-! ## T3: a schedule without leaf progress -/

/-- The default schedule's stages, registered with resource growth only. -/
def resOnly : KicsLean.ISchedule := ⟨defaultSchedule.stage, defaultSchedule.solver⟩

@[logic_schedule_fact]
theorem resOnly_resource : ResourceProgress resOnly := defaultSchedule_resource

/--
info: #logic_derive_claims Cleap.Bridge.P11Query.qa at Cleap.Bridge.B8Client.resOnly:
  route: the registered joint source theorem `Cleap.Bridge.P11Query.qa.sourceA` (`SourceLevelA`)
  Cleap.Bridge.P11Query.qa.certified: reused (generated by this command earlier, same statement, still registered)
  Cleap.Bridge.P11Query.qa.sound: reused (generated by this command earlier, same statement, still registered)
  Cleap.Bridge.P11Query.qa.covered_at.Cleap.Bridge.B8Client.resOnly: absent (the schedule `Cleap.Bridge.B8Client.resOnly` has no registered progress of its solver along a leaf (`Cleap.Bridge.LeafProgress`), which the joint route (`Cleap.Bridge.Covered.of_sourceLevelA`) needs: a joint program may post atoms (`@[logic_schedule_fact]`))
  Cleap.Bridge.P11Query.qa.correct_at.Cleap.Bridge.B8Client.resOnly: absent (needs all three claims)
-/
#guard_msgs in
#logic_derive_claims qa at resOnly

/-! ## H4: axioms -/

/-- info: 'Cleap.Bridge.P11Query.qa.certified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms qa.certified
/-- info: 'Cleap.Bridge.P11Query.qa.sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms qa.sound
/-- info: 'Cleap.Bridge.P11Query.qa.covered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms qa.covered
/-- info: 'Cleap.Bridge.P11Query.qa.correct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms qa.correct
/--
info: 'Cleap.Bridge.P11Query.qa.covered_at.Cleap.Bridge.B7FastA.fast' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms qa.covered_at.Cleap.Bridge.B7FastA.fast
/--
info: 'Cleap.Bridge.P11Query.qa.correct_at.Cleap.Bridge.B7FastA.fast' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms qa.correct_at.Cleap.Bridge.B7FastA.fast

/-! ## I7 of step P11: the record -/

/--
info: Cleap.Bridge.P11Query.qa: program Cleap.Bridge.P11Query.qa.L; typing context: generated (Cleap.Bridge.P11Query.qa.ctx)
  relation proved: joint (source, certified, covered, sound)
  classification (the reader's, of the query): joint (`Cleap.Bridge.P11Query.qa.L` may post an atom)
  source: Cleap.Bridge.P11Query.qa.sourceA; declaration: generated by `#logic_pair_source`; registration: by `#logic_pair_source`; evidence: [Cleap.Bridge.P11Query.qa.sourceA, Cleap.Bridge.instFaithfulProd, Cleap.Std.N, Cleap.Source.Ty.nat, Cleap.Bridge.instFaithfulNNat, Cleap.Bridge.P11Query.qa.typed]; axioms: propext + Quot.sound
  certified: Cleap.Bridge.P11Query.qa.certified; scope: every witnessed entry, at every schedule, stopping mode, list of indices and fee slice; typed certification: the conjunction with typing (`Cleap.Bridge.P11Query.qa.typed`, generated); declaration: generated by `#logic_derive_claims`; registration: by `#logic_derive_claims`; evidence by hand: [Cleap.Bridge.P11Query.qa.certified]; generated: [Cleap.Bridge.P11Query.qa.good, Cleap.Bridge.P11Query.qa.typed]; kind: an instance of the universal theorem `Cleap.Bridge.Certified.of_good_typed` at `Cleap.Bridge.P11Query.qa.good`, `Cleap.Bridge.P11Query.qa.typed`; direct premises (one application of `Cleap.Bridge.Certified.of_good_typed`): generated 2, schedule evidence 0, by hand 0; transitive: generated 2, reusable 0, by hand for the query 0; axioms: propext + Quot.sound; typed certification axioms (with `Cleap.Bridge.P11Query.qa.typed`): propext + Quot.sound
  covered: Cleap.Bridge.P11Query.qa.covered_at.Cleap.Bridge.B7FastA.fast; specification: the reader's term `source% Cleap.Bridge.P11Query.qa` with the registered encoding; observations: every observation of the specification (a universal statement); schedule: Cleap.Bridge.B7FastA.fast (closer: not stated: `Cleap.Bridge.B7FastA.fast` is not a reference schedule `KicsLean.refSchedule c`); threshold: per observation and fee slice; it gives a witnessed label and a representing valuation, not a displayed model; declaration: generated by `#logic_derive_claims`; registration: by `#logic_derive_claims`; evidence by hand: [Cleap.Bridge.P11Query.qa.covered_at.Cleap.Bridge.B7FastA.fast, Cleap.Bridge.B7FastA.fast_resource, Cleap.Bridge.B7FastA.fast_leaf, Cleap.Bridge.instFaithfulProd, Cleap.Std.N, Cleap.Source.Ty.nat, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Std.N.L.instLawfulBProbe, Cleap.Std.N.L.instLegalProbe, Cleap.Bridge.P11Query.qa.R, Cleap.Bridge.P11Query.qa.good, Cleap.Bridge.P11Query.qa.typed, Cleap.Bridge.P11Query.qa.keyCons, Cleap.Bridge.P11Query.qa.legal, Cleap.Bridge.P11Query.qa.bbranching, Cleap.Bridge.P11Query.qa.sourceA]; kind: an instance of the universal theorem `Cleap.Bridge.Covered.of_sourceLevelA` at `Cleap.Bridge.B7FastA.fast`, `Cleap.Bridge.B7FastA.fast_resource`, `Cleap.Bridge.B7FastA.fast_leaf`, `Cleap.Bridge.P11Query.qa.R`, `Cleap.Bridge.P11Query.qa.good`, `Cleap.Bridge.P11Query.qa.typed`, `Cleap.Bridge.P11Query.qa.keyCons`, `Cleap.Bridge.P11Query.qa.legal`, `Cleap.Bridge.P11Query.qa.bbranching`, `Cleap.Bridge.P11Query.qa.sourceA`; direct premises (one application of `Cleap.Bridge.Covered.of_sourceLevelA`): generated 6, schedule evidence 2, by hand 3; transitive: generated 9, reusable 4, by hand for the query 2 (estimated where no `@[logic_evidence]` states it); axioms: propext + Quot.sound
  covered: Cleap.Bridge.P11Query.qa.covered; specification: the reader's term `source% Cleap.Bridge.P11Query.qa` with the registered encoding; observations: every observation of the specification (a universal statement); schedule: Cleap.Bridge.defaultSchedule (closer: Linear.intervalCloser); threshold: per observation and fee slice; it gives a witnessed label and a representing valuation, not a displayed model; declaration: generated by `#logic_derive_claims`; registration: by `#logic_derive_claims`; evidence by hand: [Cleap.Bridge.P11Query.qa.covered, Cleap.Bridge.instFaithfulProd, Cleap.Std.N, Cleap.Source.Ty.nat, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Std.N.L.instLawfulBProbe, Cleap.Std.N.L.instLegalProbe, Cleap.Bridge.P11Query.qa.R, Cleap.Bridge.P11Query.qa.good, Cleap.Bridge.P11Query.qa.typed, Cleap.Bridge.P11Query.qa.keyCons, Cleap.Bridge.P11Query.qa.legal, Cleap.Bridge.P11Query.qa.bbranching, Cleap.Bridge.P11Query.qa.sourceA]; kind: an instance of the universal theorem `Cleap.Bridge.Covered.of_sourceLevelA` at `Cleap.Bridge.defaultSchedule`, `Cleap.Bridge.defaultSchedule_resource`, `Cleap.Bridge.defaultSchedule_leaf`, `Cleap.Bridge.P11Query.qa.R`, `Cleap.Bridge.P11Query.qa.good`, `Cleap.Bridge.P11Query.qa.typed`, `Cleap.Bridge.P11Query.qa.keyCons`, `Cleap.Bridge.P11Query.qa.legal`, `Cleap.Bridge.P11Query.qa.bbranching`, `Cleap.Bridge.P11Query.qa.sourceA`; direct premises (one application of `Cleap.Bridge.Covered.of_sourceLevelA`): generated 6, schedule evidence 2, by hand 3; transitive: generated 9, reusable 4, by hand for the query 0 (estimated where no `@[logic_evidence]` states it); axioms: propext + Quot.sound
  sound: Cleap.Bridge.P11Query.qa.sound; specification: the reader's term `source% Cleap.Bridge.P11Query.qa` with the registered encoding; candidates: every candidate of every round, at every schedule and fee slice, under every valuation and instance it represents; declaration: generated by `#logic_derive_claims`; registration: by `#logic_derive_claims`; evidence by hand: [Cleap.Bridge.P11Query.qa.sound, Cleap.Bridge.instFaithfulProd, Cleap.Std.N, Cleap.Source.Ty.nat, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Bridge.P11Query.qa.good, Cleap.Bridge.P11Query.qa.typed, Cleap.Bridge.P11Query.qa.sourceA]; kind: an instance of the universal theorem `Cleap.Bridge.SourceSound.of_sourceLevelA` at `Cleap.Bridge.P11Query.qa.good`, `Cleap.Bridge.P11Query.qa.typed`, `Cleap.Bridge.P11Query.qa.sourceA`; direct premises (one application of `Cleap.Bridge.SourceSound.of_sourceLevelA`): generated 3, schedule evidence 0, by hand 1; transitive: generated 3, reusable 4, by hand for the query 0 (estimated where no `@[logic_evidence]` states it); axioms: propext + Quot.sound
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_covered`), for every observation, not registered
  correct: correct for the reader's relation (`source% Cleap.Bridge.P11Query.qa` with the registered encoding); schedule: Cleap.Bridge.defaultSchedule; assembled: Cleap.Bridge.Correct.of_claims Cleap.Bridge.P11Query.qa.certified Cleap.Bridge.P11Query.qa.sound Cleap.Bridge.P11Query.qa.covered; axioms: propext + Quot.sound
-/
#guard_msgs in #logic_record qa

end Cleap.Bridge.B8Client
