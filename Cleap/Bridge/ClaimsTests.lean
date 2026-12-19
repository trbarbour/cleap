import Cleap.Bridge.T6Run
import Cleap.Bridge.ReadingTests
import Cleap.Tests.EmptyLog

/-!
# Cleap.Bridge.ClaimsTests: certification and coverage as registered statements (step B3)

doc/TASK-B3.md. `t6`'s claims (M1, M2, W5) and the direct exclusion (M4) are in
`Cleap/Bridge/T6Run.lean`. Here: `e12` (M3), the negative checks W1–W4, the joint query `gq`
(W6), the typing statement (M5) and generation off (W7).
-/

namespace Cleap.Bridge.ClaimsTests

open Lean Meta Elab Cleap.Meta
open KicsLean
open Cleap.Tests (N)
open Cleap.Source (Obs Val)

/-! ## M3: `e12` certified, its plain answer covered -/

section E12

open Cleap.Tests.EmptyLog

theorem e12_cert : Cleap.Bridge.Certified e12.ctx e12.L :=
  Cleap.Bridge.Certified.of_good_typed e12.good e12.typed

attribute [logic_capability Cleap.Tests.EmptyLog.e12 certified] e12_cert

theorem e12_sem1 : BranchTerm.semA σP (e12.L 0 Supply.root) = .value (Cleap.Tests.N.L.ofVal 1) := by
  show (KicsLean.N.L.semA σP (e12.L 0 Supply.root).toRef).map _ = _
  have : KicsLean.N.L.semA σP (e12.L 0 Supply.root).toRef = .value 1 := by decide +kernel
  rw [this]; rfl

theorem σP_wellTyped : WellTypedValuation e12.ctx σP := σP_holds.wellTyped

/-- **M3, the plain answer covered**: the named list `[1]` of observations of `source% e12`, by
the reader's term and the registered encoding, at the default schedule. -/
theorem e12_plain_covered : Cleap.Bridge.CoveredOn e12.ctx Cleap.Bridge.defaultSchedule
    (source% e12) Cleap.Bridge.scalarView e12.L [Val.ofNat 1] := by
  intro v hv _
  rw [List.mem_singleton] at hv
  subst hv
  obtain ⟨d, b, t, hD, hI⟩ := derivation_of_semA_legal (e12.good 0) (e12.typed 0)
    (e12.keyCons 0 σP) (KicsLean.LegalS.refsLegal (e12.legal 0))
    (Valuation.ofRoots_coherent _) σP_wellTyped e12_sem1
  exact Cleap.Bridge.coversObs_of_derivation (β := N) e12.ctx KicsLean.Linear.intervalCloser e12.R e12.good
    e12.typed (fun m _ => e12.bbranching m) hD hI
    (congrArg some (Cleap.Bridge.PairRoute.enc_ofVal 1))

/-- `1` is an observation of `source% e12`: its first alternative. -/
theorem e12_obs1 : Cleap.Source.Obs (source% e12) (Val.ofNat 1) :=
  ⟨Cleap.Source.Total.ofNat 1, Cleap.Source.Derives.choice_iff.mpr (.inl (.succ .nzero))⟩

/-- **M3 as named positives** (step B5, Y8): the list `[1]`, with the proof that `1` is an
observation. `e12`'s registered coverage moved here from the bare named form `e12_plain_covered`,
which promises nothing for an entry that isn't an observation. -/
@[logic_capability Cleap.Tests.EmptyLog.e12 covered]
theorem e12_named_covered : Cleap.Bridge.CoveredNamed e12.ctx Cleap.Bridge.defaultSchedule
    (source% e12) Cleap.Bridge.scalarView e12.L [Val.ofNat 1] :=
  ⟨fun v hv => by rw [List.mem_singleton.mp hv]; exact e12_obs1,
   fun v hv => e12_plain_covered v hv (by rw [List.mem_singleton.mp hv]; exact e12_obs1)⟩

/--
info: Cleap.Tests.EmptyLog.e12: program Cleap.Tests.EmptyLog.e12.L; typing context: generated (Cleap.Tests.EmptyLog.e12.ctx)
  relation proved: joint (certified, covered)
  classification (the reader's, of the query): joint (`Cleap.Tests.EmptyLog.e12.L` may post an atom)
  certified: Cleap.Bridge.ClaimsTests.e12_cert; scope: every witnessed entry, at every schedule, stopping mode, list of indices and fee slice; typed certification: the conjunction with typing (`Cleap.Tests.EmptyLog.e12.typed`, generated); declaration: by hand; registration: by hand (an attribute); evidence by hand: [Cleap.Bridge.ClaimsTests.e12_cert]; generated: [Cleap.Tests.EmptyLog.e12.good, Cleap.Tests.EmptyLog.e12.typed]; kind: an instance of the universal theorem `Cleap.Bridge.Certified.of_good_typed` at `Cleap.Tests.EmptyLog.e12.good`, `Cleap.Tests.EmptyLog.e12.typed`; direct premises (one application of `Cleap.Bridge.Certified.of_good_typed`): generated 2, schedule evidence 0, by hand 0; transitive: generated 2, reusable 0, by hand for the query 0; axioms: propext + Quot.sound; typed certification axioms (with `Cleap.Tests.EmptyLog.e12.typed`): propext + Quot.sound
  covered: Cleap.Bridge.ClaimsTests.e12_named_covered; specification: the reader's term `source% Cleap.Tests.EmptyLog.e12` with the registered encoding; observations: the listed observations [Val.ofNat 1], each shown to be one; schedule: Cleap.Bridge.defaultSchedule (closer: Linear.intervalCloser); threshold: per observation and fee slice; it gives a witnessed label and a representing valuation, not a displayed model; declaration: by hand; registration: by hand (an attribute); evidence by hand: [Cleap.Bridge.ClaimsTests.e12_named_covered, Cleap.Bridge.ClaimsTests.e12_obs1, Cleap.Bridge.ClaimsTests.e12_plain_covered, Cleap.Bridge.ClaimsTests.σP_wellTyped, Cleap.Bridge.ClaimsTests.e12_sem1, Cleap.Tests.EmptyLog.σP_holds, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Tests.EmptyLog.e12.good, Cleap.Tests.EmptyLog.e12.typed, Cleap.Tests.EmptyLog.e12.keyCons, Cleap.Tests.N.L.instLegalProbe, Cleap.Tests.EmptyLog.e12.legal, Cleap.Tests.N.L.instLawfulBProbe, Cleap.Tests.EmptyLog.e12.R, Cleap.Tests.EmptyLog.e12.bbranching]; kind: an instance of the universal theorem `And.intro`; direct premises (one application of `And.intro`): generated 0, schedule evidence 0, by hand 0; transitive: generated 8, reusable 2, by hand for the query 4 (estimated where no `@[logic_evidence]` states it); axioms: propext + Quot.sound
  sound: not registered
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_coveredNamed`), only for the listed observations [Val.ofNat 1], each shown to be one, not registered
-/
#guard_msgs in
#logic_record e12
/--
info: Cleap.Tests.EmptyLog.e12:
  certified: proved by Cleap.Bridge.ClaimsTests.e12_cert (registered); typed certification: the conjunction with typing (`Cleap.Tests.EmptyLog.e12.typed`, generated)
  covered: proved by Cleap.Bridge.ClaimsTests.e12_named_covered (registered); schedule: Cleap.Bridge.defaultSchedule; specification: the reader's; the listed observations, each shown to be one; threshold: per observation and fee slice; it gives a witnessed label and a representing valuation, not a displayed model
  sound: unsupported: no source soundness theorem registered (the soundness direction of the bridge with soundness of the search gives one, `Cleap.Bridge.SourceSound.of_semA`)
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_coveredNamed`), only for the listed observations [Val.ofNat 1], each shown to be one
-/
#guard_msgs in
#logic_claims e12

end E12

/-! ## W1: the unknown solver as the schedule's solver -/

@[logic] def w1q : N := let x : N := free; atom!(x + 1 = 3) &> x

/-- The reference stages with the solver that always answers unknown. -/
@[logic_schedule w1q]
def unknownSched : ISchedule := ⟨fun j => ⟨2 ^ j, 2 ^ j, 2 ^ j⟩, fun _ => unknownSolver⟩

/-- The unknown solver never makes progress: the empty list of atoms is satisfiable and gets no
model at any index. So no progress evidence can be supplied for `unknownSched`. -/
theorem unknownSched_no_progress : ¬ Cleap.Bridge.SchedProgress unknownSched := by
  intro h
  obtain ⟨J, hJ⟩ := h [] ⟨fun _ => 0, by simp [Linear.Models]⟩
  obtain ⟨m, hm⟩ := hJ J (Nat.le_refl _)
  simp [unknownSched, Linear.solve, solveW_unknown, List.findSome?, Linear.Leaf.modelOf] at hm

/--
info: Cleap.Bridge.ClaimsTests.w1q:
  certified: proved by Cleap.Bridge.Certified.of_good_typed (Cleap.Bridge.ClaimsTests.w1q.good, Cleap.Bridge.ClaimsTests.w1q.typed), derived; typed certification: the conjunction with typing (`Cleap.Bridge.ClaimsTests.w1q.typed`, generated)
  covered: unsupported: no coverage registered at `Cleap.Bridge.ClaimsTests.unknownSched`, and the schedule has no registered resource growth (`Cleap.Bridge.ResourceProgress`) and no progress of its solver along a leaf (`Cleap.Bridge.LeafProgress`) (`@[logic_schedule_fact]`), which derived coverage needs: both facts, or resource growth alone for a query whose successful paths all have empty logs (Y9 of doc/TASK-B6.md); a coverage theorem registered directly needs neither, and certification needs neither
  sound: unsupported: no source soundness theorem registered (the soundness direction of the bridge with soundness of the search gives one, `Cleap.Bridge.SourceSound.of_semA`)
  certified and covered: not derived: needs both claims
-/
#guard_msgs in
#logic_claims w1q

/-! ## W2: a query with no pairing -/

@[logic] def w2q : N := atom!((N.succ N.zero) ≤ 1) &> N.zero

/--
info: Cleap.Bridge.ClaimsTests.w2q:
  certified: proved by Cleap.Bridge.Certified.of_good_typed (Cleap.Bridge.ClaimsTests.w2q.good, Cleap.Bridge.ClaimsTests.w2q.typed), derived; typed certification: the conjunction with typing (`Cleap.Bridge.ClaimsTests.w2q.typed`, generated)
  covered: unsupported: no coverage registered at `Cleap.Bridge.defaultSchedule`, and the schedule has no registered resource growth (`Cleap.Bridge.ResourceProgress`) and no progress of its solver along a leaf (`Cleap.Bridge.LeafProgress`) (`@[logic_schedule_fact]`), which derived coverage needs: both facts, or resource growth alone for a query whose successful paths all have empty logs (Y9 of doc/TASK-B6.md); a coverage theorem registered directly needs neither, and certification needs neither
  sound: unsupported: no specification: the reader cannot read `Cleap.Bridge.ClaimsTests.w2q` (source%: an `atom!` operand must be a variable (bind it with `let`)   Cleap.Tests.N.zero.succ), and a supplied specification is allowed only for an observation of several values
  certified and covered: not derived: needs both claims
-/
#guard_msgs in
#logic_claims w2q

/-! ## W3: a finite table of rounds offered as coverage -/

/--
error: logic: `Cleap.Bridge.T6Run.t6_stages` does not state coverage of `Cleap.Bridge.PairUnifyGen.t6`: coverage is universal over late stages, for every observation of a specification (`Cleap.Bridge.Covered`), for a named finite list of observations (`Cleap.Bridge.CoveredOn`), or for named positives (`Cleap.Bridge.CoveredNamed`), at a named schedule (N2, N3 of doc/TASK-B3.md; Z4 of doc/TASK-B4.md; Y7 of doc/TASK-B6.md); a finite table of rounds is not coverage
-/
#guard_msgs in
attribute [logic_capability Cleap.Bridge.PairUnifyGen.t6 covered] Cleap.Bridge.T6Run.t6_stages

/-! ## W6: a joint query registered as `source` and as covered -/

section W6

open Cleap.Bridge.ReadingTests

/-- `gq` has no observation (`x + 1 ≤ 0` over numbers), so its coverage is vacuous; it is stated
of the reader's term, as its joint `source` registration is. -/
theorem gq_covered : Cleap.Bridge.Covered gq.ctx Cleap.Bridge.defaultSchedule (source% gq)
    Cleap.Bridge.scalarView gq.L := fun v hv => absurd hv (gq_no_obs v)

attribute [logic_capability Cleap.Bridge.ReadingTests.gq covered] gq_covered

/--
info: Cleap.Bridge.ReadingTests.gq: program Cleap.Bridge.ReadingTests.gq.L; typing context: generated (Cleap.Bridge.ReadingTests.gq.ctx)
  relation proved: joint (source, covered)
  classification (the reader's, of the query): joint (`Cleap.Bridge.ReadingTests.gq.L` may post an atom)
  source: Cleap.Bridge.ReadingTests.gq_joint_reg; declaration: by hand; registration: by hand (an attribute); evidence: [Cleap.Bridge.ReadingTests.gq_joint_reg, Cleap.Bridge.instFaithfulNNat, Cleap.Bridge.ReadingTests.gq.typed]; axioms: propext + Quot.sound
  certified: not registered
  covered: Cleap.Bridge.ClaimsTests.gq_covered; specification: the reader's term `source% Cleap.Bridge.ReadingTests.gq` with the registered encoding; observations: every observation of the specification (a universal statement); schedule: Cleap.Bridge.defaultSchedule (closer: Linear.intervalCloser); threshold: per observation and fee slice; it gives a witnessed label and a representing valuation, not a displayed model; declaration: by hand; registration: by hand (an attribute); evidence by hand: [Cleap.Bridge.ClaimsTests.gq_covered, Cleap.Bridge.ReadingTests.gq_no_obs, Cleap.Bridge.AtomPaired.lin1, Cleap.Bridge.instFaithfulNNat]; generated: []; kind: a theorem about this query; direct premises: none (not one application of a theorem); transitive: generated 0, reusable 2, by hand for the query 1 (estimated where no `@[logic_evidence]` states it); axioms: propext + Quot.sound
  sound: not registered
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_covered`), for every observation, not registered
-/
#guard_msgs in
#logic_record Cleap.Bridge.ReadingTests.gq

-- The two registered statements name the same specification: the term of `source`'s statement
-- (`SourceLevelA`, joint) is the term of coverage's.
/-- info: source: @SourceLevelA; covered: @Covered; same specification: true -/
#guard_msgs in
run_meta do
  let env ← getEnv
  let q := `Cleap.Bridge.ReadingTests.gq
  let some src := recordIn registrationExt env (Capability.source.key q) | throwError "no source"
  let some cov := recordIn registrationExt env (coveredKey q false 0 `Cleap.Bridge.defaultSchedule) | throwError "no covered"
  let s := src.statement.consumeMData
  let c := cov.statement.consumeMData
  let same ← isDefEq s.getAppArgs[5]! ((← decodeStatement (claimFamily `Cleap.Bridge.Covered) c).get! `e)
  logInfo m!"source: {s.getAppFn}; covered: {c.getAppFn}; same specification: {same}"

end W6

end Cleap.Bridge.ClaimsTests
