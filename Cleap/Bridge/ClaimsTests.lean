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
  obtain ⟨d, b, t, hD, hI⟩ := derivation_of_semA (e12.good 0) (e12.typed 0)
    (KicsLean.N.L.keyCons_of_guards (σ := σP) e12_keysOK)
    (KicsLean.N.L.rootRefs_of_guards (σ := σP) e12_rootOK)
    (Valuation.ofRoots_coherent _) σP_wellTyped e12_sem1
  exact Cleap.Bridge.coversObs_of_derivation (β := N) e12.ctx (fun _ => none) e12.R e12.good
    e12.typed (fun m _ => e12.bbranching m) hD hI
    (congrArg some (Cleap.Bridge.T6Run.enc_ofVal 1))

attribute [logic_capability Cleap.Tests.EmptyLog.e12 covered] e12_plain_covered

/--
info: Cleap.Tests.EmptyLog.e12: program Cleap.Tests.EmptyLog.e12.L; typing context: generated (Cleap.Tests.EmptyLog.e12.ctx); reading: joint (`Cleap.Tests.EmptyLog.e12.L` may post an atom)
  certified: Cleap.Bridge.ClaimsTests.e12_cert; evidence by hand: [Cleap.Bridge.ClaimsTests.e12_cert]; generated: [Cleap.Tests.EmptyLog.e12.good, Cleap.Tests.EmptyLog.e12.typed]; kind: an instance of the universal theorem `Cleap.Bridge.Certified.of_good_typed`; axioms: propext + Quot.sound
  covered: Cleap.Bridge.ClaimsTests.e12_plain_covered; specification: the reader's term `source% Cleap.Tests.EmptyLog.e12` with the registered encoding; observations: the named observations [Val.ofNat 1]; schedule: Cleap.Bridge.defaultSchedule; reading: joint (`Cleap.Tests.EmptyLog.e12.L` may post an atom); evidence by hand: [Cleap.Bridge.ClaimsTests.e12_plain_covered, Cleap.Bridge.instFaithfulNNat, Cleap.Tests.EmptyLog.instDemandBound, Cleap.Tests.EmptyLog.e12_keysOK, Cleap.Tests.EmptyLog.e12_rootOK, Cleap.Bridge.ClaimsTests.σP_wellTyped, Cleap.Bridge.ClaimsTests.e12_sem1, Cleap.Bridge.T6Run.enc_ofVal, Cleap.Tests.EmptyLog.σP_holds]; generated: [Cleap.Tests.EmptyLog.e12.good, Cleap.Tests.EmptyLog.e12.typed, Cleap.Tests.N.L.instLawfulBProbe, Cleap.Tests.EmptyLog.e12.R, Cleap.Tests.EmptyLog.e12.bbranching]; kind: a theorem about this query; axioms: propext + Quot.sound
  certified and covered: derived (`Cleap.Bridge.certified_coveredOn`), for the named observations [Val.ofNat 1] only, not registered
-/
#guard_msgs in
#logic_record e12
/--
info: Cleap.Tests.EmptyLog.e12:
  certified: proved by Cleap.Bridge.ClaimsTests.e12_cert (registered)
  covered: proved by Cleap.Bridge.ClaimsTests.e12_plain_covered (registered)
  certified and covered: derived from both (`Cleap.Bridge.certified_coveredOn`), for the named observations [Val.ofNat 1] only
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
  certified: proved by Cleap.Bridge.Certified.of_good_typed (Cleap.Bridge.ClaimsTests.w1q.good, Cleap.Bridge.ClaimsTests.w1q.typed), derived
  covered: unsupported: the stated schedule `Cleap.Bridge.ClaimsTests.unknownSched` has no progress evidence (`Cleap.Bridge.ClaimsTests.unknownSched.progress : Cleap.Bridge.SchedProgress Cleap.Bridge.ClaimsTests.unknownSched`): its solver may never witness a satisfiable log, so no observation is shown to be covered; certification does not need it
  certified and covered: not derived: needs both claims
-/
#guard_msgs in
#logic_claims w1q

/-! ## W2: a query with no pairing -/

@[logic] def w2q : N := atom!((N.succ N.zero) ≤ 1) &> N.zero

/--
info: Cleap.Bridge.ClaimsTests.w2q:
  certified: proved by Cleap.Bridge.Certified.of_good_typed (Cleap.Bridge.ClaimsTests.w2q.good, Cleap.Bridge.ClaimsTests.w2q.typed), derived
  covered: unsupported: no specification: the reader cannot read `Cleap.Bridge.ClaimsTests.w2q` (source%: an `atom!` operand must be a variable (bind it with `let`)   Cleap.Tests.N.zero.succ), and a supplied specification is allowed only for an observation of several values
  certified and covered: not derived: needs both claims
-/
#guard_msgs in
#logic_claims w2q

/-! ## W3: a finite table of rounds offered as coverage -/

/--
error: logic: `Cleap.Bridge.T6Run.t6_stages` does not state coverage of `Cleap.Bridge.PairUnifyGen.t6`: coverage is universal over late stages, for every observation of a specification (`Cleap.Bridge.Covered`) or for a named finite list of observations (`Cleap.Bridge.CoveredOn`), at the query's stated schedule (N2, N3 of doc/TASK-B3.md); a finite table of rounds is not coverage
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
info: Cleap.Bridge.ReadingTests.gq: program Cleap.Bridge.ReadingTests.gq.L; typing context: generated (Cleap.Bridge.ReadingTests.gq.ctx); reading: joint (`Cleap.Bridge.ReadingTests.gq.L` may post an atom)
  source: Cleap.Bridge.ReadingTests.gq_joint_reg; evidence: [Cleap.Bridge.ReadingTests.gq_joint_reg, Cleap.Bridge.instFaithfulNNat, Cleap.Bridge.ReadingTests.gq.typed]; axioms: propext + Quot.sound
  covered: Cleap.Bridge.ClaimsTests.gq_covered; specification: the reader's term `source% Cleap.Bridge.ReadingTests.gq` with the registered encoding; observations: every observation of the specification (a universal statement); schedule: Cleap.Bridge.defaultSchedule; reading: joint (`Cleap.Bridge.ReadingTests.gq.L` may post an atom); evidence by hand: [Cleap.Bridge.ClaimsTests.gq_covered, Cleap.Bridge.instFaithfulNNat, Cleap.Bridge.ReadingTests.gq_no_obs, Cleap.Bridge.AtomPaired.lin1]; generated: []; kind: a theorem about this query; axioms: propext + Quot.sound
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
  let some src := findIn registrationExt env (Capability.source.key q) | throwError "no source"
  let some cov := findIn registrationExt env (Capability.covered.key q) | throwError "no covered"
  let s := src.statement.consumeMData
  let c := cov.statement.consumeMData
  let same ← isDefEq s.getAppArgs[5]! c.getAppArgs[12]!
  logInfo m!"source: {s.getAppFn}; covered: {c.getAppFn}; same specification: {same}"

end W6

end Cleap.Bridge.ClaimsTests
