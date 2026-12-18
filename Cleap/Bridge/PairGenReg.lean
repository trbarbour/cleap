import Cleap.Meta.PairGen
import Cleap.Bridge.S5Call5
import Cleap.Bridge.S5Guard

/-!
# Cleap.Bridge.PairGenReg: the generated pairings and their registered routes (step V4)

doc/TASK-V4.md V4.3, V4.4; Fable's review after V4.3.

* **G1–G3**: `#logic_pairing` emits `q.T`, `q.toRef_eq`, `q.cmpF`, `q.snd` and `q.natOnly` for
  `call5`, `call6`, `call6U` and `predQ`; the rules each proof applies are pinned.
* **G4**: each query's coverage is one application of `covered_of_cmpF` to seven generated
  arguments, registered as the query's `covered` capability. A later registration replaces the
  earlier (hand) one, which stays as a regression (H8); `call6U` and `predQ` are registered for the
  first time.
* **G5, G6**: source soundness of every round from the generated soundness, through
  `PairGenRules.sound_of_snd`.
-/

open Cleap.Tests (N)

namespace Cleap.Bridge.PairGenReg
/-! ## G1–G3 -/

/--
info: Cleap.Bridge.LetFuelCall.call5.cmpF: 30 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×5, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.PairLetF.CmpF.letF ×1, Cleap.Bridge.PairRec.CmpF.recNat ×2, Cleap.Bridge.PairComplete.Cmp.var ×6, Cleap.Bridge.PairRecGen.CmpF.succ ×2, Cleap.Bridge.PairComplete.Supp.succ ×3, KicsLean.N.L.Approx.succ ×4, Cleap.Bridge.PairRec.Supp.recL ×1, Cleap.Bridge.PairLetF.LetCmp.of_mono ×1, Cleap.Bridge.PairGenRules.recL_mono_all ×2
Cleap.Bridge.LetFuelCall.call5.snd: 13 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×2, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairRec.Snd.recNat ×2, Cleap.Bridge.PairSound.Snd.var ×6, Cleap.Bridge.PairSound.Snd.succ ×2
reference forms: [Cleap.Tests.Constraints.add.toRef_rec]
-/
#guard_msgs in
#logic_pairing Cleap.Bridge.LetFuelCall.call5
/--
info: Cleap.Bridge.S5Guard.call6.cmpF: 34 rule applications: Cleap.Bridge.PairRoute.CmpF.choice ×1, Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×6, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.PairRoute.CmpF.atom ×1, Cleap.Bridge.PairLetF.CmpF.letF ×1, Cleap.Bridge.PairRec.CmpF.recNat ×2, Cleap.Bridge.PairComplete.Cmp.var ×6, Cleap.Bridge.PairRecGen.CmpF.succ ×2, Cleap.Bridge.PairComplete.Supp.succ ×3, KicsLean.N.L.Approx.succ ×4, Cleap.Bridge.PairRec.Supp.recL ×1, Cleap.Bridge.PairLetF.LetCmp.of_mono ×1, Cleap.Bridge.PairGenRules.recL_mono_all ×2, Cleap.Bridge.PairComplete.Cmp.nzero ×1
Cleap.Bridge.S5Guard.call6.snd: 18 rule applications: Cleap.Bridge.PairSound.Snd.choice ×1, Cleap.Bridge.PairSound.Snd.let_ ×2, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.atom ×1, Cleap.Bridge.PairSound.OpsRel.cons ×1, Cleap.Bridge.PairSound.OpsRel.nil ×1, Cleap.Bridge.PairRec.Snd.recNat ×2, Cleap.Bridge.PairSound.Snd.var ×6, Cleap.Bridge.PairSound.Snd.succ ×2, Cleap.Bridge.PairSound.Snd.nzero ×1
reference forms: [Cleap.Tests.Constraints.add.toRef_rec]
-/
#guard_msgs in
#logic_pairing Cleap.Bridge.S5Guard.call6
/--
info: Cleap.Bridge.S5Guard.call6U.cmpF: 34 rule applications: Cleap.Bridge.PairRoute.CmpF.choice ×1, Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×6, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.PairRoute.CmpF.atom ×1, Cleap.Bridge.PairLetF.CmpF.letF ×1, Cleap.Bridge.PairRec.CmpF.recNat ×2, Cleap.Bridge.PairComplete.Cmp.var ×6, Cleap.Bridge.PairRecGen.CmpF.succ ×2, Cleap.Bridge.PairComplete.Supp.succ ×3, KicsLean.N.L.Approx.succ ×4, Cleap.Bridge.PairRec.Supp.recL ×1, Cleap.Bridge.PairLetF.LetCmp.of_mono ×1, Cleap.Bridge.PairGenRules.recL_mono_all ×2, Cleap.Bridge.PairComplete.Cmp.nzero ×1
Cleap.Bridge.S5Guard.call6U.snd: 18 rule applications: Cleap.Bridge.PairSound.Snd.choice ×1, Cleap.Bridge.PairSound.Snd.let_ ×2, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.atom ×1, Cleap.Bridge.PairSound.OpsRel.cons ×1, Cleap.Bridge.PairSound.OpsRel.nil ×1, Cleap.Bridge.PairRec.Snd.recNat ×2, Cleap.Bridge.PairSound.Snd.var ×6, Cleap.Bridge.PairSound.Snd.succ ×2, Cleap.Bridge.PairSound.Snd.nzero ×1
reference forms: [Cleap.Tests.Constraints.add.toRef_rec]
-/
#guard_msgs in
#logic_pairing Cleap.Bridge.S5Guard.call6U
/--
info: Cleap.Tests.S5Evidence.predQ.cmpF: 11 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×2, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.PairGenRules.Cmp.caseC ×1, Cleap.Bridge.PairComplete.Cmp.var ×2, Cleap.Bridge.PairComplete.Cmp.nzero ×1, Cleap.Bridge.PairRoute.Cmp.letVar ×1, Cleap.Bridge.PairComplete.Cmp.atom ×1
Cleap.Tests.S5Evidence.predQ.snd: 11 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×2, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.case ×1, Cleap.Bridge.PairSound.Snd.var ×3, Cleap.Bridge.PairSound.Snd.nzero ×1, Cleap.Bridge.PairSound.Snd.atom ×1, Cleap.Bridge.PairSound.OpsRel.cons ×1, Cleap.Bridge.PairSound.OpsRel.nil ×1
reference forms: [Cleap.Tests.S5Evidence.predQ.M1.toRef_case]
-/
#guard_msgs in
#logic_pairing Cleap.Tests.S5Evidence.predQ

/-! ## V5.4, G2: the claims, generated and registered (J4, J6)

`#logic_claims q` emits `q.certified`, `q.sound`, `q.natOnly`, `q.covered` and `q.correct`, each
one application of its bridge theorem to generated arguments, and registers the three claims. The
hand registrations these replaced are removed (`S5Call5`, `S5Guard`), so no record depends on the
order of imports; the hand theorems stay as regressions. -/

/--
info: #logic_claims Cleap.Bridge.LetFuelCall.call5:
  correct: Cleap.Bridge.LetFuelCall.call5.correct
  certified: Cleap.Bridge.LetFuelCall.call5.certified, registered
  sound: Cleap.Bridge.LetFuelCall.call5.sound, registered
  covered: Cleap.Bridge.LetFuelCall.call5.covered, registered
-/
#guard_msgs in
#logic_claims Cleap.Bridge.LetFuelCall.call5
/--
info: #logic_claims Cleap.Bridge.S5Guard.call6:
  correct: Cleap.Bridge.S5Guard.call6.correct
  certified: Cleap.Bridge.S5Guard.call6.certified, registered
  sound: Cleap.Bridge.S5Guard.call6.sound, registered
  covered: Cleap.Bridge.S5Guard.call6.covered, registered
-/
#guard_msgs in
#logic_claims Cleap.Bridge.S5Guard.call6
/--
info: #logic_claims Cleap.Bridge.S5Guard.call6U:
  correct: Cleap.Bridge.S5Guard.call6U.correct
  certified: Cleap.Bridge.S5Guard.call6U.certified, registered
  sound: Cleap.Bridge.S5Guard.call6U.sound, registered
  covered: Cleap.Bridge.S5Guard.call6U.covered, registered
-/
#guard_msgs in
#logic_claims Cleap.Bridge.S5Guard.call6U
/--
info: #logic_claims Cleap.Tests.S5Evidence.predQ:
  correct: Cleap.Tests.S5Evidence.predQ.correct
  certified: Cleap.Tests.S5Evidence.predQ.certified, registered
  sound: Cleap.Tests.S5Evidence.predQ.sound, registered
  covered: Cleap.Tests.S5Evidence.predQ.covered, registered
-/
#guard_msgs in
#logic_claims Cleap.Tests.S5Evidence.predQ

/-! ## V5.3, G3: the joint pairing of `call5` (J5)

`SourceLevelA` at the lifted type and the registered encoding, from the two generated halves. It
is the joint relation; the binding reading isn't reached (REPORT-V5). -/

/-- **G3.** `call5` observes exactly the joint answers of its generated program, read by the
registered encoding. -/
theorem call5_joint : Cleap.Bridge.SourceLevelA Cleap.Bridge.LetFuelCall.call5.ctx
    (source% Cleap.Bridge.LetFuelCall.call5) Cleap.Bridge.Faithful.enc
    Cleap.Bridge.LetFuelCall.call5.L :=
  Cleap.Bridge.PairRoute.sourceLevelA_of_halves _ Cleap.Bridge.LetFuelCall.call5.snd
    Cleap.Bridge.LetFuelCall.call5.cmpF Cleap.Bridge.LetFuelCall.call5.natOnly

/-! ## G5: source soundness of `call5`'s run -/

open KicsLean (Valuation Coherent Instance roundI) in
open Cleap.Source (Total Val) in
/-- **G5.** Every candidate of every round, at every fee slice and schedule, that holds under a
coherent valuation `σ` with an instance `w`, has `w = (m + m) + (m + m)`: the generated soundness
`call5.snd` and the soundness of the search, with no table. -/
theorem call5_run_sound (slice : Nat) (sch : KicsLean.ISchedule) (j : Nat) {σ : Valuation}
    (hσ : Coherent σ) {c : KicsLean.Candidate N.L}
    (hc : c ∈ (roundI Cleap.Bridge.LetFuelCall.call5.ctx slice sch
      Cleap.Bridge.LetFuelCall.call5.R.run j).candidates)
    (hH : c.answer.branch.Holds Cleap.Bridge.LetFuelCall.call5.ctx σ) {w : N}
    (hI : Instance σ c.answer.value w) : ∃ m, w = N.L.ofVal ((m + m) + (m + m)) := by
  obtain ⟨w', ho, rfl⟩ := Cleap.Bridge.PairGenRules.sound_of_snd Cleap.Bridge.LetFuelCall.call5.R
    Cleap.Bridge.LetFuelCall.call5.snd Cleap.Bridge.LetFuelCall.call5.good
    Cleap.Bridge.LetFuelCall.call5.typed slice sch j hσ hc hH hI
  obtain ⟨m, e⟩ := (Cleap.Bridge.LetFuelCall.call5_obs _).mp ho
  exact ⟨m, by rw [Val.ofNat_injective e]⟩

/-! ## G6: `call6U_only_zero` from the generated soundness -/

open Cleap.Source (Derives Val Env) in
/-- `call6U`'s term derives no number but `0`: its guard `b + 1 ≤ 0` holds of no number. -/
theorem call6U_derives {w : Nat} (h : Derives Env.nil (source% Cleap.Bridge.S5Guard.call6U)
    (Val.ofNat w)) : w = 0 := by
  rcases Derives.choice_iff.mp h with h | h
  · obtain ⟨u, -, h⟩ := Derives.let_iff.mp h
    rcases Derives.guard_iff.mp h with e | ⟨hc, -⟩
    · exact absurd e Cleap.Bridge.LetFuelCall.ofNat_ne_bot
    rcases Derives.atom_iff.mp hc with hb | ⟨-, s, hs, ht⟩
    · exact nomatch hb
    simp only [Cleap.Source.linVal] at hs
    split at hs
    next _ _ _ _ _ h0 =>
      injection hs with hs
      subst hs
      cases h0
      simp only [Cleap.Source.Rel.test, decide_eq_true_eq, Int.ofNat_eq_coe] at ht
      omega
    · cases hs
  · exact Val.ofNat_injective ((Cleap.Source.Total.ofNat w).le_eq (Derives.nzero_iff.mp h))

open KicsLean (Valuation Coherent Instance roundI) in
/-- **G6.** `call6U_only_zero`, from `call6U.snd` and the soundness of the search: at every index
of every schedule and every fee slice, a candidate that holds under a coherent `σ` has only `0`
as an instance. -/
theorem call6U_only_zero_gen (slice : Nat) (sch : KicsLean.ISchedule) (j : Nat) {σ : Valuation}
    (hσ : Coherent σ) {c : KicsLean.Candidate N.L}
    (hc : c ∈ (roundI Cleap.Bridge.S5Guard.call6U.ctx slice sch
      Cleap.Bridge.S5Guard.call6U.R.run j).candidates)
    (hH : c.answer.branch.Holds Cleap.Bridge.S5Guard.call6U.ctx σ) {w : N}
    (hI : Instance σ c.answer.value w) : w = N.L.ofVal 0 := by
  obtain ⟨w', ⟨_, hd⟩, rfl⟩ := Cleap.Bridge.PairGenRules.sound_of_snd Cleap.Bridge.S5Guard.call6U.R
    Cleap.Bridge.S5Guard.call6U.snd Cleap.Bridge.S5Guard.call6U.good
    Cleap.Bridge.S5Guard.call6U.typed slice sch j hσ hc hH hI
  rw [call6U_derives hd]

/-! ## C6: the records -/

/--
info: Cleap.Bridge.LetFuelCall.call5: program Cleap.Bridge.LetFuelCall.call5.L; typing context: generated (Cleap.Bridge.LetFuelCall.call5.ctx); reading: binding
  certified: Cleap.Bridge.LetFuelCall.call5.certified; scope: every witnessed entry, at every schedule, stopping mode, list of indices and fee slice; typed certification: the conjunction with typing (`Cleap.Bridge.LetFuelCall.call5.typed`, generated); evidence by hand: [Cleap.Bridge.LetFuelCall.call5.certified]; generated: [Cleap.Bridge.LetFuelCall.call5.good, Cleap.Bridge.LetFuelCall.call5.typed]; kind: an instance of the universal theorem `Cleap.Bridge.Certified.of_good_typed` at `Cleap.Bridge.LetFuelCall.call5.good`, `Cleap.Bridge.LetFuelCall.call5.typed`; counts: generated 2, reusable 0, by hand for the query 0, registration by hand 1; axioms: propext + Quot.sound; typed certification axioms (with `Cleap.Bridge.LetFuelCall.call5.typed`): propext + Quot.sound
  covered: Cleap.Bridge.LetFuelCall.call5.covered; specification: the reader's term `source% Cleap.Bridge.LetFuelCall.call5` with the registered encoding; observations: every observation of the specification (a universal statement); schedule: Cleap.Bridge.defaultSchedule (closer: KicsLean.Linear.intervalCloser); threshold: per observation and fee slice; reading: binding; evidence by hand: [Cleap.Bridge.LetFuelCall.call5.covered, Cleap.Bridge.PairRoute.covered_of_pairing, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Bridge.LetFuelCall.call5.R, Cleap.Bridge.LetFuelCall.call5.cmpF, Cleap.Bridge.LetFuelCall.call5.natOnly, Cleap.Bridge.LetFuelCall.call5.good, Cleap.Bridge.LetFuelCall.call5.typed, Cleap.Bridge.LetFuelCall.call5.keyCons, Cleap.Bridge.LetFuelCall.call5.legal, Cleap.Bridge.LetFuelCall.call5.bbranching]; kind: a theorem about this query; counts: generated 8, reusable 2, by hand for the query 0, registration by hand 1; axioms: propext + Quot.sound
  sound: Cleap.Bridge.LetFuelCall.call5.sound; specification: the reader's term `source% Cleap.Bridge.LetFuelCall.call5` with the registered encoding; candidates: every candidate of every round, at every schedule and fee slice, under every valuation and instance it represents; reading: binding; evidence by hand: [Cleap.Bridge.LetFuelCall.call5.sound, Cleap.Bridge.PairRoute.sourceSound_of_snd, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Bridge.LetFuelCall.call5.good, Cleap.Bridge.LetFuelCall.call5.typed, Cleap.Bridge.LetFuelCall.call5.snd]; kind: a theorem about this query; counts: generated 3, reusable 2, by hand for the query 0, registration by hand 1; axioms: propext + Quot.sound
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_covered`), for every observation, not registered
  correct: correct for the reader's relation (`source% Cleap.Bridge.LetFuelCall.call5` with the registered encoding); schedule: Cleap.Bridge.defaultSchedule; assembled: Cleap.Bridge.Correct.of_claims Cleap.Bridge.LetFuelCall.call5.certified Cleap.Bridge.LetFuelCall.call5.sound Cleap.Bridge.LetFuelCall.call5.covered; axioms: propext + Quot.sound
-/
#guard_msgs in
#logic_record Cleap.Bridge.LetFuelCall.call5
/--
info: Cleap.Tests.S5Evidence.predQ: program Cleap.Tests.S5Evidence.predQ.L; typing context: generated (Cleap.Tests.S5Evidence.predQ.ctx); reading: joint (`Cleap.Tests.S5Evidence.small.L` may post an atom)
  certified: Cleap.Tests.S5Evidence.predQ.certified; scope: every witnessed entry, at every schedule, stopping mode, list of indices and fee slice; typed certification: the conjunction with typing (`Cleap.Tests.S5Evidence.predQ.typed`, generated); evidence by hand: [Cleap.Tests.S5Evidence.predQ.certified]; generated: [Cleap.Tests.S5Evidence.predQ.good, Cleap.Tests.S5Evidence.predQ.typed]; kind: an instance of the universal theorem `Cleap.Bridge.Certified.of_good_typed` at `Cleap.Tests.S5Evidence.predQ.good`, `Cleap.Tests.S5Evidence.predQ.typed`; counts: generated 2, reusable 0, by hand for the query 0, registration by hand 1; axioms: propext + Quot.sound; typed certification axioms (with `Cleap.Tests.S5Evidence.predQ.typed`): propext + Quot.sound
  covered: Cleap.Tests.S5Evidence.predQ.covered; specification: the reader's term `source% Cleap.Tests.S5Evidence.predQ` with the registered encoding; observations: every observation of the specification (a universal statement); schedule: Cleap.Bridge.defaultSchedule (closer: KicsLean.Linear.intervalCloser); threshold: per observation and fee slice; reading: joint (`Cleap.Tests.S5Evidence.small.L` may post an atom); evidence by hand: [Cleap.Tests.S5Evidence.predQ.covered, Cleap.Bridge.PairRoute.covered_of_pairing, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Tests.S5Evidence.predQ.R, Cleap.Tests.S5Evidence.predQ.cmpF, Cleap.Tests.S5Evidence.predQ.natOnly, Cleap.Tests.S5Evidence.predQ.good, Cleap.Tests.S5Evidence.predQ.typed, Cleap.Tests.S5Evidence.predQ.keyCons, Cleap.Tests.S5Evidence.predQ.legal, Cleap.Tests.S5Evidence.predQ.bbranching]; kind: a theorem about this query; counts: generated 8, reusable 2, by hand for the query 0, registration by hand 1; axioms: propext + Quot.sound
  sound: Cleap.Tests.S5Evidence.predQ.sound; specification: the reader's term `source% Cleap.Tests.S5Evidence.predQ` with the registered encoding; candidates: every candidate of every round, at every schedule and fee slice, under every valuation and instance it represents; reading: joint (`Cleap.Tests.S5Evidence.small.L` may post an atom); evidence by hand: [Cleap.Tests.S5Evidence.predQ.sound, Cleap.Bridge.PairRoute.sourceSound_of_snd, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Tests.S5Evidence.predQ.good, Cleap.Tests.S5Evidence.predQ.typed, Cleap.Tests.S5Evidence.predQ.snd]; kind: a theorem about this query; counts: generated 3, reusable 2, by hand for the query 0, registration by hand 1; axioms: propext + Quot.sound
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_covered`), for every observation, not registered
  correct: correct for the reader's relation (`source% Cleap.Tests.S5Evidence.predQ` with the registered encoding); schedule: Cleap.Bridge.defaultSchedule; assembled: Cleap.Bridge.Correct.of_claims Cleap.Tests.S5Evidence.predQ.certified Cleap.Tests.S5Evidence.predQ.sound Cleap.Tests.S5Evidence.predQ.covered; axioms: propext + Quot.sound
-/
#guard_msgs in
#logic_record Cleap.Tests.S5Evidence.predQ
/--
info: Cleap.Bridge.S5Guard.call6: program Cleap.Bridge.S5Guard.call6.L; typing context: generated (Cleap.Bridge.S5Guard.call6.ctx); reading: joint (`Cleap.Bridge.S5Guard.call6.L` may post an atom)
  certified: Cleap.Bridge.S5Guard.call6.certified; scope: every witnessed entry, at every schedule, stopping mode, list of indices and fee slice; typed certification: the conjunction with typing (`Cleap.Bridge.S5Guard.call6.typed`, generated); evidence by hand: [Cleap.Bridge.S5Guard.call6.certified]; generated: [Cleap.Bridge.S5Guard.call6.good, Cleap.Bridge.S5Guard.call6.typed]; kind: an instance of the universal theorem `Cleap.Bridge.Certified.of_good_typed` at `Cleap.Bridge.S5Guard.call6.good`, `Cleap.Bridge.S5Guard.call6.typed`; counts: generated 2, reusable 0, by hand for the query 0, registration by hand 1; axioms: propext + Quot.sound; typed certification axioms (with `Cleap.Bridge.S5Guard.call6.typed`): propext + Quot.sound
  covered: Cleap.Bridge.S5Guard.call6.covered; specification: the reader's term `source% Cleap.Bridge.S5Guard.call6` with the registered encoding; observations: every observation of the specification (a universal statement); schedule: Cleap.Bridge.defaultSchedule (closer: KicsLean.Linear.intervalCloser); threshold: per observation and fee slice; reading: joint (`Cleap.Bridge.S5Guard.call6.L` may post an atom); evidence by hand: [Cleap.Bridge.S5Guard.call6.covered, Cleap.Bridge.PairRoute.covered_of_pairing, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Bridge.S5Guard.call6.R, Cleap.Bridge.S5Guard.call6.cmpF, Cleap.Bridge.S5Guard.call6.natOnly, Cleap.Bridge.S5Guard.call6.good, Cleap.Bridge.S5Guard.call6.typed, Cleap.Bridge.S5Guard.call6.keyCons, Cleap.Bridge.S5Guard.call6.legal, Cleap.Bridge.S5Guard.call6.bbranching]; kind: a theorem about this query; counts: generated 8, reusable 2, by hand for the query 0, registration by hand 1; axioms: propext + Quot.sound
  sound: Cleap.Bridge.S5Guard.call6.sound; specification: the reader's term `source% Cleap.Bridge.S5Guard.call6` with the registered encoding; candidates: every candidate of every round, at every schedule and fee slice, under every valuation and instance it represents; reading: joint (`Cleap.Bridge.S5Guard.call6.L` may post an atom); evidence by hand: [Cleap.Bridge.S5Guard.call6.sound, Cleap.Bridge.PairRoute.sourceSound_of_snd, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Bridge.S5Guard.call6.good, Cleap.Bridge.S5Guard.call6.typed, Cleap.Bridge.S5Guard.call6.snd]; kind: a theorem about this query; counts: generated 3, reusable 2, by hand for the query 0, registration by hand 1; axioms: propext + Quot.sound
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_covered`), for every observation, not registered
  correct: correct for the reader's relation (`source% Cleap.Bridge.S5Guard.call6` with the registered encoding); schedule: Cleap.Bridge.defaultSchedule; assembled: Cleap.Bridge.Correct.of_claims Cleap.Bridge.S5Guard.call6.certified Cleap.Bridge.S5Guard.call6.sound Cleap.Bridge.S5Guard.call6.covered; axioms: propext + Quot.sound
-/
#guard_msgs in
#logic_record Cleap.Bridge.S5Guard.call6
/--
info: Cleap.Bridge.S5Guard.call6U: program Cleap.Bridge.S5Guard.call6U.L; typing context: generated (Cleap.Bridge.S5Guard.call6U.ctx); reading: joint (`Cleap.Bridge.S5Guard.call6U.L` may post an atom)
  certified: Cleap.Bridge.S5Guard.call6U.certified; scope: every witnessed entry, at every schedule, stopping mode, list of indices and fee slice; typed certification: the conjunction with typing (`Cleap.Bridge.S5Guard.call6U.typed`, generated); evidence by hand: [Cleap.Bridge.S5Guard.call6U.certified]; generated: [Cleap.Bridge.S5Guard.call6U.good, Cleap.Bridge.S5Guard.call6U.typed]; kind: an instance of the universal theorem `Cleap.Bridge.Certified.of_good_typed` at `Cleap.Bridge.S5Guard.call6U.good`, `Cleap.Bridge.S5Guard.call6U.typed`; counts: generated 2, reusable 0, by hand for the query 0, registration by hand 1; axioms: propext + Quot.sound; typed certification axioms (with `Cleap.Bridge.S5Guard.call6U.typed`): propext + Quot.sound
  covered: Cleap.Bridge.S5Guard.call6U.covered; specification: the reader's term `source% Cleap.Bridge.S5Guard.call6U` with the registered encoding; observations: every observation of the specification (a universal statement); schedule: Cleap.Bridge.defaultSchedule (closer: KicsLean.Linear.intervalCloser); threshold: per observation and fee slice; reading: joint (`Cleap.Bridge.S5Guard.call6U.L` may post an atom); evidence by hand: [Cleap.Bridge.S5Guard.call6U.covered, Cleap.Bridge.PairRoute.covered_of_pairing, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Bridge.S5Guard.call6U.R, Cleap.Bridge.S5Guard.call6U.cmpF, Cleap.Bridge.S5Guard.call6U.natOnly, Cleap.Bridge.S5Guard.call6U.good, Cleap.Bridge.S5Guard.call6U.typed, Cleap.Bridge.S5Guard.call6U.keyCons, Cleap.Bridge.S5Guard.call6U.legal, Cleap.Bridge.S5Guard.call6U.bbranching]; kind: a theorem about this query; counts: generated 8, reusable 2, by hand for the query 0, registration by hand 1; axioms: propext + Quot.sound
  sound: Cleap.Bridge.S5Guard.call6U.sound; specification: the reader's term `source% Cleap.Bridge.S5Guard.call6U` with the registered encoding; candidates: every candidate of every round, at every schedule and fee slice, under every valuation and instance it represents; reading: joint (`Cleap.Bridge.S5Guard.call6U.L` may post an atom); evidence by hand: [Cleap.Bridge.S5Guard.call6U.sound, Cleap.Bridge.PairRoute.sourceSound_of_snd, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Bridge.S5Guard.call6U.good, Cleap.Bridge.S5Guard.call6U.typed, Cleap.Bridge.S5Guard.call6U.snd]; kind: a theorem about this query; counts: generated 3, reusable 2, by hand for the query 0, registration by hand 1; axioms: propext + Quot.sound
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_covered`), for every observation, not registered
  correct: correct for the reader's relation (`source% Cleap.Bridge.S5Guard.call6U` with the registered encoding); schedule: Cleap.Bridge.defaultSchedule; assembled: Cleap.Bridge.Correct.of_claims Cleap.Bridge.S5Guard.call6U.certified Cleap.Bridge.S5Guard.call6U.sound Cleap.Bridge.S5Guard.call6U.covered; axioms: propext + Quot.sound
-/
#guard_msgs in
#logic_record Cleap.Bridge.S5Guard.call6U

/-! ## I6, J7: the shape of every generated registration, and four counts

Every registered claim of the four queries is one application of its bridge theorem, all of
whose explicit arguments are generated declarations (I6). The four counts of J7, per claim:
generated premises; reusable proved dependencies (the bridge and what the statement collects);
query lemmas by hand; registration by hand. The acceptance figure is zero for the last two. -/

/-- The bridge of each claim. -/
def bridgeOf : Lean.Name → Lean.Name
  | `certified => ``Cleap.Bridge.Certified.of_good_typed
  | `sound => ``Cleap.Bridge.PairRoute.sourceSound_of_snd
  | `covered => ``Cleap.Bridge.PairRoute.covered_of_pairing
  | _ => ``Cleap.Bridge.PairRoute.correct_of_claims

/-- The four counts of a generated claim `q.c`, checking its shape (I6) on the way. -/
def counts (q c : Lean.Name) : Lean.MetaM (Nat × Nat × Nat × Nat) := do
  let env ← Lean.getEnv
  let thm := q ++ c
  let gen := Cleap.Meta.isGeneratedDecl env
  unless gen thm do throwError "I6: `{thm}` is not generated"
  let some v := (env.find? thm).bind (·.value?) | throwError "I6: `{thm}` has no value"
  let v := v.consumeMData
  unless v.getAppFn.isConstOf (bridgeOf c) do
    throwError "I6: `{thm}` is not an application of `{bridgeOf c}`"
  let mut premises := 0
  let mut handLemmas := 0
  for a in v.getAppArgs do
    if let some n := a.getAppFn.constName? then
      if ← Lean.Meta.isProof a then
        if gen n then premises := premises + 1
        else handLemmas := handLemmas + 1
  -- Registration by hand: a registered theorem that the generator didn't emit.
  let regHand := match Cleap.Meta.findIn Cleap.Meta.capabilityExt env (q ++ c) with
    | some t => if gen t then 0 else 1
    | none => if c == `correct then 0 else 1
  return (premises, 1, handLemmas, regHand)

/--
info: [(certified, (2, (1, (0, 0)))), (sound, (3, (1, (0, 0)))), (covered, (7, (1, (0, 0)))), (correct, (3, (1, (0, 0))))]
---
info: [(certified, (2, (1, (0, 0)))), (sound, (3, (1, (0, 0)))), (covered, (7, (1, (0, 0)))), (correct, (3, (1, (0, 0))))]
---
info: [(certified, (2, (1, (0, 0)))), (sound, (3, (1, (0, 0)))), (covered, (7, (1, (0, 0)))), (correct, (3, (1, (0, 0))))]
---
info: [(certified, (2, (1, (0, 0)))), (sound, (3, (1, (0, 0)))), (covered, (7, (1, (0, 0)))), (correct, (3, (1, (0, 0))))]
-/
#guard_msgs in
run_meta do
  for q in [`Cleap.Bridge.LetFuelCall.call5, `Cleap.Bridge.S5Guard.call6,
      `Cleap.Bridge.S5Guard.call6U, `Cleap.Tests.S5Evidence.predQ] do
    let mut out : List (Lean.Name × Nat × Nat × Nat × Nat) := []
    for c in [`certified, `sound, `covered, `correct] do
      out := out ++ [(c, ← counts q c)]
    Lean.logInfo m!"{out}"

end Cleap.Bridge.PairGenReg
