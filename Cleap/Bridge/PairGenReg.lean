import Cleap.Meta.PairGen
import Cleap.Bridge.S5Call5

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
info: Cleap.Bridge.S5Guard.call6.cmpF: 34 rule applications: Cleap.Bridge.S5Guard.CmpF.choice ×1, Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×6, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.S5Guard.CmpF.atom ×1, Cleap.Bridge.PairLetF.CmpF.letF ×1, Cleap.Bridge.PairRec.CmpF.recNat ×2, Cleap.Bridge.PairComplete.Cmp.var ×6, Cleap.Bridge.PairRecGen.CmpF.succ ×2, Cleap.Bridge.PairComplete.Supp.succ ×3, KicsLean.N.L.Approx.succ ×4, Cleap.Bridge.PairRec.Supp.recL ×1, Cleap.Bridge.PairLetF.LetCmp.of_mono ×1, Cleap.Bridge.PairGenRules.recL_mono_all ×2, Cleap.Bridge.PairComplete.Cmp.nzero ×1
Cleap.Bridge.S5Guard.call6.snd: 18 rule applications: Cleap.Bridge.PairSound.Snd.choice ×1, Cleap.Bridge.PairSound.Snd.let_ ×2, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.atom ×1, Cleap.Bridge.PairSound.OpsRel.cons ×1, Cleap.Bridge.PairSound.OpsRel.nil ×1, Cleap.Bridge.PairRec.Snd.recNat ×2, Cleap.Bridge.PairSound.Snd.var ×6, Cleap.Bridge.PairSound.Snd.succ ×2, Cleap.Bridge.PairSound.Snd.nzero ×1
reference forms: [Cleap.Tests.Constraints.add.toRef_rec]
-/
#guard_msgs in
#logic_pairing Cleap.Bridge.S5Guard.call6
/--
info: Cleap.Bridge.S5Guard.call6U.cmpF: 34 rule applications: Cleap.Bridge.S5Guard.CmpF.choice ×1, Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×6, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.S5Guard.CmpF.atom ×1, Cleap.Bridge.PairLetF.CmpF.letF ×1, Cleap.Bridge.PairRec.CmpF.recNat ×2, Cleap.Bridge.PairComplete.Cmp.var ×6, Cleap.Bridge.PairRecGen.CmpF.succ ×2, Cleap.Bridge.PairComplete.Supp.succ ×3, KicsLean.N.L.Approx.succ ×4, Cleap.Bridge.PairRec.Supp.recL ×1, Cleap.Bridge.PairLetF.LetCmp.of_mono ×1, Cleap.Bridge.PairGenRules.recL_mono_all ×2, Cleap.Bridge.PairComplete.Cmp.nzero ×1
Cleap.Bridge.S5Guard.call6U.snd: 18 rule applications: Cleap.Bridge.PairSound.Snd.choice ×1, Cleap.Bridge.PairSound.Snd.let_ ×2, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.atom ×1, Cleap.Bridge.PairSound.OpsRel.cons ×1, Cleap.Bridge.PairSound.OpsRel.nil ×1, Cleap.Bridge.PairRec.Snd.recNat ×2, Cleap.Bridge.PairSound.Snd.var ×6, Cleap.Bridge.PairSound.Snd.succ ×2, Cleap.Bridge.PairSound.Snd.nzero ×1
reference forms: [Cleap.Tests.Constraints.add.toRef_rec]
-/
#guard_msgs in
#logic_pairing Cleap.Bridge.S5Guard.call6U
/--
info: Cleap.Tests.S5Evidence.predQ.cmpF: 11 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×2, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.PairGenRules.Cmp.caseC ×1, Cleap.Bridge.PairComplete.Cmp.var ×2, Cleap.Bridge.PairComplete.Cmp.nzero ×1, Cleap.Bridge.S5Guard.Cmp.letVar ×1, Cleap.Bridge.PairComplete.Cmp.atom ×1
Cleap.Tests.S5Evidence.predQ.snd: 11 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×2, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.case ×1, Cleap.Bridge.PairSound.Snd.var ×3, Cleap.Bridge.PairSound.Snd.nzero ×1, Cleap.Bridge.PairSound.Snd.atom ×1, Cleap.Bridge.PairSound.OpsRel.cons ×1, Cleap.Bridge.PairSound.OpsRel.nil ×1
reference forms: [Cleap.Tests.S5Evidence.predQ.M1.toRef_case]
-/
#guard_msgs in
#logic_pairing Cleap.Tests.S5Evidence.predQ

/-! ## G4: coverage from generated evidence only -/

/-- **G4, `call5`.** One application of `covered_of_cmpF`, every argument generated. -/
@[logic_capability Cleap.Bridge.LetFuelCall.call5 covered replaces Cleap.Bridge.S5Call5.call5_covered]
theorem call5_covered_gen : type_of% @Cleap.Bridge.S5Call5.call5_covered :=
  Cleap.Bridge.S5Guard.covered_of_cmpF Cleap.Bridge.LetFuelCall.call5.R Cleap.Bridge.LetFuelCall.call5.cmpF
    Cleap.Bridge.LetFuelCall.call5.natOnly Cleap.Bridge.LetFuelCall.call5.good
    Cleap.Bridge.LetFuelCall.call5.typed Cleap.Bridge.LetFuelCall.call5.keyCons
    Cleap.Bridge.LetFuelCall.call5.legal Cleap.Bridge.LetFuelCall.call5.bbranching

/-- **G4, `call6`.** -/
@[logic_capability Cleap.Bridge.S5Guard.call6 covered replaces Cleap.Bridge.S5Guard.call6_covered]
theorem call6_covered_gen : type_of% @Cleap.Bridge.S5Guard.call6_covered :=
  Cleap.Bridge.S5Guard.covered_of_cmpF Cleap.Bridge.S5Guard.call6.R Cleap.Bridge.S5Guard.call6.cmpF
    Cleap.Bridge.S5Guard.call6.natOnly Cleap.Bridge.S5Guard.call6.good
    Cleap.Bridge.S5Guard.call6.typed Cleap.Bridge.S5Guard.call6.keyCons
    Cleap.Bridge.S5Guard.call6.legal Cleap.Bridge.S5Guard.call6.bbranching

/-- **G4, `call6U`.** -/
@[logic_capability Cleap.Bridge.S5Guard.call6U covered]
theorem call6U_covered_gen : type_of% @Cleap.Bridge.S5Guard.call6U_covered :=
  Cleap.Bridge.S5Guard.covered_of_cmpF Cleap.Bridge.S5Guard.call6U.R Cleap.Bridge.S5Guard.call6U.cmpF
    Cleap.Bridge.S5Guard.call6U.natOnly Cleap.Bridge.S5Guard.call6U.good
    Cleap.Bridge.S5Guard.call6U.typed Cleap.Bridge.S5Guard.call6U.keyCons
    Cleap.Bridge.S5Guard.call6U.legal Cleap.Bridge.S5Guard.call6U.bbranching

/-- **G4, `predQ`.** -/
@[logic_capability Cleap.Tests.S5Evidence.predQ covered replaces Cleap.Bridge.S5Guard.predQ_covered]
theorem predQ_covered_gen : type_of% @Cleap.Bridge.S5Guard.predQ_covered :=
  Cleap.Bridge.S5Guard.covered_of_cmpF Cleap.Tests.S5Evidence.predQ.R Cleap.Tests.S5Evidence.predQ.cmpF
    Cleap.Tests.S5Evidence.predQ.natOnly Cleap.Tests.S5Evidence.predQ.good
    Cleap.Tests.S5Evidence.predQ.typed Cleap.Tests.S5Evidence.predQ.keyCons
    Cleap.Tests.S5Evidence.predQ.legal Cleap.Tests.S5Evidence.predQ.bbranching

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
  certified: Cleap.Bridge.S5Call5.call5_certified; scope: every witnessed entry, at every schedule, stopping mode, list of indices and fee slice; typed certification: the conjunction with typing (`Cleap.Bridge.LetFuelCall.call5.typed`, generated); evidence by hand: [Cleap.Bridge.S5Call5.call5_certified]; generated: [Cleap.Bridge.LetFuelCall.call5.good, Cleap.Bridge.LetFuelCall.call5.typed]; kind: an instance of the universal theorem `Cleap.Bridge.Certified.of_good_typed` at `Cleap.Bridge.LetFuelCall.call5.good`, `Cleap.Bridge.LetFuelCall.call5.typed`; counts: generated 2, reusable 0, by hand for the query 0, registration by hand 1; axioms: propext + Quot.sound; typed certification axioms (with `Cleap.Bridge.LetFuelCall.call5.typed`): propext + Quot.sound
  covered: Cleap.Bridge.PairGenReg.call5_covered_gen; specification: the reader's term `source% Cleap.Bridge.LetFuelCall.call5` with the registered encoding; observations: every observation of the specification (a universal statement); schedule: Cleap.Bridge.defaultSchedule (closer: KicsLean.Linear.intervalCloser); threshold: per observation and fee slice; reading: binding; evidence by hand: [Cleap.Bridge.PairGenReg.call5_covered_gen, Cleap.Bridge.S5Guard.covered_of_cmpF, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Bridge.LetFuelCall.call5.R, Cleap.Bridge.LetFuelCall.call5.cmpF, Cleap.Bridge.LetFuelCall.call5.natOnly, Cleap.Bridge.LetFuelCall.call5.good, Cleap.Bridge.LetFuelCall.call5.typed, Cleap.Bridge.LetFuelCall.call5.keyCons, Cleap.Bridge.LetFuelCall.call5.legal, Cleap.Bridge.LetFuelCall.call5.bbranching]; kind: a theorem about this query; counts: generated 8, reusable 2, by hand for the query 0, registration by hand 1; axioms: propext + Quot.sound
  sound: not registered
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_covered`), for every observation, not registered
-/
#guard_msgs in
#logic_record Cleap.Bridge.LetFuelCall.call5
/--
info: Cleap.Tests.S5Evidence.predQ: program Cleap.Tests.S5Evidence.predQ.L; typing context: generated (Cleap.Tests.S5Evidence.predQ.ctx); reading: joint (`Cleap.Tests.S5Evidence.small.L` may post an atom)
  certified: not registered
  covered: Cleap.Bridge.PairGenReg.predQ_covered_gen; specification: the reader's term `source% Cleap.Tests.S5Evidence.predQ` with the registered encoding; observations: every observation of the specification (a universal statement); schedule: Cleap.Bridge.defaultSchedule (closer: KicsLean.Linear.intervalCloser); threshold: per observation and fee slice; reading: joint (`Cleap.Tests.S5Evidence.small.L` may post an atom); evidence by hand: [Cleap.Bridge.PairGenReg.predQ_covered_gen, Cleap.Bridge.S5Guard.covered_of_cmpF, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Tests.S5Evidence.predQ.R, Cleap.Tests.S5Evidence.predQ.cmpF, Cleap.Tests.S5Evidence.predQ.natOnly, Cleap.Tests.S5Evidence.predQ.good, Cleap.Tests.S5Evidence.predQ.typed, Cleap.Tests.S5Evidence.predQ.keyCons, Cleap.Tests.S5Evidence.predQ.legal, Cleap.Tests.S5Evidence.predQ.bbranching]; kind: a theorem about this query; counts: generated 8, reusable 2, by hand for the query 0, registration by hand 1; axioms: propext + Quot.sound
  sound: not registered
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_covered`), for every observation, not registered
-/
#guard_msgs in
#logic_record Cleap.Tests.S5Evidence.predQ
/--
info: Cleap.Bridge.S5Guard.call6: program Cleap.Bridge.S5Guard.call6.L; typing context: generated (Cleap.Bridge.S5Guard.call6.ctx); reading: joint (`Cleap.Bridge.S5Guard.call6.L` may post an atom)
  certified: not registered
  covered: Cleap.Bridge.PairGenReg.call6_covered_gen; specification: the reader's term `source% Cleap.Bridge.S5Guard.call6` with the registered encoding; observations: every observation of the specification (a universal statement); schedule: Cleap.Bridge.defaultSchedule (closer: KicsLean.Linear.intervalCloser); threshold: per observation and fee slice; reading: joint (`Cleap.Bridge.S5Guard.call6.L` may post an atom); evidence by hand: [Cleap.Bridge.PairGenReg.call6_covered_gen, Cleap.Bridge.S5Guard.covered_of_cmpF, Cleap.Bridge.instFaithfulNNat, Cleap.Bridge.PairCompleteF.answersA_completeF, Cleap.Bridge.T6Run.enc_ofVal]; generated: [Cleap.Bridge.S5Guard.call6.R, Cleap.Bridge.S5Guard.call6.cmpF, Cleap.Bridge.S5Guard.call6.natOnly, Cleap.Bridge.S5Guard.call6.good, Cleap.Bridge.S5Guard.call6.typed, Cleap.Bridge.S5Guard.call6.keyCons, Cleap.Bridge.S5Guard.call6.legal, Cleap.Bridge.S5Guard.call6.bbranching, Cleap.Tests.N.L.instLegalProbe, Cleap.Tests.N.L.instLawfulBProbe]; kind: a theorem about this query; counts: generated 10, reusable 4, by hand for the query 0, registration by hand 1; axioms: propext + Quot.sound
  sound: not registered
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_covered`), for every observation, not registered
-/
#guard_msgs in
#logic_record Cleap.Bridge.S5Guard.call6
/--
info: Cleap.Bridge.S5Guard.call6U: program Cleap.Bridge.S5Guard.call6U.L; typing context: generated (Cleap.Bridge.S5Guard.call6U.ctx); reading: joint (`Cleap.Bridge.S5Guard.call6U.L` may post an atom)
  certified: not registered
  covered: Cleap.Bridge.PairGenReg.call6U_covered_gen; specification: the reader's term `source% Cleap.Bridge.S5Guard.call6U` with the registered encoding; observations: every observation of the specification (a universal statement); schedule: Cleap.Bridge.defaultSchedule (closer: KicsLean.Linear.intervalCloser); threshold: per observation and fee slice; reading: joint (`Cleap.Bridge.S5Guard.call6U.L` may post an atom); evidence by hand: [Cleap.Bridge.PairGenReg.call6U_covered_gen, Cleap.Bridge.S5Guard.covered_of_cmpF, Cleap.Bridge.instFaithfulNNat, Cleap.Bridge.PairCompleteF.answersA_completeF, Cleap.Bridge.T6Run.enc_ofVal]; generated: [Cleap.Bridge.S5Guard.call6U.R, Cleap.Bridge.S5Guard.call6U.cmpF, Cleap.Bridge.S5Guard.call6U.natOnly, Cleap.Bridge.S5Guard.call6U.good, Cleap.Bridge.S5Guard.call6U.typed, Cleap.Bridge.S5Guard.call6U.keyCons, Cleap.Bridge.S5Guard.call6U.legal, Cleap.Bridge.S5Guard.call6U.bbranching, Cleap.Tests.N.L.instLegalProbe, Cleap.Tests.N.L.instLawfulBProbe]; kind: a theorem about this query; counts: generated 10, reusable 4, by hand for the query 0, registration by hand 1; axioms: propext + Quot.sound
  sound: not registered
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_covered`), for every observation, not registered
-/
#guard_msgs in
#logic_record Cleap.Bridge.S5Guard.call6U

/-! ## C6: the hand evidence of a generated route is the route theorem and two generic lemmas

The record's by-hand list is not empty (C6's letter): the route theorem itself, the universal
`covered_of_cmpF` and the encoding's `instFaithfulNNat` stay. Every query-specific argument is
generated. For `call6`/`call6U` the list also names two generic lemmas their reading passes
through. The guard fails if a query-specific hand lemma comes back. -/

run_meta do
  let env ← Lean.getEnv
  let generic : List Lean.Name := [``Cleap.Bridge.S5Guard.covered_of_cmpF,
    ``Cleap.Bridge.instFaithfulNNat, ``Cleap.Bridge.PairCompleteF.answersA_completeF,
    ``Cleap.Bridge.T6Run.enc_ofVal]
  for (q, route) in [(`Cleap.Bridge.LetFuelCall.call5, ``call5_covered_gen),
      (`Cleap.Tests.S5Evidence.predQ, ``predQ_covered_gen),
      (`Cleap.Bridge.S5Guard.call6, ``call6_covered_gen),
      (`Cleap.Bridge.S5Guard.call6U, ``call6U_covered_gen)] do
    let some ci := Cleap.Meta.findIn Cleap.Meta.claimExt env (Cleap.Meta.Capability.covered.key q)
      | throwError "C6: no coverage claim for {q}"
    for h in ci.byHand do
      unless h == route || generic.contains h do
        throwError "C6: {q}'s coverage has query-specific hand evidence {h}"

end Cleap.Bridge.PairGenReg
