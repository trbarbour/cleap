import Cleap.Meta.PairGen
import Cleap.Bridge.S5Call5
import Cleap.Bridge.S5Guard
-- These tests pin the long reports (step U1.3: the short mode is the default).
set_option cleap.messages.long true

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

`#logic_derive_claims q` (step B6; `#logic_claims` only inspects) emits `q.certified`, `q.sound`, `q.natOnly`, `q.covered` and `q.correct`, each
one application of its bridge theorem to generated arguments, and registers the three claims. The
hand registrations these replaced are removed (`S5Call5`, `S5Guard`), so no record depends on the
order of imports; the hand theorems stay as regressions. -/

/--
info: #logic_derive_claims Cleap.Bridge.LetFuelCall.call5 at Cleap.Bridge.defaultSchedule:
  Cleap.Bridge.LetFuelCall.call5.certified: added, registered as `certified`
  Cleap.Bridge.LetFuelCall.call5.sound: added, registered as `sound`
  Cleap.Bridge.LetFuelCall.call5.covered: added, registered as `covered`
  Cleap.Bridge.LetFuelCall.call5.correct: added
-/
#guard_msgs in
#logic_derive_claims Cleap.Bridge.LetFuelCall.call5
/--
info: #logic_derive_claims Cleap.Bridge.S5Guard.call6 at Cleap.Bridge.defaultSchedule:
  Cleap.Bridge.S5Guard.call6.certified: added, registered as `certified`
  Cleap.Bridge.S5Guard.call6.sound: added, registered as `sound`
  Cleap.Bridge.S5Guard.call6.covered: added, registered as `covered`
  Cleap.Bridge.S5Guard.call6.correct: added
-/
#guard_msgs in
#logic_derive_claims Cleap.Bridge.S5Guard.call6
/--
info: #logic_derive_claims Cleap.Bridge.S5Guard.call6U at Cleap.Bridge.defaultSchedule:
  Cleap.Bridge.S5Guard.call6U.certified: added, registered as `certified`
  Cleap.Bridge.S5Guard.call6U.sound: added, registered as `sound`
  Cleap.Bridge.S5Guard.call6U.covered: added, registered as `covered`
  Cleap.Bridge.S5Guard.call6U.correct: added
-/
#guard_msgs in
#logic_derive_claims Cleap.Bridge.S5Guard.call6U
/--
info: #logic_derive_claims Cleap.Tests.S5Evidence.predQ at Cleap.Bridge.defaultSchedule:
  Cleap.Tests.S5Evidence.predQ.certified: added, registered as `certified`
  Cleap.Tests.S5Evidence.predQ.sound: added, registered as `sound`
  Cleap.Tests.S5Evidence.predQ.covered: added, registered as `covered`
  Cleap.Tests.S5Evidence.predQ.correct: added
-/
#guard_msgs in
#logic_derive_claims Cleap.Tests.S5Evidence.predQ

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
info: Cleap.Bridge.LetFuelCall.call5: program Cleap.Bridge.LetFuelCall.call5.L; typing context: generated (Cleap.Bridge.LetFuelCall.call5.ctx)
  relation proved: joint (certified, covered, sound)
  classification (the reader's, of the query): binding
  certified: Cleap.Bridge.LetFuelCall.call5.certified; scope: every witnessed entry, at every schedule, stopping mode, list of indices and fee slice; typed certification: the conjunction with typing (`Cleap.Bridge.LetFuelCall.call5.typed`, generated); declaration: generated by `#logic_derive_claims`; registration: by `#logic_derive_claims`; evidence by hand: [Cleap.Bridge.LetFuelCall.call5.certified]; generated: [Cleap.Bridge.LetFuelCall.call5.good, Cleap.Bridge.LetFuelCall.call5.typed]; kind: an instance of the universal theorem `Cleap.Bridge.Certified.of_good_typed` at `Cleap.Bridge.LetFuelCall.call5.good`, `Cleap.Bridge.LetFuelCall.call5.typed`; direct premises (one application of `Cleap.Bridge.Certified.of_good_typed`): generated 2, schedule evidence 0, by hand 0; transitive: generated 2, reusable 0, by hand for the query 0; axioms: propext + Quot.sound; typed certification axioms (with `Cleap.Bridge.LetFuelCall.call5.typed`): propext + Quot.sound
  covered: Cleap.Bridge.LetFuelCall.call5.covered; specification: the reader's term `source% Cleap.Bridge.LetFuelCall.call5` with the registered encoding; observations: every observation of the specification (a universal statement); schedule: Cleap.Bridge.defaultSchedule (closer: KicsLean.Linear.intervalCloser); threshold: per observation and fee slice; it gives a witnessed label and a representing valuation, not a displayed model; declaration: generated by `#logic_derive_claims`; registration: by `#logic_derive_claims`; evidence by hand: [Cleap.Bridge.LetFuelCall.call5.covered, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Bridge.LetFuelCall.call5.R, Cleap.Bridge.LetFuelCall.call5.cmpF, Cleap.Bridge.LetFuelCall.call5.natOnly, Cleap.Bridge.LetFuelCall.call5.good, Cleap.Bridge.LetFuelCall.call5.typed, Cleap.Bridge.LetFuelCall.call5.keyCons, Cleap.Bridge.LetFuelCall.call5.legal, Cleap.Bridge.LetFuelCall.call5.bbranching]; kind: an instance of the universal theorem `Cleap.Bridge.PairRoute.covered_of_pairing_at` at `Cleap.Bridge.defaultSchedule_resource`, `Cleap.Bridge.defaultSchedule_leaf`, `Cleap.Bridge.LetFuelCall.call5.R`, `Cleap.Bridge.LetFuelCall.call5.cmpF`, `Cleap.Bridge.LetFuelCall.call5.natOnly`, `Cleap.Bridge.LetFuelCall.call5.good`, `Cleap.Bridge.LetFuelCall.call5.typed`, `Cleap.Bridge.LetFuelCall.call5.keyCons`, `Cleap.Bridge.LetFuelCall.call5.legal`, `Cleap.Bridge.LetFuelCall.call5.bbranching`; direct premises (one application of `Cleap.Bridge.PairRoute.covered_of_pairing_at`): generated 7, schedule evidence 2, by hand 0; transitive: generated 8, reusable 1, by hand for the query 0 (estimated where no `@[logic_evidence]` states it); axioms: propext + Quot.sound
  sound: Cleap.Bridge.LetFuelCall.call5.sound; specification: the reader's term `source% Cleap.Bridge.LetFuelCall.call5` with the registered encoding; candidates: every candidate of every round, at every schedule and fee slice, under every valuation and instance it represents; declaration: generated by `#logic_derive_claims`; registration: by `#logic_derive_claims`; evidence by hand: [Cleap.Bridge.LetFuelCall.call5.sound, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Bridge.LetFuelCall.call5.good, Cleap.Bridge.LetFuelCall.call5.typed, Cleap.Bridge.LetFuelCall.call5.snd]; kind: an instance of the universal theorem `Cleap.Bridge.PairRoute.sourceSound_of_snd` at `Cleap.Bridge.LetFuelCall.call5.good`, `Cleap.Bridge.LetFuelCall.call5.typed`, `Cleap.Bridge.LetFuelCall.call5.snd`; direct premises (one application of `Cleap.Bridge.PairRoute.sourceSound_of_snd`): generated 3, schedule evidence 0, by hand 0; transitive: generated 3, reusable 1, by hand for the query 0 (estimated where no `@[logic_evidence]` states it); axioms: propext + Quot.sound
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_covered`), for every observation, not registered
  correct: correct for the reader's relation (`source% Cleap.Bridge.LetFuelCall.call5` with the registered encoding); schedule: Cleap.Bridge.defaultSchedule; assembled: Cleap.Bridge.Correct.of_claims Cleap.Bridge.LetFuelCall.call5.certified Cleap.Bridge.LetFuelCall.call5.sound Cleap.Bridge.LetFuelCall.call5.covered; axioms: propext + Quot.sound
-/
#guard_msgs in
#logic_record Cleap.Bridge.LetFuelCall.call5
/--
info: Cleap.Tests.S5Evidence.predQ: program Cleap.Tests.S5Evidence.predQ.L; typing context: generated (Cleap.Tests.S5Evidence.predQ.ctx)
  relation proved: joint (certified, covered, sound)
  classification (the reader's, of the query): joint (`Cleap.Tests.S5Evidence.small.L` may post an atom)
  certified: Cleap.Tests.S5Evidence.predQ.certified; scope: every witnessed entry, at every schedule, stopping mode, list of indices and fee slice; typed certification: the conjunction with typing (`Cleap.Tests.S5Evidence.predQ.typed`, generated); declaration: generated by `#logic_derive_claims`; registration: by `#logic_derive_claims`; evidence by hand: [Cleap.Tests.S5Evidence.predQ.certified]; generated: [Cleap.Tests.S5Evidence.predQ.good, Cleap.Tests.S5Evidence.predQ.typed]; kind: an instance of the universal theorem `Cleap.Bridge.Certified.of_good_typed` at `Cleap.Tests.S5Evidence.predQ.good`, `Cleap.Tests.S5Evidence.predQ.typed`; direct premises (one application of `Cleap.Bridge.Certified.of_good_typed`): generated 2, schedule evidence 0, by hand 0; transitive: generated 2, reusable 0, by hand for the query 0; axioms: propext + Quot.sound; typed certification axioms (with `Cleap.Tests.S5Evidence.predQ.typed`): propext + Quot.sound
  covered: Cleap.Tests.S5Evidence.predQ.covered; specification: the reader's term `source% Cleap.Tests.S5Evidence.predQ` with the registered encoding; observations: every observation of the specification (a universal statement); schedule: Cleap.Bridge.defaultSchedule (closer: KicsLean.Linear.intervalCloser); threshold: per observation and fee slice; it gives a witnessed label and a representing valuation, not a displayed model; declaration: generated by `#logic_derive_claims`; registration: by `#logic_derive_claims`; evidence by hand: [Cleap.Tests.S5Evidence.predQ.covered, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Tests.S5Evidence.predQ.R, Cleap.Tests.S5Evidence.predQ.cmpF, Cleap.Tests.S5Evidence.predQ.natOnly, Cleap.Tests.S5Evidence.predQ.good, Cleap.Tests.S5Evidence.predQ.typed, Cleap.Tests.S5Evidence.predQ.keyCons, Cleap.Tests.S5Evidence.predQ.legal, Cleap.Tests.S5Evidence.predQ.bbranching]; kind: an instance of the universal theorem `Cleap.Bridge.PairRoute.covered_of_pairing_at` at `Cleap.Bridge.defaultSchedule_resource`, `Cleap.Bridge.defaultSchedule_leaf`, `Cleap.Tests.S5Evidence.predQ.R`, `Cleap.Tests.S5Evidence.predQ.cmpF`, `Cleap.Tests.S5Evidence.predQ.natOnly`, `Cleap.Tests.S5Evidence.predQ.good`, `Cleap.Tests.S5Evidence.predQ.typed`, `Cleap.Tests.S5Evidence.predQ.keyCons`, `Cleap.Tests.S5Evidence.predQ.legal`, `Cleap.Tests.S5Evidence.predQ.bbranching`; direct premises (one application of `Cleap.Bridge.PairRoute.covered_of_pairing_at`): generated 7, schedule evidence 2, by hand 0; transitive: generated 8, reusable 1, by hand for the query 0 (estimated where no `@[logic_evidence]` states it); axioms: propext + Quot.sound
  sound: Cleap.Tests.S5Evidence.predQ.sound; specification: the reader's term `source% Cleap.Tests.S5Evidence.predQ` with the registered encoding; candidates: every candidate of every round, at every schedule and fee slice, under every valuation and instance it represents; declaration: generated by `#logic_derive_claims`; registration: by `#logic_derive_claims`; evidence by hand: [Cleap.Tests.S5Evidence.predQ.sound, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Tests.S5Evidence.predQ.good, Cleap.Tests.S5Evidence.predQ.typed, Cleap.Tests.S5Evidence.predQ.snd]; kind: an instance of the universal theorem `Cleap.Bridge.PairRoute.sourceSound_of_snd` at `Cleap.Tests.S5Evidence.predQ.good`, `Cleap.Tests.S5Evidence.predQ.typed`, `Cleap.Tests.S5Evidence.predQ.snd`; direct premises (one application of `Cleap.Bridge.PairRoute.sourceSound_of_snd`): generated 3, schedule evidence 0, by hand 0; transitive: generated 3, reusable 1, by hand for the query 0 (estimated where no `@[logic_evidence]` states it); axioms: propext + Quot.sound
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_covered`), for every observation, not registered
  correct: correct for the reader's relation (`source% Cleap.Tests.S5Evidence.predQ` with the registered encoding); schedule: Cleap.Bridge.defaultSchedule; assembled: Cleap.Bridge.Correct.of_claims Cleap.Tests.S5Evidence.predQ.certified Cleap.Tests.S5Evidence.predQ.sound Cleap.Tests.S5Evidence.predQ.covered; axioms: propext + Quot.sound
-/
#guard_msgs in
#logic_record Cleap.Tests.S5Evidence.predQ
/--
info: Cleap.Bridge.S5Guard.call6: program Cleap.Bridge.S5Guard.call6.L; typing context: generated (Cleap.Bridge.S5Guard.call6.ctx)
  relation proved: joint (certified, covered, sound)
  classification (the reader's, of the query): joint (`Cleap.Bridge.S5Guard.call6.L` may post an atom)
  certified: Cleap.Bridge.S5Guard.call6.certified; scope: every witnessed entry, at every schedule, stopping mode, list of indices and fee slice; typed certification: the conjunction with typing (`Cleap.Bridge.S5Guard.call6.typed`, generated); declaration: generated by `#logic_derive_claims`; registration: by `#logic_derive_claims`; evidence by hand: [Cleap.Bridge.S5Guard.call6.certified]; generated: [Cleap.Bridge.S5Guard.call6.good, Cleap.Bridge.S5Guard.call6.typed]; kind: an instance of the universal theorem `Cleap.Bridge.Certified.of_good_typed` at `Cleap.Bridge.S5Guard.call6.good`, `Cleap.Bridge.S5Guard.call6.typed`; direct premises (one application of `Cleap.Bridge.Certified.of_good_typed`): generated 2, schedule evidence 0, by hand 0; transitive: generated 2, reusable 0, by hand for the query 0; axioms: propext + Quot.sound; typed certification axioms (with `Cleap.Bridge.S5Guard.call6.typed`): propext + Quot.sound
  covered: Cleap.Bridge.S5Guard.call6.covered; specification: the reader's term `source% Cleap.Bridge.S5Guard.call6` with the registered encoding; observations: every observation of the specification (a universal statement); schedule: Cleap.Bridge.defaultSchedule (closer: KicsLean.Linear.intervalCloser); threshold: per observation and fee slice; it gives a witnessed label and a representing valuation, not a displayed model; declaration: generated by `#logic_derive_claims`; registration: by `#logic_derive_claims`; evidence by hand: [Cleap.Bridge.S5Guard.call6.covered, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Bridge.S5Guard.call6.R, Cleap.Bridge.S5Guard.call6.cmpF, Cleap.Bridge.S5Guard.call6.natOnly, Cleap.Bridge.S5Guard.call6.good, Cleap.Bridge.S5Guard.call6.typed, Cleap.Bridge.S5Guard.call6.keyCons, Cleap.Bridge.S5Guard.call6.legal, Cleap.Bridge.S5Guard.call6.bbranching]; kind: an instance of the universal theorem `Cleap.Bridge.PairRoute.covered_of_pairing_at` at `Cleap.Bridge.defaultSchedule_resource`, `Cleap.Bridge.defaultSchedule_leaf`, `Cleap.Bridge.S5Guard.call6.R`, `Cleap.Bridge.S5Guard.call6.cmpF`, `Cleap.Bridge.S5Guard.call6.natOnly`, `Cleap.Bridge.S5Guard.call6.good`, `Cleap.Bridge.S5Guard.call6.typed`, `Cleap.Bridge.S5Guard.call6.keyCons`, `Cleap.Bridge.S5Guard.call6.legal`, `Cleap.Bridge.S5Guard.call6.bbranching`; direct premises (one application of `Cleap.Bridge.PairRoute.covered_of_pairing_at`): generated 7, schedule evidence 2, by hand 0; transitive: generated 8, reusable 1, by hand for the query 0 (estimated where no `@[logic_evidence]` states it); axioms: propext + Quot.sound
  sound: Cleap.Bridge.S5Guard.call6.sound; specification: the reader's term `source% Cleap.Bridge.S5Guard.call6` with the registered encoding; candidates: every candidate of every round, at every schedule and fee slice, under every valuation and instance it represents; declaration: generated by `#logic_derive_claims`; registration: by `#logic_derive_claims`; evidence by hand: [Cleap.Bridge.S5Guard.call6.sound, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Bridge.S5Guard.call6.good, Cleap.Bridge.S5Guard.call6.typed, Cleap.Bridge.S5Guard.call6.snd]; kind: an instance of the universal theorem `Cleap.Bridge.PairRoute.sourceSound_of_snd` at `Cleap.Bridge.S5Guard.call6.good`, `Cleap.Bridge.S5Guard.call6.typed`, `Cleap.Bridge.S5Guard.call6.snd`; direct premises (one application of `Cleap.Bridge.PairRoute.sourceSound_of_snd`): generated 3, schedule evidence 0, by hand 0; transitive: generated 3, reusable 1, by hand for the query 0 (estimated where no `@[logic_evidence]` states it); axioms: propext + Quot.sound
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_covered`), for every observation, not registered
  correct: correct for the reader's relation (`source% Cleap.Bridge.S5Guard.call6` with the registered encoding); schedule: Cleap.Bridge.defaultSchedule; assembled: Cleap.Bridge.Correct.of_claims Cleap.Bridge.S5Guard.call6.certified Cleap.Bridge.S5Guard.call6.sound Cleap.Bridge.S5Guard.call6.covered; axioms: propext + Quot.sound
-/
#guard_msgs in
#logic_record Cleap.Bridge.S5Guard.call6
/--
info: Cleap.Bridge.S5Guard.call6U: program Cleap.Bridge.S5Guard.call6U.L; typing context: generated (Cleap.Bridge.S5Guard.call6U.ctx)
  relation proved: joint (certified, covered, sound)
  classification (the reader's, of the query): joint (`Cleap.Bridge.S5Guard.call6U.L` may post an atom)
  certified: Cleap.Bridge.S5Guard.call6U.certified; scope: every witnessed entry, at every schedule, stopping mode, list of indices and fee slice; typed certification: the conjunction with typing (`Cleap.Bridge.S5Guard.call6U.typed`, generated); declaration: generated by `#logic_derive_claims`; registration: by `#logic_derive_claims`; evidence by hand: [Cleap.Bridge.S5Guard.call6U.certified]; generated: [Cleap.Bridge.S5Guard.call6U.good, Cleap.Bridge.S5Guard.call6U.typed]; kind: an instance of the universal theorem `Cleap.Bridge.Certified.of_good_typed` at `Cleap.Bridge.S5Guard.call6U.good`, `Cleap.Bridge.S5Guard.call6U.typed`; direct premises (one application of `Cleap.Bridge.Certified.of_good_typed`): generated 2, schedule evidence 0, by hand 0; transitive: generated 2, reusable 0, by hand for the query 0; axioms: propext + Quot.sound; typed certification axioms (with `Cleap.Bridge.S5Guard.call6U.typed`): propext + Quot.sound
  covered: Cleap.Bridge.S5Guard.call6U.covered; specification: the reader's term `source% Cleap.Bridge.S5Guard.call6U` with the registered encoding; observations: every observation of the specification (a universal statement); schedule: Cleap.Bridge.defaultSchedule (closer: KicsLean.Linear.intervalCloser); threshold: per observation and fee slice; it gives a witnessed label and a representing valuation, not a displayed model; declaration: generated by `#logic_derive_claims`; registration: by `#logic_derive_claims`; evidence by hand: [Cleap.Bridge.S5Guard.call6U.covered, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Bridge.S5Guard.call6U.R, Cleap.Bridge.S5Guard.call6U.cmpF, Cleap.Bridge.S5Guard.call6U.natOnly, Cleap.Bridge.S5Guard.call6U.good, Cleap.Bridge.S5Guard.call6U.typed, Cleap.Bridge.S5Guard.call6U.keyCons, Cleap.Bridge.S5Guard.call6U.legal, Cleap.Bridge.S5Guard.call6U.bbranching]; kind: an instance of the universal theorem `Cleap.Bridge.PairRoute.covered_of_pairing_at` at `Cleap.Bridge.defaultSchedule_resource`, `Cleap.Bridge.defaultSchedule_leaf`, `Cleap.Bridge.S5Guard.call6U.R`, `Cleap.Bridge.S5Guard.call6U.cmpF`, `Cleap.Bridge.S5Guard.call6U.natOnly`, `Cleap.Bridge.S5Guard.call6U.good`, `Cleap.Bridge.S5Guard.call6U.typed`, `Cleap.Bridge.S5Guard.call6U.keyCons`, `Cleap.Bridge.S5Guard.call6U.legal`, `Cleap.Bridge.S5Guard.call6U.bbranching`; direct premises (one application of `Cleap.Bridge.PairRoute.covered_of_pairing_at`): generated 7, schedule evidence 2, by hand 0; transitive: generated 8, reusable 1, by hand for the query 0 (estimated where no `@[logic_evidence]` states it); axioms: propext + Quot.sound
  sound: Cleap.Bridge.S5Guard.call6U.sound; specification: the reader's term `source% Cleap.Bridge.S5Guard.call6U` with the registered encoding; candidates: every candidate of every round, at every schedule and fee slice, under every valuation and instance it represents; declaration: generated by `#logic_derive_claims`; registration: by `#logic_derive_claims`; evidence by hand: [Cleap.Bridge.S5Guard.call6U.sound, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Bridge.S5Guard.call6U.good, Cleap.Bridge.S5Guard.call6U.typed, Cleap.Bridge.S5Guard.call6U.snd]; kind: an instance of the universal theorem `Cleap.Bridge.PairRoute.sourceSound_of_snd` at `Cleap.Bridge.S5Guard.call6U.good`, `Cleap.Bridge.S5Guard.call6U.typed`, `Cleap.Bridge.S5Guard.call6U.snd`; direct premises (one application of `Cleap.Bridge.PairRoute.sourceSound_of_snd`): generated 3, schedule evidence 0, by hand 0; transitive: generated 3, reusable 1, by hand for the query 0 (estimated where no `@[logic_evidence]` states it); axioms: propext + Quot.sound
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_covered`), for every observation, not registered
  correct: correct for the reader's relation (`source% Cleap.Bridge.S5Guard.call6U` with the registered encoding); schedule: Cleap.Bridge.defaultSchedule; assembled: Cleap.Bridge.Correct.of_claims Cleap.Bridge.S5Guard.call6U.certified Cleap.Bridge.S5Guard.call6U.sound Cleap.Bridge.S5Guard.call6U.covered; axioms: propext + Quot.sound
-/
#guard_msgs in
#logic_record Cleap.Bridge.S5Guard.call6U

/-! ## I6, J7: the shape of every generated registration, and its counts

Every registered claim of the four queries is one application of its bridge theorem, all of
whose explicit arguments are generated declarations or evidence registered with the schedule (I6).
The counts read the registration that survives in its slot and its recorded origin, by the record's
own rule (`Cleap.Meta.claimMeasure`, Y8 of doc/TASK-B6.md): generated premises, schedule evidence,
premises by hand, and whether the registration was by hand. The acceptance figure is zero for the
last two. -/

/-- The bridge of each claim. -/
def bridgeOf : Lean.Name → Lean.Name
  | `certified => ``Cleap.Bridge.Certified.of_good_typed
  | `sound => ``Cleap.Bridge.PairRoute.sourceSound_of_snd
  | `covered => ``Cleap.Bridge.PairRoute.covered_of_pairing_at
  | _ => ``Cleap.Bridge.Correct.of_claims

/-- The slot of each claim at the default schedule; `q.correct` has none. -/
def slotOf (q : Lean.Name) : Lean.Name → Option Lean.Name
  | `certified => some (Cleap.Meta.Capability.certified.key q)
  | `sound => some (Cleap.Meta.soundKey q false)
  | `covered => some (Cleap.Meta.coveredKey q false 0 ``Cleap.Bridge.defaultSchedule)
  | _ => none

/-- The counts of a generated claim `q.c`, checking its shape (I6) on the way. -/
def counts (q c : Lean.Name) : Lean.MetaM (Nat × Nat × Nat × Bool) := do
  let (thm, d?, regHand) ← Cleap.Meta.claimMeasure (slotOf q c) (q ++ c)
  unless Cleap.Meta.isGeneratedDecl (← Lean.getEnv) thm do throwError "I6: `{thm}` is not generated"
  let some d := d? | throwError "I6: `{thm}` is not one application of a theorem"
  unless d.bridge == bridgeOf c do throwError "I6: `{thm}` is not an application of `{bridgeOf c}`"
  return (d.generated, d.schedule, d.byHand, regHand)

/--
info: [(certified, (2, (0, (0, false)))),
 (sound, (3, (0, (0, false)))),
 (covered, (7, (2, (0, false)))),
 (correct, (3, (0, (0, false))))]
---
info: [(certified, (2, (0, (0, false)))),
 (sound, (3, (0, (0, false)))),
 (covered, (7, (2, (0, false)))),
 (correct, (3, (0, (0, false))))]
---
info: [(certified, (2, (0, (0, false)))),
 (sound, (3, (0, (0, false)))),
 (covered, (7, (2, (0, false)))),
 (correct, (3, (0, (0, false))))]
---
info: [(certified, (2, (0, (0, false)))),
 (sound, (3, (0, (0, false)))),
 (covered, (7, (2, (0, false)))),
 (correct, (3, (0, (0, false))))]
-/
#guard_msgs in
run_meta do
  for q in [`Cleap.Bridge.LetFuelCall.call5, `Cleap.Bridge.S5Guard.call6,
      `Cleap.Bridge.S5Guard.call6U, `Cleap.Tests.S5Evidence.predQ] do
    let mut out : List (Lean.Name × Nat × Nat × Nat × Bool) := []
    for c in [`certified, `sound, `covered, `correct] do
      out := out ++ [(c, ← counts q c)]
    Lean.logInfo m!"{out}"

end Cleap.Bridge.PairGenReg
