import Cleap.Bridge.ClaimsTests
import Cleap.Bridge.S5Call5
import Cleap.Bridge.AtomPairedGen

/-!
# Cleap.Bridge.B4Tests: what the registered claims let a user infer (step B4)

doc/TASK-B4.md. `t6`'s view laws (T6), its source soundness (T2) and the two bad views (T7) are in
`Cleap/Bridge/T6Run.lean`; the statements and the starved schedules (T3, T8) in
`Cleap/Bridge/Statement.lean`. Here:

* **T1** (`oneTwo`, `one ? two` against the supplied specification `one`): certified and covered,
  and not source-sound, with 2 as the witness.
* **T2** for `e12` (`e12_sound`): from the soundness direction of its pairing (`Snd`).
* **T4** (`call5_frozen_not_covered`): with program fuel frozen at 0, `call5`'s observation 4 is
  never covered, though `SchedProgress` is unchanged.
* **T5** (`t6_both`): the combined corollaries return coverage whole.
* **R1–R4, R6, R7**: registration and the record.
-/

namespace Cleap.Bridge.B4Tests

open Cleap.Bridge.PairRoute (value_toRef sourceSound_of_snd)

open Lean Meta Elab Cleap.Meta
open KicsLean
open Cleap.Tests (N)
open Cleap.Source (Obs Val Tm Derives Total Le)
open Cleap.Bridge.PairSound (Snd)
open Cleap.Bridge.AtomPairedGen (s₀ hl ops1 toRef_choice2)

/-- A generated context with no data root makes every valuation well-typed. -/
macro "noData_tac" c:ident r:ident : tactic => `(tactic| (
  intro p s h
  simp only [$c:ident, $r:ident] at h
  repeat (first | (split at h) | cases h)))

/-- The numeral `1`, as a source term. -/
def oneS : Tm [] .nat := .succ .nzero

theorem obs_oneS {v : Val .nat} (h : Obs oneS v) : v = Val.ofNat 1 := by
  obtain ⟨ht, hd⟩ := h
  rcases Derives.succ_iff.mp hd with rfl | ⟨w, rfl, d⟩
  · cases ht
  rcases Cleap.Source.Le.nzero_iff.mp (Derives.nzero_iff.mp d) with rfl | rfl
  · cases ht; contradiction
  · rfl

/-! ## T1: `one ? two` against the specification `one` -/

@[logic] def oneTwo : N := N.succ N.zero <|> N.succ (N.succ N.zero)

theorem oneTwo_noData : ∀ p s, oneTwo.ctx p ≠ some (.data s) := by noData_tac oneTwo.ctx oneTwo.ctxR

/-- Every root `0`: the choice takes its first alternative. -/
def σ₁ : Valuation := Valuation.ofRoots fun _ => .app 0 []
/-- Every root `1`: the choice takes its second alternative. -/
def σ₂ : Valuation := Valuation.ofRoots fun _ => .app 1 []

/-- `oneTwo` does not depend on the fuel. -/
theorem oneTwo_L (n : Nat) : oneTwo.L n = oneTwo.L 0 := rfl

theorem oneTwo_sem₁ (n : Nat) :
    BranchTerm.semA σ₁ (oneTwo.L n Supply.root) = .value (Cleap.Tests.N.L.ofVal 1) := by
  rw [oneTwo_L]
  show (KicsLean.N.L.semA σ₁ (oneTwo.L 0 Supply.root).toRef).map _ = _
  have : KicsLean.N.L.semA σ₁ (oneTwo.L 0 Supply.root).toRef = .value 1 := by
    decide +kernel
  rw [this]; rfl

theorem oneTwo_sem₂ (n : Nat) :
    BranchTerm.semA σ₂ (oneTwo.L n Supply.root) = .value (Cleap.Tests.N.L.ofVal 2) := by
  rw [oneTwo_L]
  show (KicsLean.N.L.semA σ₂ (oneTwo.L 0 Supply.root).toRef).map _ = _
  have : KicsLean.N.L.semA σ₂ (oneTwo.L 0 Supply.root).toRef = .value 2 := by
    decide +kernel
  rw [this]; rfl

/-- Coverage of the answer a valuation gives at fuel 0. -/
theorem oneTwo_coversObs {σ : Valuation} {b : Nat} (hσ : Coherent σ)
    (h : BranchTerm.semA σ (oneTwo.L 0 Supply.root) = .value (Cleap.Tests.N.L.ofVal b)) :
    Cleap.Bridge.CoversObs oneTwo.ctx Cleap.Bridge.defaultSchedule oneTwo.L Cleap.Bridge.scalarView
      (Val.ofNat b) := by
  obtain ⟨d, br, t, hD, hI⟩ := derivation_of_semA_legal (oneTwo.good 0) (oneTwo.typed 0)
    (oneTwo.keyCons 0 σ) (LegalS.refsLegal (oneTwo.legal 0)) hσ
    (wellTyped_of_noData oneTwo_noData σ) h
  exact Cleap.Bridge.coversObs_of_derivation (β := N) (n := 0) oneTwo.ctx KicsLean.Linear.intervalCloser oneTwo.R
    oneTwo.good oneTwo.typed (fun m _ => oneTwo.bbranching m) hD hI
    (congrArg some (Cleap.Bridge.PairRoute.enc_ofVal b))

/-- **T1, certified.** -/
theorem oneTwo_certified : Cleap.Bridge.Certified oneTwo.ctx oneTwo.L :=
  Cleap.Bridge.Certified.of_good_typed oneTwo.good oneTwo.typed

/-- **T1, covered** for the supplied specification `one`. -/
theorem oneTwo_covers_one : Cleap.Bridge.Covered oneTwo.ctx Cleap.Bridge.defaultSchedule oneS
    Cleap.Bridge.scalarView oneTwo.L := by
  intro v hv
  rw [obs_oneS hv]
  exact oneTwo_coversObs (Valuation.ofRoots_coherent _) (oneTwo_sem₁ 0)

/-- The round of stage 2 of the default schedule is cut by neither budget nor refusal. -/
theorem oneTwo_round2 :
    (roundI oneTwo.ctx 0 Cleap.Bridge.defaultSchedule oneTwo.L 2).flags.budgetCut = false ∧
      (roundI oneTwo.ctx 0 Cleap.Bridge.defaultSchedule oneTwo.L 2).refused = [] := by
  decide +kernel

/-- **T1, not source-sound**: the round of stage 2 has a candidate that holds under `σ₂` and
represents 2, which `one` doesn't observe. -/
theorem oneTwo_not_sound :
    ¬ Cleap.Bridge.SourceSound oneTwo.ctx oneS Cleap.Bridge.scalarView oneTwo.L := by
  intro h
  obtain ⟨c, hc, hH, hI⟩ := searchP_covers (β := N) (S := oneTwo.ctx) _ (oneTwo.good _)
    (oneTwo.typed _) oneTwo_round2.1 oneTwo_round2.2 (Valuation.ofRoots_coherent _)
    (wellTyped_of_noData oneTwo_noData σ₂) (oneTwo_sem₂ _)
  have ho := h 0 Cleap.Bridge.defaultSchedule 2 c hc σ₂ _ _ hH hI
    (congrArg some (Cleap.Bridge.PairRoute.enc_ofVal 2))
  exact absurd (Cleap.Source.Val.ofNat_injective (obs_oneS ho)) (by decide)

/-! ## R2, R6: named positives for `oneTwo`, its reader's term, and its source soundness -/

theorem oneTwo_snd (n : Nat) (σ : Valuation) :
    Snd σ .nil (source% oneTwo) (oneTwo.L n s₀).toRef := by
  simp only [oneTwo.L, toRef_choice2]
  exact Cleap.Bridge.PairSound.Snd.choice (Cleap.Bridge.PairSound.Snd.succ
    Cleap.Bridge.PairSound.Snd.nzero) (Cleap.Bridge.PairSound.Snd.succ
    (Cleap.Bridge.PairSound.Snd.succ Cleap.Bridge.PairSound.Snd.nzero))

@[logic_capability oneTwo sound]
theorem oneTwo_sound : Cleap.Bridge.SourceSound oneTwo.ctx (source% oneTwo) Cleap.Bridge.scalarView
    oneTwo.L :=
  sourceSound_of_snd oneTwo.good oneTwo.typed fun n σ _ => oneTwo_snd n σ

theorem oneTwo_obs1 : Obs (source% oneTwo) (Val.ofNat 1) :=
  ⟨Total.ofNat 1, Derives.choice_iff.mpr (.inl (.succ .nzero))⟩

theorem oneTwo_obs2 : Obs (source% oneTwo) (Val.ofNat 2) :=
  ⟨Total.ofNat 2, Derives.choice_iff.mpr (.inr (.succ (.succ .nzero)))⟩

/-- **R2, named positives**: `1` and `2`, each shown to be an observation. -/
@[logic_capability oneTwo covered]
theorem oneTwo_named : Cleap.Bridge.CoveredNamed oneTwo.ctx Cleap.Bridge.defaultSchedule
    (source% oneTwo) Cleap.Bridge.scalarView oneTwo.L [Val.ofNat 1, Val.ofNat 2] := by
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩ <;> simp only [List.mem_cons, List.mem_nil_iff,
    or_false] at hv <;> rcases hv with rfl | rfl
  · exact oneTwo_obs1
  · exact oneTwo_obs2
  · exact oneTwo_coversObs (Valuation.ofRoots_coherent _) (oneTwo_sem₁ 0)
  · exact oneTwo_coversObs (Valuation.ofRoots_coherent _) (oneTwo_sem₂ 0)

/-- **R2, an entry that isn't an observation can't be named**: `3` is not one, so the obligation of
the named-positives form fails, whatever the run does. -/
theorem oneTwo_named_three_false : ¬ Cleap.Bridge.CoveredNamed oneTwo.ctx
    Cleap.Bridge.defaultSchedule (source% oneTwo) Cleap.Bridge.scalarView oneTwo.L
    [Val.ofNat 3] := by
  intro h
  have ho := h.1 _ (List.mem_singleton.mpr rfl)
  have := oneTwo_sound
  obtain ⟨_, hd⟩ := ho
  rcases Derives.choice_iff.mp hd with d | d
  · rcases Derives.succ_iff.mp d with e | ⟨w, e, d⟩
    · cases e
    · cases e; rcases Cleap.Source.Le.nzero_iff.mp (Derives.nzero_iff.mp d) with e | e <;> cases e
  · rcases Derives.succ_iff.mp d with e | ⟨w, e, d⟩
    · cases e
    · cases e
      rcases Derives.succ_iff.mp d with e | ⟨w, e, d⟩
      · cases e
      · cases e; rcases Cleap.Source.Le.nzero_iff.mp (Derives.nzero_iff.mp d) with e | e <;> cases e

/-- **R3, the direct proof**: certification as an instance of the universal theorem. -/
@[logic_capability oneTwo certified]
theorem oneTwo_cert_direct : Cleap.Bridge.Certified oneTwo.ctx oneTwo.L :=
  Cleap.Bridge.Certified.of_good_typed oneTwo.good oneTwo.typed

/-! ## R1: a named list with an impossible entry; the empty list -/

/-- `one`, offered twice (so that the program takes a supply). -/
@[logic] def w5q : N := N.succ N.zero <|> N.succ N.zero

theorem w5q_noData : ∀ p s, w5q.ctx p ≠ some (.data s) := by noData_tac w5q.ctx w5q.ctxR

theorem w5q_not5 : ¬ Obs (source% w5q) (Val.ofNat 5) := by
  rintro ⟨_, hd⟩
  rcases Derives.choice_iff.mp hd with d | d <;>
  · rcases Derives.succ_iff.mp d with e | ⟨w, e, d⟩
    · cases e
    · cases e; rcases Cleap.Source.Le.nzero_iff.mp (Derives.nzero_iff.mp d) with e | e <;> cases e

/-- **R1, an impossible entry**: `5` is no observation of `w5q`, so the bare named form holds for it
without any run. -/
theorem w5q_on5 : Cleap.Bridge.CoveredOn w5q.ctx Cleap.Bridge.defaultSchedule (source% w5q)
    Cleap.Bridge.scalarView w5q.L [Val.ofNat 5] := by
  intro v hv ho
  rw [List.mem_singleton] at hv
  subst hv
  exact absurd ho w5q_not5

/-- **R1, the empty list** passes the bare form, and promises nothing. -/
theorem w5q_onNil : Cleap.Bridge.CoveredOn w5q.ctx Cleap.Bridge.defaultSchedule (source% w5q)
    Cleap.Bridge.scalarView w5q.L [] := fun _ hv => nomatch hv

/--
error: logic: `Cleap.Bridge.B4Tests.w5q_onNil` names no observation: an empty list promises nothing, so it is refused (Z4 of doc/TASK-B4.md)
-/
#guard_msgs in
attribute [logic_capability w5q covered] w5q_onNil

attribute [logic_capability w5q covered] w5q_on5

/-- **R3, a wrapper**: the same certification through a hand theorem. -/
theorem w5q_cert_inner : Cleap.Bridge.Certified w5q.ctx w5q.L :=
  Cleap.Bridge.Certified.of_good_typed w5q.good w5q.typed

@[logic_capability w5q certified]
theorem w5q_cert : Cleap.Bridge.Certified w5q.ctx w5q.L := w5q_cert_inner

-- R1 (the record carries Z4's qualification) and R3 (the wrapper's scope is the direct proof's;
-- its kind is the conservative one).
/--
info: Cleap.Bridge.B4Tests.w5q: program Cleap.Bridge.B4Tests.w5q.L; typing context: generated (Cleap.Bridge.B4Tests.w5q.ctx)
  relation proved: joint (certified, covered)
  classification (the reader's, of the query): binding
  certified: Cleap.Bridge.B4Tests.w5q_cert; scope: every witnessed entry, at every schedule, stopping mode, list of indices and fee slice; typed certification: the conjunction with typing (`Cleap.Bridge.B4Tests.w5q.typed`, generated); declaration: by hand; registration: by hand (an attribute); evidence by hand: [Cleap.Bridge.B4Tests.w5q_cert, Cleap.Bridge.B4Tests.w5q_cert_inner]; generated: [Cleap.Bridge.B4Tests.w5q.good, Cleap.Bridge.B4Tests.w5q.typed]; kind: a theorem about this query; direct premises: none (not one application of a theorem); transitive: generated 2, reusable 0, by hand for the query 1 (estimated where no `@[logic_evidence]` states it); axioms: propext + Quot.sound; typed certification axioms (with `Cleap.Bridge.B4Tests.w5q.typed`): propext + Quot.sound
  covered: Cleap.Bridge.B4Tests.w5q_on5; specification: the reader's term `source% Cleap.Bridge.B4Tests.w5q` with the registered encoding; observations: the named observations [Val.ofNat 5], conditional: an entry that isn't an observation is promised nothing (no proof that each is one), and the list is never positive evidence or universal coverage (Y8 of doc/TASK-B5.md); schedule: Cleap.Bridge.defaultSchedule (closer: Linear.intervalCloser); threshold: per observation and fee slice; it gives a witnessed label and a representing valuation, not a displayed model; declaration: by hand; registration: by hand (an attribute); evidence by hand: [Cleap.Bridge.B4Tests.w5q_on5, Cleap.Bridge.B4Tests.w5q_not5, Cleap.Bridge.instFaithfulNNat]; generated: []; kind: a theorem about this query; direct premises: none (not one application of a theorem); transitive: generated 0, reusable 1, by hand for the query 1 (estimated where no `@[logic_evidence]` states it); axioms: propext + Quot.sound
  sound: not registered
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_coveredOn`), only for the named observations [Val.ofNat 5], conditional: an entry that isn't an observation is promised nothing (no proof that each is one), and the list is never positive evidence or universal coverage (Y8 of doc/TASK-B5.md), not registered
-/
#guard_msgs in
#logic_record w5q

-- R2, R3 and R5: three directions, named positives, no correctness row.
/--
info: Cleap.Bridge.B4Tests.oneTwo: program Cleap.Bridge.B4Tests.oneTwo.L; typing context: generated (Cleap.Bridge.B4Tests.oneTwo.ctx)
  relation proved: joint (certified, covered, sound)
  classification (the reader's, of the query): binding
  certified: Cleap.Bridge.B4Tests.oneTwo_cert_direct; scope: every witnessed entry, at every schedule, stopping mode, list of indices and fee slice; typed certification: the conjunction with typing (`Cleap.Bridge.B4Tests.oneTwo.typed`, generated); declaration: by hand; registration: by hand (an attribute); evidence by hand: [Cleap.Bridge.B4Tests.oneTwo_cert_direct]; generated: [Cleap.Bridge.B4Tests.oneTwo.good, Cleap.Bridge.B4Tests.oneTwo.typed]; kind: an instance of the universal theorem `Cleap.Bridge.Certified.of_good_typed` at `Cleap.Bridge.B4Tests.oneTwo.good`, `Cleap.Bridge.B4Tests.oneTwo.typed`; direct premises (one application of `Cleap.Bridge.Certified.of_good_typed`): generated 2, schedule evidence 0, by hand 0; transitive: generated 2, reusable 0, by hand for the query 0; axioms: propext + Quot.sound; typed certification axioms (with `Cleap.Bridge.B4Tests.oneTwo.typed`): propext + Quot.sound
  covered: Cleap.Bridge.B4Tests.oneTwo_named; specification: the reader's term `source% Cleap.Bridge.B4Tests.oneTwo` with the registered encoding; observations: the listed observations [Val.ofNat 1, Val.ofNat 2], each shown to be one; schedule: Cleap.Bridge.defaultSchedule (closer: Linear.intervalCloser); threshold: per observation and fee slice; it gives a witnessed label and a representing valuation, not a displayed model; declaration: by hand; registration: by hand (an attribute); evidence by hand: [Cleap.Bridge.B4Tests.oneTwo_named, Cleap.Bridge.B4Tests.oneTwo_obs1, Cleap.Bridge.B4Tests.oneTwo_obs2, Cleap.Bridge.B4Tests.oneTwo_coversObs, Cleap.Bridge.B4Tests.oneTwo_sem₁, Cleap.Bridge.B4Tests.oneTwo_sem₂, Cleap.Bridge.B4Tests.oneTwo_L, Cleap.Bridge.B4Tests.oneTwo_noData, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Bridge.B4Tests.oneTwo.good, Cleap.Bridge.B4Tests.oneTwo.typed, Cleap.Bridge.B4Tests.oneTwo.keyCons, Cleap.Tests.N.L.instLegalProbe, Cleap.Bridge.B4Tests.oneTwo.legal, Cleap.Tests.N.L.instLawfulBProbe, Cleap.Bridge.B4Tests.oneTwo.R, Cleap.Bridge.B4Tests.oneTwo.bbranching]; kind: an instance of the universal theorem `And.intro`; direct premises (one application of `And.intro`): generated 0, schedule evidence 0, by hand 0; transitive: generated 8, reusable 1, by hand for the query 7 (estimated where no `@[logic_evidence]` states it); axioms: propext + Quot.sound
  sound: Cleap.Bridge.B4Tests.oneTwo_sound; specification: the reader's term `source% Cleap.Bridge.B4Tests.oneTwo` with the registered encoding; candidates: every candidate of every round, at every schedule and fee slice, under every valuation and instance it represents; declaration: by hand; registration: by hand (an attribute); evidence by hand: [Cleap.Bridge.B4Tests.oneTwo_sound, Cleap.Bridge.B4Tests.oneTwo_snd, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Bridge.B4Tests.oneTwo.good, Cleap.Bridge.B4Tests.oneTwo.typed]; kind: an instance of the universal theorem `Cleap.Bridge.PairRoute.sourceSound_of_snd` at `Cleap.Bridge.B4Tests.oneTwo.good`, `Cleap.Bridge.B4Tests.oneTwo.typed`; direct premises (one application of `Cleap.Bridge.PairRoute.sourceSound_of_snd`): generated 2, schedule evidence 0, by hand 0; transitive: generated 2, reusable 1, by hand for the query 1 (estimated where no `@[logic_evidence]` states it); axioms: propext + Quot.sound
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_coveredNamed`), only for the listed observations [Val.ofNat 1, Val.ofNat 2], each shown to be one, not registered
  correct: not assembled (logic: correctness of `Cleap.Bridge.B4Tests.oneTwo` is not assembled: the coverage `Cleap.Bridge.B4Tests.oneTwo_named` is of named positives, the listed observations [Val.ofNat 1, Val.ofNat 2], each shown to be one, not of every observation)
-/
#guard_msgs in
#logic_record oneTwo

-- R6: the short summary.
/--
info: Cleap.Bridge.B4Tests.oneTwo:
  certified: proved by Cleap.Bridge.B4Tests.oneTwo_cert_direct (registered); typed certification: the conjunction with typing (`Cleap.Bridge.B4Tests.oneTwo.typed`, generated)
  covered: proved by Cleap.Bridge.B4Tests.oneTwo_named (registered); schedule: Cleap.Bridge.defaultSchedule; specification: the reader's; the listed observations, each shown to be one; threshold: per observation and fee slice; it gives a witnessed label and a representing valuation, not a displayed model
  sound: proved by Cleap.Bridge.B4Tests.oneTwo_sound (registered); every schedule; specification: the reader's
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_coveredNamed`), only for the listed observations [Val.ofNat 1, Val.ofNat 2], each shown to be one
  correct: not assembled (logic: correctness of `Cleap.Bridge.B4Tests.oneTwo` is not assembled: the coverage `Cleap.Bridge.B4Tests.oneTwo_named` is of named positives, the listed observations [Val.ofNat 1, Val.ofNat 2], each shown to be one, not of every observation)
-/
#guard_msgs in
#logic_claims oneTwo

/--
info: Cleap.Bridge.B4Tests.w5q:
  certified: proved by Cleap.Bridge.B4Tests.w5q_cert (registered); typed certification: the conjunction with typing (`Cleap.Bridge.B4Tests.w5q.typed`, generated)
  covered: proved by Cleap.Bridge.B4Tests.w5q_on5 (registered); schedule: Cleap.Bridge.defaultSchedule; specification: the reader's; conditional: a named list; an entry that isn't an observation is promised nothing; threshold: per observation and fee slice; it gives a witnessed label and a representing valuation, not a displayed model
  sound: unsupported: no source soundness theorem registered (the soundness direction of the bridge with soundness of the search gives one, `Cleap.Bridge.SourceSound.of_semA`)
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_coveredOn`), only for the named observations [Val.ofNat 5], conditional: an entry that isn't an observation is promised nothing (no proof that each is one), and the list is never positive evidence or universal coverage (Y8 of doc/TASK-B5.md)
-/
#guard_msgs in
#logic_claims w5q

/-- `w5q` again, with certification left to derivation (Codex on PR 146): the badge still takes the
named corollary and its qualification from the coverage claim. -/
@[logic] def w5d : N := N.succ N.zero <|> N.succ N.zero

theorem w5d_not5 : ¬ Obs (source% w5d) (Val.ofNat 5) := by
  rintro ⟨_, hd⟩
  rcases Derives.choice_iff.mp hd with d | d <;>
  · rcases Derives.succ_iff.mp d with e | ⟨w, e, d⟩
    · cases e
    · cases e; rcases Cleap.Source.Le.nzero_iff.mp (Derives.nzero_iff.mp d) with e | e <;> cases e

@[logic_capability w5d covered]
theorem w5d_on5 : Cleap.Bridge.CoveredOn w5d.ctx Cleap.Bridge.defaultSchedule (source% w5d)
    Cleap.Bridge.scalarView w5d.L [Val.ofNat 5] := by
  intro v hv ho
  rw [List.mem_singleton] at hv
  subst hv
  exact absurd ho w5d_not5

/--
info: Cleap.Bridge.B4Tests.w5d:
  certified: proved by Cleap.Bridge.Certified.of_good_typed (Cleap.Bridge.B4Tests.w5d.good, Cleap.Bridge.B4Tests.w5d.typed), derived; typed certification: the conjunction with typing (`Cleap.Bridge.B4Tests.w5d.typed`, generated)
  covered: proved by Cleap.Bridge.B4Tests.w5d_on5 (registered); schedule: Cleap.Bridge.defaultSchedule; specification: the reader's; conditional: a named list; an entry that isn't an observation is promised nothing; threshold: per observation and fee slice; it gives a witnessed label and a representing valuation, not a displayed model
  sound: unsupported: no source soundness theorem registered (the soundness direction of the bridge with soundness of the search gives one, `Cleap.Bridge.SourceSound.of_semA`)
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_coveredOn`), only for the named observations [Val.ofNat 5], conditional: an entry that isn't an observation is promised nothing (no proof that each is one), and the list is never positive evidence or universal coverage (Y8 of doc/TASK-B5.md)
-/
#guard_msgs in
#logic_claims w5d

/--
info: Cleap.Bridge.B4Tests.w5d: program Cleap.Bridge.B4Tests.w5d.L; typing context: generated (Cleap.Bridge.B4Tests.w5d.ctx)
  relation proved: joint (covered)
  classification (the reader's, of the query): binding
  certified: not registered
  covered: Cleap.Bridge.B4Tests.w5d_on5; specification: the reader's term `source% Cleap.Bridge.B4Tests.w5d` with the registered encoding; observations: the named observations [Val.ofNat 5], conditional: an entry that isn't an observation is promised nothing (no proof that each is one), and the list is never positive evidence or universal coverage (Y8 of doc/TASK-B5.md); schedule: Cleap.Bridge.defaultSchedule (closer: Linear.intervalCloser); threshold: per observation and fee slice; it gives a witnessed label and a representing valuation, not a displayed model; declaration: by hand; registration: by hand (an attribute); evidence by hand: [Cleap.Bridge.B4Tests.w5d_on5, Cleap.Bridge.B4Tests.w5d_not5, Cleap.Bridge.instFaithfulNNat]; generated: []; kind: a theorem about this query; direct premises: none (not one application of a theorem); transitive: generated 0, reusable 1, by hand for the query 1 (estimated where no `@[logic_evidence]` states it); axioms: propext + Quot.sound
  sound: not registered
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_coveredOn`), only for the named observations [Val.ofNat 5], conditional: an entry that isn't an observation is promised nothing (no proof that each is one), and the list is never positive evidence or universal coverage (Y8 of doc/TASK-B5.md), not registered
-/
#guard_msgs in
#logic_record w5d

/-! ## T2 for `e12` -/

section E12

open Cleap.Tests.EmptyLog

theorem e12_snd (n : Nat) (σ : Valuation) : Snd σ .nil (source% e12) (e12.L n s₀).toRef := by
  simp only [e12.L, toRef_choice2, Cleap.Tests.Milestone.toRef_hom.ensure_L,
    _root_.Bool.L.toRef_ofRef]
  exact Cleap.Bridge.PairSound.Snd.choice (Cleap.Bridge.PairSound.Snd.succ
    Cleap.Bridge.PairSound.Snd.nzero) (Cleap.Bridge.PairSound.Snd.let_ (t₁ := hl 0)
      Cleap.Bridge.PairSound.Snd.free (Cleap.Bridge.PairSound.Snd.atom (rel := .eq)
        (ops1 1 (by rfl)) (Cleap.Bridge.PairSound.Snd.var (by rfl))))

/-- **T2, `e12` source-sound**: from its pairing's soundness direction. -/
@[logic_capability Cleap.Tests.EmptyLog.e12 sound]
theorem e12_sound : Cleap.Bridge.SourceSound e12.ctx (source% e12) Cleap.Bridge.scalarView e12.L :=
  sourceSound_of_snd e12.good e12.typed fun n σ _ => e12_snd n σ

-- R5: `e12`'s three directions apart; its coverage is a named list, so no correctness row.
/--
info: Cleap.Tests.EmptyLog.e12: program Cleap.Tests.EmptyLog.e12.L; typing context: generated (Cleap.Tests.EmptyLog.e12.ctx)
  relation proved: joint (certified, covered, sound)
  classification (the reader's, of the query): joint (`Cleap.Tests.EmptyLog.e12.L` may post an atom)
  certified: Cleap.Bridge.ClaimsTests.e12_cert; scope: every witnessed entry, at every schedule, stopping mode, list of indices and fee slice; typed certification: the conjunction with typing (`Cleap.Tests.EmptyLog.e12.typed`, generated); declaration: by hand; registration: by hand (an attribute); evidence by hand: [Cleap.Bridge.ClaimsTests.e12_cert]; generated: [Cleap.Tests.EmptyLog.e12.good, Cleap.Tests.EmptyLog.e12.typed]; kind: an instance of the universal theorem `Cleap.Bridge.Certified.of_good_typed` at `Cleap.Tests.EmptyLog.e12.good`, `Cleap.Tests.EmptyLog.e12.typed`; direct premises (one application of `Cleap.Bridge.Certified.of_good_typed`): generated 2, schedule evidence 0, by hand 0; transitive: generated 2, reusable 0, by hand for the query 0; axioms: propext + Quot.sound; typed certification axioms (with `Cleap.Tests.EmptyLog.e12.typed`): propext + Quot.sound
  covered: Cleap.Bridge.ClaimsTests.e12_named_covered; specification: the reader's term `source% Cleap.Tests.EmptyLog.e12` with the registered encoding; observations: the listed observations [Val.ofNat 1], each shown to be one; schedule: Cleap.Bridge.defaultSchedule (closer: Linear.intervalCloser); threshold: per observation and fee slice; it gives a witnessed label and a representing valuation, not a displayed model; declaration: by hand; registration: by hand (an attribute); evidence by hand: [Cleap.Bridge.ClaimsTests.e12_named_covered, Cleap.Bridge.ClaimsTests.e12_obs1, Cleap.Bridge.ClaimsTests.e12_plain_covered, Cleap.Bridge.ClaimsTests.σP_wellTyped, Cleap.Bridge.ClaimsTests.e12_sem1, Cleap.Tests.EmptyLog.σP_holds, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Tests.EmptyLog.e12.good, Cleap.Tests.EmptyLog.e12.typed, Cleap.Tests.EmptyLog.e12.keyCons, Cleap.Tests.N.L.instLegalProbe, Cleap.Tests.EmptyLog.e12.legal, Cleap.Tests.N.L.instLawfulBProbe, Cleap.Tests.EmptyLog.e12.R, Cleap.Tests.EmptyLog.e12.bbranching]; kind: an instance of the universal theorem `And.intro`; direct premises (one application of `And.intro`): generated 0, schedule evidence 0, by hand 0; transitive: generated 8, reusable 2, by hand for the query 4 (estimated where no `@[logic_evidence]` states it); axioms: propext + Quot.sound
  sound: Cleap.Bridge.B4Tests.e12_sound; specification: the reader's term `source% Cleap.Tests.EmptyLog.e12` with the registered encoding; candidates: every candidate of every round, at every schedule and fee slice, under every valuation and instance it represents; declaration: by hand; registration: by hand (an attribute); evidence by hand: [Cleap.Bridge.B4Tests.e12_sound, Cleap.Bridge.B4Tests.e12_snd, Cleap.Bridge.AtomPairedGen.ops1, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Tests.EmptyLog.e12.good, Cleap.Tests.EmptyLog.e12.typed, Bool.L.toRef_ofRef]; kind: an instance of the universal theorem `Cleap.Bridge.PairRoute.sourceSound_of_snd` at `Cleap.Tests.EmptyLog.e12.good`, `Cleap.Tests.EmptyLog.e12.typed`; direct premises (one application of `Cleap.Bridge.PairRoute.sourceSound_of_snd`): generated 2, schedule evidence 0, by hand 0; transitive: generated 3, reusable 2, by hand for the query 1 (estimated where no `@[logic_evidence]` states it); axioms: propext + Quot.sound
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_coveredNamed`), only for the listed observations [Val.ofNat 1], each shown to be one, not registered
  correct: not assembled (logic: correctness of `Cleap.Tests.EmptyLog.e12` is not assembled: the coverage `Cleap.Bridge.ClaimsTests.e12_named_covered` is of named positives, the listed observations [Val.ofNat 1], each shown to be one, not of every observation)
-/
#guard_msgs in
#logic_record e12

end E12

/-! ## T4: frozen fuel and `call5` -/

section Call5

open Cleap.Bridge.LetFuelCall

/-- **T4, second half**: with program fuel frozen at 0, no round of any schedule covers `call5`'s
observation 4: at fuel 0 its run has no value (`call5_fuel_gt`). -/
theorem call5_frozen_not_covered (sch : ISchedule) :
    ¬ Cleap.Bridge.CoversObs call5.ctx (Cleap.Bridge.ISchedule.frozenFuel sch) call5.L
      Cleap.Bridge.scalarView (Val.ofNat 4) := by
  intro h
  obtain ⟨σ, ⟨J, hJ⟩, _⟩ := h 0
  obtain ⟨c, hc, _, hH, b, hI, _⟩ := hJ J (Nat.le_refl _)
  have hs := searchP_sound (β := N) _ (call5.good _) (call5.typed _) hc hH hI
  obtain ⟨w, hw, -⟩ := value_toRef hs
  obtain ⟨m, hm, -⟩ := Cleap.Bridge.S5Call5.call5_fuel_gt hH.coherent hw
  exact absurd hm (Nat.not_lt_zero m)

/-- **T4**: and `SchedProgress` doesn't see it. -/
theorem frozen_progress_iff :
    Cleap.Bridge.SchedProgress (Cleap.Bridge.ISchedule.frozenFuel Cleap.Bridge.defaultSchedule) ↔
      Cleap.Bridge.SchedProgress Cleap.Bridge.defaultSchedule :=
  Cleap.Bridge.SchedProgress.frozenFuel_iff _

/-- **T3**: without nodes, no observation of `call5` is covered either. -/
theorem call5_noNodes_not_covered (sch : ISchedule) (v : Val .nat) :
    ¬ Cleap.Bridge.CoversObs call5.ctx (Cleap.Bridge.ISchedule.noNodes sch) call5.L
      Cleap.Bridge.scalarView v :=
  Cleap.Bridge.not_coversObs_noNodes _ _ _ _ _

/-- **T8, at the default schedule and its two starved forms.** -/
theorem path_progress_default : Cleap.Bridge.PathProgress Cleap.Bridge.defaultSchedule :=
  Cleap.Bridge.PathProgress.ref _

/-- **T5, the combined claim whole**: for `call5`, coverage of 4 at every fee slice (rounds and
stopping) beside certification. -/
theorem call5_both : Cleap.Bridge.CoversObs call5.ctx Cleap.Bridge.defaultSchedule call5.L
      Cleap.Bridge.scalarView (Val.ofNat 4) ∧ Cleap.Bridge.Certified call5.ctx call5.L :=
  Cleap.Bridge.certified_covered Cleap.Bridge.S5Call5.call5_certified
    Cleap.Bridge.S5Call5.call5_covered
    ((Cleap.Bridge.LetFuelCall.call5_obs _).mpr ⟨1, rfl⟩)

end Call5

/-! ## R7: a joint specification that restricts the query -/

/-- The query `zero`, offered twice (so that the program takes a supply). -/
@[logic] def zq : N := N.zero <|> N.zero

/-- `(zero, failed)`: a total pair whose second field fails; it has no observation. -/
def zfS : Tm [] (.pair .nat .nat) := .pair .nzero .failed

theorem zfS_no_obs (v : Val (.pair .nat .nat)) : ¬ Obs zfS v := by
  rintro ⟨ht, hd⟩
  rcases Derives.pair_iff.mp hd with rfl | ⟨v₁, v₂, rfl, _, h₂⟩
  · cases ht
  · obtain ⟨_, t₂⟩ := Total.pair_iff.mp ht
    have := Derives.failed_iff.mp h₂
    subst this; cases t₂

/-- The answer coordinate. -/
def fstOut : Val (.pair .nat .nat) → Val .nat
  | .pair x _ => x
  | .bot => .bot

/-- The honest view of `(zero, failed)`: it reads nothing, since the specification observes
nothing. -/
def zfView (_ : Valuation) (_ : N) : Option (Val (.pair .nat .nat)) := none

@[logic_view zq]
theorem zq_viewLaws : Cleap.Bridge.ViewLaws zq.ctx zq.L zfView zfS (source% zq) fstOut where
  projection _ _ _ h := nomatch h
  anchored _ _ _ _ _ _ _ h := nomatch h
  project v h := absurd h (zfS_no_obs v)

/-- **R7**: coverage of the restricting specification, vacuous; no converse asked. -/
@[logic_capability zq covered]
theorem zq_covered : Cleap.Bridge.Covered zq.ctx Cleap.Bridge.defaultSchedule zfS zfView zq.L :=
  fun v h => absurd h (zfS_no_obs v)

/--
info: Cleap.Bridge.B4Tests.zq: program Cleap.Bridge.B4Tests.zq.L; typing context: generated (Cleap.Bridge.B4Tests.zq.ctx)
  relation proved: joint (covered)
  classification (the reader's, of the query): binding
  certified: not registered
  covered: Cleap.Bridge.B4Tests.zq_covered; specification: supplied: zfS, viewed by zfView; the reader's term beside it: Tm.nzero.choice Tm.nzero; view laws: Cleap.Bridge.B4Tests.zq_viewLaws (projection, anchoring, correspondence); observations: every observation of the specification (a universal statement); schedule: Cleap.Bridge.defaultSchedule (closer: Linear.intervalCloser); threshold: per observation and fee slice; it gives a witnessed label and a representing valuation, not a displayed model; declaration: by hand; registration: by hand (an attribute); evidence by hand: [Cleap.Bridge.B4Tests.zq_covered, Cleap.Bridge.B4Tests.zfS_no_obs, Cleap.Bridge.instFaithfulNNat, Cleap.Bridge.B4Tests.zq_viewLaws]; generated: []; kind: a theorem about this query; direct premises: none (not one application of a theorem); transitive: generated 0, reusable 1, by hand for the query 2 (estimated where no `@[logic_evidence]` states it); axioms: propext + Quot.sound
  sound: not registered
  supplied specification: zfS, viewed by zfView; output projection: fstOut; specification: unknown; projection: unknown (no converse proved, which is not a loss); domain: unknown
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_covered`), for every observation, not registered
-/
#guard_msgs in
#logic_record zq

/-! ## Pins -/

/-- info: 'Cleap.Bridge.B4Tests.oneTwo_certified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms oneTwo_certified
/-- info: 'Cleap.Bridge.B4Tests.oneTwo_covers_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms oneTwo_covers_one
/-- info: 'Cleap.Bridge.B4Tests.oneTwo_not_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms oneTwo_not_sound
/-- info: 'Cleap.Bridge.B4Tests.e12_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms e12_sound
/-- info: 'Cleap.Bridge.B4Tests.call5_frozen_not_covered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms call5_frozen_not_covered
/-- info: 'Cleap.Bridge.B4Tests.call5_noNodes_not_covered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms call5_noNodes_not_covered
/-- info: 'Cleap.Bridge.B4Tests.call5_both' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms call5_both
/-- info: 'Cleap.Bridge.B4Tests.path_progress_default' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms path_progress_default

end Cleap.Bridge.B4Tests
