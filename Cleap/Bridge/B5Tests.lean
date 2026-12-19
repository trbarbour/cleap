import Cleap.Bridge.B4Tests

/-!
# Cleap.Bridge.B5Tests: correctness when a view can return nothing (step B5)

doc/TASK-B5.md. `t6`'s definedness (H4) and its correctness at the reader's term (H5) are in
`Cleap/Bridge/T6Run.lean`; the statements (definedness, the two transfers, the three facts) in
`Cleap/Bridge/Statement.lean`. Here:

* **H1** (B5.0): Astra's countermodel on `oneTwo` (`one ? two`) with the stipulated reader `oneS`
  (`one`): the specification `(1, 0)`, viewed by a view that reads `1` as `(1, 0)` and `2` as
  nothing. The view's laws, `Lossless`, supplied soundness and supplied coverage hold, and reader
  soundness fails.
* **H4** for H1's view: undefined at `2`.
* **H6** (B5.2): for `zq` with `(zero, failed)`, a strict loss at `zero`, and the specification
  proved empty.
-/

namespace Cleap.Bridge.B5Tests

open KicsLean
open Cleap.Tests (N)
open Cleap.Source (Obs Val Tm Derives Total Le)
open Cleap.Bridge.B4Tests

/-! ## A filtering view, in general form -/

/-- **The filtering view**: `v0` where `p` holds of the instance, nothing elsewhere. -/
def filtView {β : Type} {c : Cleap.Source.Ty} (p : β → Bool) (v0 : Val c) :
    Valuation → β → Option (Val c) :=
  fun _ b => if p b then some v0 else none

/-- **Its laws hold whatever the program computes outside `p`**: no premise mentions `P`. A view
builder's laws, reused by several queries: marked reusable (step B7, Y8; a function-valued
parameter alone does not make them so). -/
@[logic_evidence reusable]
theorem filtView_laws {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [Simulates α β]
    [TermTyping α β] [BranchTerm α β] {a c : Cleap.Source.Ty}
    [Cleap.Bridge.Faithful β a] (S : TypingCtx) (P : Program α) (p : β → Bool) (v0 : Val c)
    (eSup : Tm [] c) (eRd : Tm [] a) (out : Val c → Val a) (h0 : Obs eSup v0)
    (hp : ∀ b, p b = true → out v0 = Cleap.Bridge.Faithful.enc b)
    (hpr : ∀ v, Obs eSup v → Obs eRd (out v)) :
    Cleap.Bridge.ViewLaws S P (filtView p v0) eSup eRd out where
  projection σ b v h := by
    simp only [filtView] at h
    split at h
    · cases h; exact hp b (by assumption)
    · cases h
  anchored n σ b v _ _ _ h := by
    simp only [filtView] at h
    split at h
    · cases h; exact h0
    · cases h
  project := hpr

/-! ## H1: the countermodel on `oneTwo` -/

/-- The supplied specification `(1, 0)`. -/
def oneZeroS : Tm [] (.pair .nat .nat) := .pair (.succ .nzero) .nzero

/-- The observation `(1, 0)`. -/
abbrev v10 : Val (.pair .nat .nat) := .pair (Val.ofNat 1) (Val.ofNat 0)

theorem obs_oneZero {v : Val (.pair .nat .nat)} (h : Obs oneZeroS v) : v = v10 := by
  obtain ⟨ht, hd⟩ := h
  rcases Derives.pair_iff.mp hd with rfl | ⟨v₁, v₂, rfl, h₁, h₂⟩
  · cases ht
  · obtain ⟨t₁, t₂⟩ := Total.pair_iff.mp ht
    rw [obs_oneS ⟨t₁, h₁⟩]
    rcases Le.nzero_iff.mp (Derives.nzero_iff.mp h₂) with rfl | rfl
    · cases t₂
    · rfl

theorem oneZero_obs : Obs oneZeroS v10 :=
  ⟨.pair (Total.ofNat 1) (Total.ofNat 0), .pair (.succ .nzero) .nzero⟩

theorem oneS_obs : Obs oneS (Val.ofNat 1) := ⟨Total.ofNat 1, .succ .nzero⟩

/-- Whether an instance is `1`. -/
def isOne : N → Bool
  | .succ .zero => true
  | _ => false

/-- **H1's view**: `1` as `(1, 0)`, anything else as nothing. -/
abbrev oneView : Valuation → N → Option (Val (.pair .nat .nat)) := filtView isOne v10

theorem isOne_enc : ∀ b, isOne b = true → fstOut v10 = Cleap.Bridge.Faithful.enc b
  | .succ .zero, _ => rfl
  | .zero, h => nomatch h
  | .succ (.succ _), h => nomatch h

/-- **H1, the laws**, against the stipulated reader `oneS`. -/
theorem h1_laws : Cleap.Bridge.ViewLaws oneTwo.ctx oneTwo.L oneView oneZeroS oneS fstOut :=
  filtView_laws _ _ _ _ _ _ _ oneZero_obs isOne_enc fun v hv => by
    rw [obs_oneZero hv]; exact oneS_obs

/-- **H1, lossless**: `oneS`'s one observation is the answer of `(1, 0)`. -/
theorem h1_lossless : Cleap.Bridge.Lossless oneZeroS oneS fstOut := fun _ hw =>
  ⟨v10, oneZero_obs, (obs_oneS hw).symm⟩

/-- **H1, supplied soundness**: from the laws (`ViewLaws.sourceSound`). -/
theorem h1_sound : Cleap.Bridge.SourceSound oneTwo.ctx oneZeroS oneView oneTwo.L :=
  h1_laws.sourceSound oneTwo.good oneTwo.typed

/-- Coverage of an observation that a valuation's answer at fuel 0 gives, through a view. -/
theorem oneTwo_coversObsV {c : Cleap.Source.Ty} {view : Valuation → N → Option (Val c)}
    {σ : Valuation} {b : Nat} {v : Val c} (hσ : Coherent σ)
    (h : BranchTerm.semA σ (oneTwo.L 0 Supply.root) = .value (Cleap.Tests.N.L.ofVal b))
    (hv : view σ (Cleap.Tests.N.L.ofVal b) = some v) :
    Cleap.Bridge.CoversObs oneTwo.ctx Cleap.Bridge.defaultSchedule oneTwo.L view v := by
  obtain ⟨d, br, t, hD, hI⟩ := derivation_of_semA_legal (oneTwo.good 0) (oneTwo.typed 0)
    (oneTwo.keyCons 0 σ) (LegalS.refsLegal (oneTwo.legal 0)) hσ
    (wellTyped_of_noData oneTwo_noData σ) h
  exact Cleap.Bridge.coversObs_of_derivation (β := N) (n := 0) oneTwo.ctx
    KicsLean.Linear.intervalCloser oneTwo.R oneTwo.good oneTwo.typed
    (fun m _ => oneTwo.bbranching m) hD hI hv

/-- **H1, supplied coverage**: `(1, 0)` is covered, at `σ₁`. -/
theorem h1_covered :
    Cleap.Bridge.Covered oneTwo.ctx Cleap.Bridge.defaultSchedule oneZeroS oneView oneTwo.L := by
  intro v hv
  rw [obs_oneZero hv]
  exact oneTwo_coversObsV (Valuation.ofRoots_coherent _) (oneTwo_sem₁ 0) rfl

/-- **H1, correct for this view**: the three directions for `(1, 0)` and `oneView`. -/
theorem h1_correct_view :
    Cleap.Bridge.Correct oneTwo.ctx Cleap.Bridge.defaultSchedule oneZeroS oneView oneTwo.L :=
  Cleap.Bridge.Correct.of_claims oneTwo_certified h1_sound h1_covered

/-- **H1, reader soundness fails** (T1 of step B4): the raw 2 escapes the view. -/
theorem h1_not_reader_sound :
    ¬ Cleap.Bridge.SourceSound oneTwo.ctx oneS Cleap.Bridge.scalarView oneTwo.L :=
  Cleap.Bridge.B4Tests.oneTwo_not_sound

/-- **H4, H1's view is undefined at `2`**: under `σ₂` the run gives 2, and the view
reads nothing. -/
theorem h1_partial :
    Cleap.Bridge.ViewPartialAt oneTwo.ctx oneTwo.L oneView (Cleap.Tests.N.L.ofVal 2) :=
  ⟨0, σ₂, Valuation.ofRoots_coherent _, wellTyped_of_noData oneTwo_noData σ₂, oneTwo_sem₂ 0, rfl⟩

/-- So definedness fails, and with it the only premise of `SourceSound.toReader` that H1 lacks. -/
theorem h1_not_defined : ¬ Cleap.Bridge.ViewDefined oneTwo.ctx oneTwo.L oneView :=
  h1_partial.not_defined

/-- **H4, the scalar view is defined**. -/
theorem oneTwo_scalar_defined :
    Cleap.Bridge.ViewDefined oneTwo.ctx oneTwo.L (Cleap.Bridge.scalarView (β := N)) :=
  Cleap.Bridge.ViewDefined.scalar _ _

/-! ## H6: a strict loss, and a specification proved empty -/

/-- The reader's observation `zero` of `zq`. -/
theorem zq_obs0 : Obs (source% zq) (Val.ofNat 0) :=
  ⟨Total.ofNat 0, Derives.choice_iff.mpr (.inl .nzero)⟩

/-- **H6, a strict loss at `zero`**: no observation of `(zero, failed)` projects to it. -/
theorem zq_loss : Cleap.Bridge.LossAt zfS (source% zq) fstOut (Val.ofNat 0) :=
  ⟨zq_obs0, fun v hv => absurd hv (zfS_no_obs v)⟩

/-- **H6, the specification proved empty.** -/
theorem zq_empty : Cleap.Bridge.SpecEmpty zfS := zfS_no_obs


/-! ## O1: H1's view on a registered query

`oneTwoB` is `oneTwo` again (the slots of `oneTwo` hold its reader claims from step B4). Its
supplied specification is `(1, 0)` with H1's view, against its own reader's term `one ? two`: the
laws hold, both claims register, and the record says "correct for this view". The facts say why
the reader's relation is out of reach: the view is undefined at 2, and 2 is a
reader observation that no supplied observation projects to. -/

@[logic] def oneTwoB : N := N.succ N.zero <|> N.succ (N.succ N.zero)

theorem oneTwoB_noData : ∀ p s, oneTwoB.ctx p ≠ some (.data s) := by
  noData_tac oneTwoB.ctx oneTwoB.ctxR

theorem oneTwoB_L (n : Nat) : oneTwoB.L n = oneTwoB.L 0 := rfl

theorem oneTwoB_sem₁ (n : Nat) :
    BranchTerm.semA σ₁ (oneTwoB.L n Supply.root) = .value (Cleap.Tests.N.L.ofVal 1) := by
  rw [oneTwoB_L]
  show (KicsLean.N.L.semA σ₁ (oneTwoB.L 0 Supply.root).toRef).map _ = _
  have : KicsLean.N.L.semA σ₁ (oneTwoB.L 0 Supply.root).toRef = .value 1 := by
    decide +kernel
  rw [this]; rfl

theorem oneTwoB_sem₂ (n : Nat) :
    BranchTerm.semA σ₂ (oneTwoB.L n Supply.root) = .value (Cleap.Tests.N.L.ofVal 2) := by
  rw [oneTwoB_L]
  show (KicsLean.N.L.semA σ₂ (oneTwoB.L 0 Supply.root).toRef).map _ = _
  have : KicsLean.N.L.semA σ₂ (oneTwoB.L 0 Supply.root).toRef = .value 2 := by
    decide +kernel
  rw [this]; rfl

theorem oneTwoB_obs1 : Obs (source% oneTwoB) (Val.ofNat 1) :=
  ⟨Total.ofNat 1, Derives.choice_iff.mpr (.inl (.succ .nzero))⟩

theorem oneTwoB_obs2 : Obs (source% oneTwoB) (Val.ofNat 2) :=
  ⟨Total.ofNat 2, Derives.choice_iff.mpr (.inr (.succ (.succ .nzero)))⟩

@[logic_view oneTwoB]
theorem oneTwoB_laws :
    Cleap.Bridge.ViewLaws oneTwoB.ctx oneTwoB.L oneView oneZeroS (source% oneTwoB) fstOut :=
  filtView_laws _ _ _ _ _ _ _ oneZero_obs isOne_enc fun v hv => by
    rw [obs_oneZero hv]; exact oneTwoB_obs1

/-- **Y4, the specification is inhabited**: `(1, 0)`, listed. -/
@[logic_view oneTwoB]
theorem oneTwoB_spec : Cleap.Bridge.SpecPositives oneZeroS [v10] :=
  ⟨by simp, fun v hv => by rw [List.mem_singleton.mp hv]; exact oneZero_obs⟩

/-- **Y4, a strict loss at 2**: the reader observes 2, and `(1, 0)` projects to 1. -/
@[logic_view oneTwoB]
theorem oneTwoB_loss : Cleap.Bridge.LossAt oneZeroS (source% oneTwoB) fstOut (Val.ofNat 2) :=
  ⟨oneTwoB_obs2, fun v hv h => by
    rw [obs_oneZero hv] at h
    exact absurd (Cleap.Source.Val.ofNat_injective h) (by decide)⟩

/-- **Y4, the view is undefined at 2.** -/
@[logic_view oneTwoB]
theorem oneTwoB_partial :
    Cleap.Bridge.ViewPartialAt oneTwoB.ctx oneTwoB.L oneView (Cleap.Tests.N.L.ofVal 2) :=
  ⟨0, σ₂, Valuation.ofRoots_coherent _, wellTyped_of_noData oneTwoB_noData σ₂, oneTwoB_sem₂ 0, rfl⟩

@[logic_capability oneTwoB certified]
theorem oneTwoB_certified : Cleap.Bridge.Certified oneTwoB.ctx oneTwoB.L :=
  Cleap.Bridge.Certified.of_good_typed oneTwoB.good oneTwoB.typed

@[logic_capability oneTwoB sound]
theorem oneTwoB_sound : Cleap.Bridge.SourceSound oneTwoB.ctx oneZeroS oneView oneTwoB.L :=
  oneTwoB_laws.sourceSound oneTwoB.good oneTwoB.typed

@[logic_capability oneTwoB covered]
theorem oneTwoB_covered :
    Cleap.Bridge.Covered oneTwoB.ctx Cleap.Bridge.defaultSchedule oneZeroS oneView oneTwoB.L := by
  intro v hv
  rw [obs_oneZero hv]
  obtain ⟨d, br, t, hD, hI⟩ := derivation_of_semA_legal (oneTwoB.good 0) (oneTwoB.typed 0)
    (oneTwoB.keyCons 0 σ₁) (LegalS.refsLegal (oneTwoB.legal 0)) (Valuation.ofRoots_coherent _)
    (wellTyped_of_noData oneTwoB_noData σ₁) (oneTwoB_sem₁ 0)
  exact Cleap.Bridge.coversObs_of_derivation (β := N) (n := 0) oneTwoB.ctx
    KicsLean.Linear.intervalCloser oneTwoB.R oneTwoB.good oneTwoB.typed
    (fun m _ => oneTwoB.bbranching m) hD hI rfl

-- **O1**: correct for this view; the facts, with the example; no reader correctness.
/--
info: Cleap.Bridge.B5Tests.oneTwoB: program Cleap.Bridge.B5Tests.oneTwoB.L; typing context: generated (Cleap.Bridge.B5Tests.oneTwoB.ctx)
  relation proved: joint (certified, covered, sound)
  classification (the reader's, of the query): binding
  certified: Cleap.Bridge.B5Tests.oneTwoB_certified; scope: every witnessed entry, at every schedule, stopping mode, list of indices and fee slice; typed certification: the conjunction with typing (`Cleap.Bridge.B5Tests.oneTwoB.typed`, generated); declaration: by hand; registration: by hand (an attribute); evidence by hand: [Cleap.Bridge.B5Tests.oneTwoB_certified]; generated: [Cleap.Bridge.B5Tests.oneTwoB.good, Cleap.Bridge.B5Tests.oneTwoB.typed]; kind: an instance of the universal theorem `Cleap.Bridge.Certified.of_good_typed` at `Cleap.Bridge.B5Tests.oneTwoB.good`, `Cleap.Bridge.B5Tests.oneTwoB.typed`; direct premises (one application of `Cleap.Bridge.Certified.of_good_typed`): generated 2, schedule evidence 0, by hand 0; transitive: generated 2, reusable 0, by hand for the query 0; axioms: propext + Quot.sound; typed certification axioms (with `Cleap.Bridge.B5Tests.oneTwoB.typed`): propext + Quot.sound
  covered: Cleap.Bridge.B5Tests.oneTwoB_covered; specification: supplied: oneZeroS, viewed by oneView; the reader's term beside it: Tm.nzero.succ.choice Tm.nzero.succ.succ; view laws: Cleap.Bridge.B5Tests.oneTwoB_laws (projection, anchoring, correspondence); observations: every observation of the specification (a universal statement); schedule: Cleap.Bridge.defaultSchedule (closer: Linear.intervalCloser); threshold: per observation and fee slice; it gives a witnessed label and a representing valuation, not a displayed model; declaration: by hand; registration: by hand (an attribute); evidence by hand: [Cleap.Bridge.B5Tests.oneTwoB_covered, Cleap.Bridge.B5Tests.obs_oneZero, Cleap.Bridge.B5Tests.oneTwoB_noData, Cleap.Bridge.B5Tests.oneTwoB_sem₁, Cleap.Bridge.B5Tests.oneTwoB_L, Cleap.Bridge.B4Tests.obs_oneS, Cleap.Bridge.instFaithfulNNat, Cleap.Bridge.B5Tests.oneTwoB_laws, Cleap.Bridge.B5Tests.filtView_laws, Cleap.Bridge.B5Tests.oneZero_obs, Cleap.Bridge.B5Tests.isOne_enc, Cleap.Bridge.B5Tests.oneTwoB_obs1]; generated: [Cleap.Bridge.B5Tests.oneTwoB.good, Cleap.Bridge.B5Tests.oneTwoB.typed, Cleap.Bridge.B5Tests.oneTwoB.keyCons, Cleap.Tests.N.L.instLegalProbe, Cleap.Bridge.B5Tests.oneTwoB.legal, Cleap.Tests.N.L.instLawfulBProbe, Cleap.Bridge.B5Tests.oneTwoB.R, Cleap.Bridge.B5Tests.oneTwoB.bbranching]; kind: a theorem about this query; direct premises: none (not one application of a theorem); transitive: generated 8, reusable 2, by hand for the query 9 (estimated where no `@[logic_evidence]` states it); axioms: propext + Quot.sound
  sound: Cleap.Bridge.B5Tests.oneTwoB_sound; specification: supplied: oneZeroS, viewed by oneView; the reader's term beside it: Tm.nzero.succ.choice Tm.nzero.succ.succ; view laws: Cleap.Bridge.B5Tests.oneTwoB_laws (projection, anchoring, correspondence); candidates: every candidate of every round, at every schedule and fee slice, under every valuation and instance it represents; declaration: by hand; registration: by hand (an attribute); evidence by hand: [Cleap.Bridge.B5Tests.oneTwoB_sound, Cleap.Bridge.B5Tests.oneTwoB_laws, Cleap.Bridge.B5Tests.filtView_laws, Cleap.Bridge.B5Tests.oneZero_obs, Cleap.Bridge.B5Tests.isOne_enc, Cleap.Bridge.B5Tests.obs_oneZero, Cleap.Bridge.B5Tests.oneTwoB_obs1, Cleap.Bridge.B4Tests.obs_oneS, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Bridge.B5Tests.oneTwoB.good, Cleap.Bridge.B5Tests.oneTwoB.typed]; kind: an instance of the universal theorem `Cleap.Bridge.ViewLaws.sourceSound` at `Cleap.Bridge.B5Tests.oneTwoB_laws`, `Cleap.Bridge.B5Tests.oneTwoB.good`, `Cleap.Bridge.B5Tests.oneTwoB.typed`; direct premises (one application of `Cleap.Bridge.ViewLaws.sourceSound`): generated 2, schedule evidence 0, by hand 1; transitive: generated 2, reusable 2, by hand for the query 6 (estimated where no `@[logic_evidence]` states it); axioms: propext + Quot.sound
  supplied specification: oneZeroS, viewed by oneView; output projection: fstOut; specification: inhabited: the observations [v10] (`Cleap.Bridge.B5Tests.oneTwoB_spec`); projection: a strict loss at Val.ofNat 2: a reader observation that no supplied observation projects to (`Cleap.Bridge.B5Tests.oneTwoB_loss`); domain: not total: undefined at the example N.L.ofVal 2 (`Cleap.Bridge.B5Tests.oneTwoB_partial`)
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_covered`), for every observation, not registered
  correct: correct for this view (the supplied specification read by its view); the reader's relation needs the converse, and a strict loss is proved (`Cleap.Bridge.B5Tests.oneTwoB_loss`), so there is none; definedness, and the view is proved undefined at an example (`Cleap.Bridge.B5Tests.oneTwoB_partial`); schedule: Cleap.Bridge.defaultSchedule; assembled: Cleap.Bridge.Correct.of_claims Cleap.Bridge.B5Tests.oneTwoB_certified Cleap.Bridge.B5Tests.oneTwoB_sound Cleap.Bridge.B5Tests.oneTwoB_covered; axioms: propext + Quot.sound
-/
#guard_msgs in
#logic_record oneTwoB

/--
info: Cleap.Bridge.B5Tests.oneTwoB:
  certified: proved by Cleap.Bridge.B5Tests.oneTwoB_certified (registered); typed certification: the conjunction with typing (`Cleap.Bridge.B5Tests.oneTwoB.typed`, generated)
  covered: proved by Cleap.Bridge.B5Tests.oneTwoB_covered (registered); schedule: Cleap.Bridge.defaultSchedule; specification: supplied; every observation; threshold: per observation and fee slice; it gives a witnessed label and a representing valuation, not a displayed model
  sound: proved by Cleap.Bridge.B5Tests.oneTwoB_sound (registered); every schedule; specification: supplied
  supplied specification: oneZeroS, viewed by oneView; output projection: fstOut; specification: inhabited: the observations [v10] (`Cleap.Bridge.B5Tests.oneTwoB_spec`); projection: a strict loss at Val.ofNat 2: a reader observation that no supplied observation projects to (`Cleap.Bridge.B5Tests.oneTwoB_loss`); domain: not total: undefined at the example N.L.ofVal 2 (`Cleap.Bridge.B5Tests.oneTwoB_partial`)
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_covered`), for every observation
  correct: correct for this view (the supplied specification read by its view); the reader's relation needs the converse, and a strict loss is proved (`Cleap.Bridge.B5Tests.oneTwoB_loss`), so there is none; definedness, and the view is proved undefined at an example (`Cleap.Bridge.B5Tests.oneTwoB_partial`); schedule: Cleap.Bridge.defaultSchedule
-/
#guard_msgs in
#logic_claims oneTwoB

/-! ## H6 registered: `zq`'s facts -/

attribute [logic_view zq] zq_loss zq_empty

/--
info: Cleap.Bridge.B4Tests.zq:
  certified: proved by Cleap.Bridge.Certified.of_good_typed (Cleap.Bridge.B4Tests.zq.good, Cleap.Bridge.B4Tests.zq.typed), derived; typed certification: the conjunction with typing (`Cleap.Bridge.B4Tests.zq.typed`, generated)
  covered: proved by Cleap.Bridge.B4Tests.zq_covered (registered); schedule: Cleap.Bridge.defaultSchedule; specification: supplied; every observation; threshold: per observation and fee slice; it gives a witnessed label and a representing valuation, not a displayed model
  sound: unsupported: no source soundness theorem registered (the soundness direction of the bridge with soundness of the search gives one, `Cleap.Bridge.SourceSound.of_semA`)
  supplied specification: zfS, viewed by zfView; output projection: fstOut; specification: proved empty (`Cleap.Bridge.B5Tests.zq_empty`); projection: a strict loss at Val.ofNat 0: a reader observation that no supplied observation projects to (`Cleap.Bridge.B5Tests.zq_loss`); domain: unknown
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_covered`), for every observation
-/
#guard_msgs in
#logic_claims zq

/-! ## O5: an occupied slot -/

theorem oneTwoB_certified' : Cleap.Bridge.Certified oneTwoB.ctx oneTwoB.L :=
  Cleap.Bridge.Certified.of_good_typed oneTwoB.good oneTwoB.typed

-- **O5**: a second registration that doesn't say what it replaces is refused.
/-- error: logic: the slot `certified` of `Cleap.Bridge.B5Tests.oneTwoB` is already filled by `Cleap.Bridge.B5Tests.oneTwoB_certified`; a second registration must say which it replaces (`replaces Cleap.Bridge.B5Tests.oneTwoB_certified`, Y6 of doc/TASK-B5.md) -/
#guard_msgs in
attribute [logic_capability oneTwoB certified] oneTwoB_certified'

-- Naming another theorem than the one in the slot is refused too.
/-- error: logic: `Cleap.Bridge.B5Tests.oneTwoB_certified'` says it replaces `Cleap.Bridge.B5Tests.oneTwoB_sound`, but the slot `certified` of `Cleap.Bridge.B5Tests.oneTwoB` is filled by `Cleap.Bridge.B5Tests.oneTwoB_certified` -/
#guard_msgs in
attribute [logic_capability oneTwoB certified replaces oneTwoB_sound] oneTwoB_certified'

theorem w5d_certified : Cleap.Bridge.Certified w5d.ctx w5d.L :=
  Cleap.Bridge.Certified.of_good_typed w5d.good w5d.typed

-- Naming a theorem for an empty slot is refused (`w5d`'s certification is derived, not registered).
/-- error: logic: `Cleap.Bridge.B5Tests.w5d_certified` says it replaces `Cleap.Bridge.B5Tests.oneTwoB_sound`, but the slot `certified` of `Cleap.Bridge.B4Tests.w5d` is empty -/
#guard_msgs in
attribute [logic_capability w5d certified replaces oneTwoB_sound] w5d_certified

-- Saying what it replaces, it is accepted.
attribute [logic_capability oneTwoB certified replaces oneTwoB_certified] oneTwoB_certified'

-- A theorem can't replace itself, and a replaced theorem can't return (Codex on PR 158).
/-- error: logic: `Cleap.Bridge.B5Tests.oneTwoB_certified'` is already the registration in the slot `certified` of `Cleap.Bridge.B5Tests.oneTwoB`; it can't replace itself -/
#guard_msgs in
attribute [logic_capability oneTwoB certified replaces oneTwoB_certified'] oneTwoB_certified'

/-- error: logic: `Cleap.Bridge.B5Tests.oneTwoB_certified` was replaced in the slot `certified` of `Cleap.Bridge.B5Tests.oneTwoB`, so it can't return to it; register an equal theorem under another name (Y6 of doc/TASK-B5.md) -/
#guard_msgs in
attribute [logic_capability oneTwoB certified replaces oneTwoB_certified'] oneTwoB_certified

/-! ## O3: assembly refuses a mismatch, naming it -/

/-- A view of the other specification: `oneTwoC` registers soundness at the reader's term and
coverage of the supplied `(1, 0)`. -/
@[logic] def oneTwoC : N := N.succ N.zero <|> N.succ (N.succ N.zero)

theorem oneTwoC_L (n : Nat) : oneTwoC.L n = oneTwoC.L 0 := rfl

theorem oneTwoC_noData : ∀ p s, oneTwoC.ctx p ≠ some (.data s) := by
  noData_tac oneTwoC.ctx oneTwoC.ctxR

theorem oneTwoC_sem₁ (n : Nat) :
    BranchTerm.semA σ₁ (oneTwoC.L n Supply.root) = .value (Cleap.Tests.N.L.ofVal 1) := by
  rw [oneTwoC_L]
  show (KicsLean.N.L.semA σ₁ (oneTwoC.L 0 Supply.root).toRef).map _ = _
  have : KicsLean.N.L.semA σ₁ (oneTwoC.L 0 Supply.root).toRef = .value 1 := by
    decide +kernel
  rw [this]; rfl

@[logic_view oneTwoC]
theorem oneTwoC_laws :
    Cleap.Bridge.ViewLaws oneTwoC.ctx oneTwoC.L oneView oneZeroS (source% oneTwoC) fstOut :=
  filtView_laws _ _ _ _ _ _ _ oneZero_obs isOne_enc fun v hv => by
    rw [obs_oneZero hv]; exact ⟨Total.ofNat 1, Derives.choice_iff.mpr (.inl (.succ .nzero))⟩

theorem oneTwoC_snd (n : Nat) (σ : Valuation) :
    Cleap.Bridge.PairSound.Snd σ .nil (source% oneTwoC) (oneTwoC.L n Cleap.Bridge.AtomPairedGen.s₀).toRef := by
  simp only [oneTwoC.L, Cleap.Bridge.AtomPairedGen.toRef_choice2]
  exact Cleap.Bridge.PairSound.Snd.choice (Cleap.Bridge.PairSound.Snd.succ
    Cleap.Bridge.PairSound.Snd.nzero) (Cleap.Bridge.PairSound.Snd.succ
    (Cleap.Bridge.PairSound.Snd.succ Cleap.Bridge.PairSound.Snd.nzero))

@[logic_capability oneTwoC sound]
theorem oneTwoC_sound : Cleap.Bridge.SourceSound oneTwoC.ctx (source% oneTwoC)
    Cleap.Bridge.scalarView oneTwoC.L :=
  Cleap.Bridge.PairRoute.sourceSound_of_snd oneTwoC.good oneTwoC.typed fun n σ _ => oneTwoC_snd n σ

@[logic_capability oneTwoC covered]
theorem oneTwoC_covered :
    Cleap.Bridge.Covered oneTwoC.ctx Cleap.Bridge.defaultSchedule oneZeroS oneView oneTwoC.L := by
  intro v hv
  rw [obs_oneZero hv]
  obtain ⟨d, br, t, hD, hI⟩ := derivation_of_semA_legal (oneTwoC.good 0) (oneTwoC.typed 0)
    (oneTwoC.keyCons 0 σ₁) (LegalS.refsLegal (oneTwoC.legal 0)) (Valuation.ofRoots_coherent _)
    (wellTyped_of_noData oneTwoC_noData σ₁) (oneTwoC_sem₁ 0)
  exact Cleap.Bridge.coversObs_of_derivation (β := N) (n := 0) oneTwoC.ctx
    KicsLean.Linear.intervalCloser oneTwoC.R oneTwoC.good oneTwoC.typed
    (fun m _ => oneTwoC.bbranching m) hD hI rfl

-- **O3, different specifications and views.**
/--
error: logic: correctness of `Cleap.Bridge.B5Tests.oneTwoC` is not assembled: for the reader's specification, no coverage of the reader's specification is registered; for the supplied specification, no source soundness of the supplied specification is registered
-/
#guard_msgs in
example := logic_correct% oneTwoC

-- **O3, a different schedule.**
/-- error: logic: correctness of `Cleap.Bridge.PairUnifyGen.t6` is not assembled: the coverage `Cleap.Bridge.T6Run.t6_covered` is at the schedule `Cleap.Bridge.defaultSchedule`, not at `Cleap.Bridge.noCloserSchedule` -/
#guard_msgs in
example := logic_correct% Cleap.Bridge.PairUnifyGen.t6 at Cleap.Bridge.noCloserSchedule

-- **O3, named-only coverage** (named positives for `oneTwo`; a conditional list for `w5q`).
/-- error: logic: correctness of `Cleap.Bridge.B4Tests.oneTwo` is not assembled: the coverage `Cleap.Bridge.B4Tests.oneTwo_named` is of named positives, the listed observations [Val.ofNat 1, Val.ofNat 2], each shown to be one, not of every observation -/
#guard_msgs in
example := logic_correct% oneTwo

/--
error: logic: correctness of `Cleap.Bridge.B4Tests.w5q` is not assembled: no source soundness of the reader's specification is registered
-/
#guard_msgs in
example := logic_correct% w5q

/-! ## O6: the client's proof -/

/-- **O6**: the assembled proof's type is `Correct …` at the reader's relation; the record's line
(`#logic_record t6` in `Cleap/Bridge/T6Run.lean`) prints this term. -/
theorem t6_correct_client : Cleap.Bridge.Correct Cleap.Bridge.PairUnifyGen.t6.ctx
    Cleap.Bridge.defaultSchedule (source% Cleap.Bridge.PairUnifyGen.t6) Cleap.Bridge.scalarView
    Cleap.Bridge.PairUnifyGen.t6.L :=
  logic_correct_reader% Cleap.Bridge.PairUnifyGen.t6

/-- For H1's query, the client gets correctness for the view only. -/
theorem oneTwoB_correct_view : Cleap.Bridge.Correct oneTwoB.ctx Cleap.Bridge.defaultSchedule
    oneZeroS oneView oneTwoB.L :=
  logic_correct_for% oneTwoB oneZeroS oneView

/-! ## O7: the closer, at the default schedule and at the control -/

/-- `one`, offered twice, covered at the control without a closer. -/
@[logic] def oneQ : N := N.succ N.zero <|> N.succ N.zero

/-- The stated schedule of `oneQ`: the control. -/
@[logic_schedule oneQ]
def ctlSched : ISchedule := Cleap.Bridge.noCloserSchedule

theorem oneQ_noData : ∀ p s, oneQ.ctx p ≠ some (.data s) := by noData_tac oneQ.ctx oneQ.ctxR

theorem oneQ_sem (n : Nat) :
    BranchTerm.semA σ₁ (oneQ.L n Supply.root) = .value (Cleap.Tests.N.L.ofVal 1) := by
  show (KicsLean.N.L.semA σ₁ (oneQ.L 0 Supply.root).toRef).map _ = _
  have : KicsLean.N.L.semA σ₁ (oneQ.L 0 Supply.root).toRef = .value 1 := by
    decide +kernel
  rw [this]; rfl

theorem oneQ_obs {v : Val .nat} (h : Obs (source% oneQ) v) : v = Val.ofNat 1 := by
  obtain ⟨ht, hd⟩ := h
  rcases Derives.choice_iff.mp hd with d | d <;> exact obs_oneS ⟨ht, d⟩

@[logic_capability oneQ covered]
theorem oneQ_covered :
    Cleap.Bridge.Covered oneQ.ctx ctlSched (source% oneQ) Cleap.Bridge.scalarView oneQ.L := by
  intro v hv
  rw [oneQ_obs hv]
  obtain ⟨d, br, t, hD, hI⟩ := derivation_of_semA_legal (oneQ.good 0) (oneQ.typed 0)
    (oneQ.keyCons 0 σ₁) (LegalS.refsLegal (oneQ.legal 0)) (Valuation.ofRoots_coherent _)
    (wellTyped_of_noData oneQ_noData σ₁) (oneQ_sem 0)
  exact Cleap.Bridge.coversObs_of_derivation (β := N) (n := 0) oneQ.ctx (fun _ => none) oneQ.R
    oneQ.good oneQ.typed (fun m _ => oneQ.bbranching m) hD hI
    (congrArg some (Cleap.Bridge.PairRoute.enc_ofVal 1))

-- **O7**: the control names no closer.
/--
info: Cleap.Bridge.B5Tests.oneQ: program Cleap.Bridge.B5Tests.oneQ.L; typing context: generated (Cleap.Bridge.B5Tests.oneQ.ctx)
  relation proved: joint (covered)
  classification (the reader's, of the query): binding
  certified: not registered
  covered: Cleap.Bridge.B5Tests.oneQ_covered; specification: the reader's term `source% Cleap.Bridge.B5Tests.oneQ` with the registered encoding; observations: every observation of the specification (a universal statement); schedule: Cleap.Bridge.B5Tests.ctlSched (closer: none); threshold: per observation and fee slice; it gives a witnessed label and a representing valuation, not a displayed model; declaration: by hand; registration: by hand (an attribute); evidence by hand: [Cleap.Bridge.B5Tests.oneQ_covered, Cleap.Bridge.B5Tests.oneQ_obs, Cleap.Bridge.B5Tests.oneQ_noData, Cleap.Bridge.B5Tests.oneQ_sem, Cleap.Bridge.B4Tests.obs_oneS, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Bridge.B5Tests.oneQ.good, Cleap.Bridge.B5Tests.oneQ.typed, Cleap.Bridge.B5Tests.oneQ.keyCons, Cleap.Tests.N.L.instLegalProbe, Cleap.Bridge.B5Tests.oneQ.legal, Cleap.Tests.N.L.instLawfulBProbe, Cleap.Bridge.B5Tests.oneQ.R, Cleap.Bridge.B5Tests.oneQ.bbranching]; kind: a theorem about this query; direct premises: none (not one application of a theorem); transitive: generated 8, reusable 1, by hand for the query 4 (estimated where no `@[logic_evidence]` states it); axioms: propext + Quot.sound
  sound: not registered
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_covered`), for every observation, not registered
-/
#guard_msgs in
#logic_record oneQ

-- **O7**: the default names the interval closer (and O8, `t6`'s four counts).
/--
info: Cleap.Bridge.PairUnifyGen.t6: program Cleap.Bridge.PairUnifyGen.t6.L; typing context: generated (Cleap.Bridge.PairUnifyGen.t6.ctx)
  relation proved: joint (certified, covered, sound)
  classification (the reader's, of the query): joint (`Cleap.Bridge.PairUnifyGen.t6.L` may post an atom)
  certified: Cleap.Bridge.T6Run.t6_certified; scope: every witnessed entry, at every schedule, stopping mode, list of indices and fee slice; typed certification: the conjunction with typing (`Cleap.Bridge.PairUnifyGen.t6.typed`, generated); declaration: by hand; registration: by hand (an attribute); evidence by hand: [Cleap.Bridge.T6Run.t6_certified]; generated: [Cleap.Bridge.PairUnifyGen.t6.good, Cleap.Bridge.PairUnifyGen.t6.typed]; kind: an instance of the universal theorem `Cleap.Bridge.Certified.of_good_typed` at `Cleap.Bridge.PairUnifyGen.t6.good`, `Cleap.Bridge.PairUnifyGen.t6.typed`; direct premises (one application of `Cleap.Bridge.Certified.of_good_typed`): generated 2, schedule evidence 0, by hand 0; transitive: generated 2, reusable 0, by hand for the query 0; axioms: propext + Quot.sound; typed certification axioms (with `Cleap.Bridge.PairUnifyGen.t6.typed`): propext + Quot.sound
  covered: Cleap.Bridge.T6Run.t6_covered; specification: supplied: t6pS, viewed by t6View; the reader's term beside it: Source.Tm.free.let_ (Source.Tm.free.let_ (((Source.Tm.var Source.Var.here.there).eq (Source.Tm.var Source.Var.here).succ).guard ((Source.Tm.atom Source.Rel.le [(Int.ofNat 1, Source.Var.here.there)] (Int.negSucc 1)).guard (Source.Tm.var Source.Var.here)))); view laws: Cleap.Bridge.T6Run.t6_viewLaws (projection, anchoring, correspondence); observations: every observation of the specification (a universal statement); schedule: Cleap.Bridge.defaultSchedule (closer: Linear.intervalCloser); threshold: per observation and fee slice; it gives a witnessed label and a representing valuation, not a displayed model; declaration: by hand; registration: by hand (an attribute); evidence by hand: [Cleap.Bridge.T6Run.t6_covered, Cleap.Bridge.T6Joint.t6p_obs, Cleap.Bridge.T6Run.t6_derivation, Cleap.Bridge.T6Joint.t6_joint_paired, Cleap.Bridge.T6Joint.t6_semA, Cleap.Bridge.T6Run.t6_keyCons, Cleap.Bridge.instFaithfulNNat, Cleap.Bridge.T6Run.t6_viewLaws, Cleap.Bridge.T6Run.t6_value, Cleap.Bridge.PairUnifyGen.t6_obs]; generated: [Cleap.Bridge.PairUnifyGen.t6.R, Cleap.Tests.N.L.instLawfulBProbe, Cleap.Bridge.PairUnifyGen.t6.good, Cleap.Bridge.PairUnifyGen.t6.typed, Cleap.Bridge.PairUnifyGen.t6.bbranching, Cleap.Tests.N.L.instLegalProbe, Cleap.Bridge.PairUnifyGen.t6.legal, Cleap.Bridge.PairUnifyGen.t6.keyCons]; kind: a theorem about this query; direct premises: none (not one application of a theorem); transitive: generated 8, reusable 1, by hand for the query 8 (estimated where no `@[logic_evidence]` states it); axioms: propext + Quot.sound
  sound: Cleap.Bridge.T6Run.t6_sound; specification: supplied: t6pS, viewed by t6View; the reader's term beside it: Source.Tm.free.let_ (Source.Tm.free.let_ (((Source.Tm.var Source.Var.here.there).eq (Source.Tm.var Source.Var.here).succ).guard ((Source.Tm.atom Source.Rel.le [(Int.ofNat 1, Source.Var.here.there)] (Int.negSucc 1)).guard (Source.Tm.var Source.Var.here)))); view laws: Cleap.Bridge.T6Run.t6_viewLaws (projection, anchoring, correspondence); candidates: every candidate of every round, at every schedule and fee slice, under every valuation and instance it represents; declaration: by hand; registration: by hand (an attribute); evidence by hand: [Cleap.Bridge.T6Run.t6_sound, Cleap.Bridge.T6Run.t6_viewLaws, Cleap.Bridge.T6Run.t6_value, Cleap.Bridge.T6Joint.t6_joint_paired, Cleap.Bridge.T6Joint.t6p_obs, Cleap.Bridge.PairUnifyGen.t6_obs, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Bridge.PairUnifyGen.t6.good, Cleap.Bridge.PairUnifyGen.t6.typed]; kind: an instance of the universal theorem `Cleap.Bridge.ViewLaws.sourceSound` at `Cleap.Bridge.T6Run.t6_viewLaws`, `Cleap.Bridge.PairUnifyGen.t6.good`, `Cleap.Bridge.PairUnifyGen.t6.typed`; direct premises (one application of `Cleap.Bridge.ViewLaws.sourceSound`): generated 2, schedule evidence 0, by hand 1; transitive: generated 2, reusable 1, by hand for the query 5 (estimated where no `@[logic_evidence]` states it); axioms: propext + Quot.sound
  supplied specification: T6Joint.t6pS, viewed by T6Run.t6View; output projection: T6Run.t6Out; specification: inhabited: the observations [T6Joint.P 1 0, T6Joint.P 2 1] (`Cleap.Bridge.T6Run.t6_spec_positives`); projection: lossless: the converse (`Cleap.Bridge.T6Run.t6_lossless`); domain: total on represented instances (`Cleap.Bridge.T6Run.t6_defined`)
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_covered`), for every observation, not registered
  correct: correct for the reader's relation (`source% Cleap.Bridge.PairUnifyGen.t6` with the registered encoding); schedule: Cleap.Bridge.defaultSchedule; assembled: Cleap.Bridge.Correct.toReader (Cleap.Bridge.Correct.of_claims Cleap.Bridge.T6Run.t6_certified Cleap.Bridge.T6Run.t6_sound Cleap.Bridge.T6Run.t6_covered) Cleap.Bridge.T6Run.t6_viewLaws Cleap.Bridge.T6Run.t6_lossless Cleap.Bridge.T6Run.t6_defined Cleap.Bridge.PairUnifyGen.t6.good Cleap.Bridge.PairUnifyGen.t6.typed; axioms: propext + Quot.sound
-/
#guard_msgs in
#logic_record Cleap.Bridge.PairUnifyGen.t6

/-! ## Pins -/

/-! ## Replacements (Codex on PR 158)

A replacement of the laws of a supplied view keeps the view, the specification and the projection
while facts and claims checked against the old laws are registered; and a theorem replaced in one
slot still counts in every other slot it fills. -/

/-- Laws of another view of `oneTwoB`: one that returns nothing. -/
theorem oneTwoB_lawsNone : Cleap.Bridge.ViewLaws oneTwoB.ctx oneTwoB.L
    (filtView (fun _ : N => false) v10) oneZeroS (source% oneTwoB) fstOut :=
  filtView_laws _ _ _ _ _ _ _ oneZero_obs (fun _ h => absurd h (by decide)) fun v hv => by
    rw [obs_oneZero hv]; exact oneTwoB_obs1

-- Another view, while the facts and claims of `oneTwoB_laws` are registered: refused.
/-- error: logic: `Cleap.Bridge.B5Tests.oneTwoB_lawsNone` replaces the laws `Cleap.Bridge.B5Tests.oneTwoB_laws` with another view, supplied specification or projection, but `Cleap.Bridge.B5Tests.oneTwoB_partial`, `Cleap.Bridge.B5Tests.oneTwoB_spec`, `Cleap.Bridge.B5Tests.oneTwoB_loss`, `Cleap.Bridge.B5Tests.oneTwoB_covered`, `Cleap.Bridge.B5Tests.oneTwoB_sound` were checked against `Cleap.Bridge.B5Tests.oneTwoB_laws` and would no longer be about the registered laws; a replacement keeps the view, the supplied specification and the projection while these are registered (Y6 of doc/TASK-B5.md) -/
#guard_msgs in
attribute [logic_view oneTwoB replaces oneTwoB_laws] oneTwoB_lawsNone

/-- The same laws again. -/
theorem oneTwoB_laws' :
    Cleap.Bridge.ViewLaws oneTwoB.ctx oneTwoB.L oneView oneZeroS (source% oneTwoB) fstOut :=
  oneTwoB_laws

-- The same view, specification and projection: accepted.
attribute [logic_view oneTwoB replaces oneTwoB_laws] oneTwoB_laws'

theorem oneQ_certA : Cleap.Bridge.Certified oneQ.ctx oneQ.L :=
  Cleap.Bridge.Certified.of_good_typed oneQ.good oneQ.typed

theorem oneQ_certB : Cleap.Bridge.Certified oneQ.ctx oneQ.L :=
  Cleap.Bridge.Certified.of_good_typed oneQ.good oneQ.typed

attribute [logic_capability oneQ certified] oneQ_certA
attribute [logic_capability oneQ certified replaces oneQ_certA] oneQ_certB

-- Two imported modules that both fill a slot `probe`, one with `oneQ_certA` (entries added directly,
-- as an import adds them): `oneQ_certA` is replaced in `oneQ`'s slot, not in this one.
run_meta Lean.modifyEnv (fun env => Cleap.Meta.capabilityExt.addEntry
  (Cleap.Meta.capabilityExt.addEntry env (`probe.certified, ``oneQ_certA)) (`probe.certified, ``oneQ_certB))

/-- info: logic: the slot `certified` of `probe` is filled by 2 registrations, none of which replaces the others: `Cleap.Bridge.B5Tests.oneQ_certA` (module `Cleap.Bridge.B5Tests`), `Cleap.Bridge.B5Tests.oneQ_certB` (module `Cleap.Bridge.B5Tests`); imported modules that fill one slot are diagnosed at the first command that reads it (Y6 of doc/TASK-B5.md) -/
#guard_msgs in
run_meta do
  let m? ← Cleap.Meta.slotConflict? `probe "certified" `probe.certified
  Lean.logInfo (m?.getD m!"no conflict")

-- Two imported modules that replaced each other's registration in a slot `cycle`: none is current
-- (Codex on PR 158). Entries added as the imports add them.
run_meta Lean.modifyEnv (fun env =>
  let ce := Cleap.Meta.capabilityExt
  let re := Cleap.Meta.replacedExt
  let env := ce.addEntry (ce.addEntry env (`cycle.certified, ``oneQ_certA)) (`cycle.certified, ``oneQ_certB)
  re.addEntry (re.addEntry env (Cleap.Meta.replacedKey `cycle.certified ``oneQ_certA, ``oneQ_certB))
    (Cleap.Meta.replacedKey `cycle.certified ``oneQ_certB, ``oneQ_certA))

/-- info: logic: every registration in the slot `certified` of `cycle` was replaced by another, so none is current: `Cleap.Bridge.B5Tests.oneQ_certA` (module `Cleap.Bridge.B5Tests`), `Cleap.Bridge.B5Tests.oneQ_certB` (module `Cleap.Bridge.B5Tests`); imported modules replaced each other's registrations (Y6 of doc/TASK-B5.md) -/
#guard_msgs in
run_meta do
  let m? ← Cleap.Meta.slotConflict? `cycle "certified" `cycle.certified
  Lean.logInfo (m?.getD m!"no conflict")

/-- info: 'Cleap.Bridge.B5Tests.filtView_laws' does not depend on any axioms -/
#guard_msgs in #print axioms filtView_laws

end Cleap.Bridge.B5Tests
