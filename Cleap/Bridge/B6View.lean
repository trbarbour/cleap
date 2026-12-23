import Cleap.Bridge.B5Tests

/-!
# Cleap.Bridge.B6View: a supplied view, before its converse and definedness (O5 of step B6)

doc/TASK-B6.md, O5 (B6.3). `oneB6` is `1 ? 1`, whose every value is `1`. Its supplied specification is `(1, 0)`
with step B5's filtering view, against its own reader's term `1`. Here the laws and the three
claims are registered, and the converse and definedness are not yet; `Cleap/Bridge/B6ViewFacts.lean`
registers them, and `Cleap/Bridge/B6ViewAfter.lean` repeats the requests below.

* The explicit request for the viewed theorem (`logic_correct_for%`) has a type fixed by its
  arguments.
* The request for the reader's theorem (`logic_correct_reader%`) is refused here, naming what is
  missing.
* "Strongest" (`logic_correct%`) says which it returned: the viewed theorem.
-/

namespace Cleap.Bridge.B6View

open KicsLean
open Cleap.Std (N)
open Cleap.Source (Obs Val Tm Derives Total)
open Cleap.Bridge.B4Tests (oneS obs_oneS fstOut σ₁)
open Cleap.Bridge.B5Tests

@[logic] def oneB6 : N := N.succ N.zero <|> N.succ N.zero

theorem oneB6_noData : ∀ p s, oneB6.ctx p ≠ some (.data s) := by
  noData_tac oneB6.ctx oneB6.ctxR

theorem oneB6_L (n : Nat) : oneB6.L n = oneB6.L 0 := rfl

theorem oneB6_sem₁ (n : Nat) :
    BranchTerm.semA σ₁ (oneB6.L n Supply.root) = .value (Cleap.Std.N.L.ofVal 1) := by
  rw [oneB6_L]
  show (KicsLean.N.L.semA σ₁ (oneB6.L 0 Supply.root).toRef).map _ = _
  have : KicsLean.N.L.semA σ₁ (oneB6.L 0 Supply.root).toRef = .value 1 := by
    decide +kernel
  rw [this]; rfl

/-- Every value of the run is `1`, at every fuel and under every valuation: both branches are `1`,
and a valuation that chooses neither gives no value. -/
theorem oneB6_value (n : Nat) (σ : Valuation) (b : Nat)
    (h : KicsLean.N.L.semA σ (oneB6.L n Supply.root).toRef = .value b) : b = 1 := by
  rw [oneB6_L] at h
  simp only [oneB6.L, Cleap.choice2] at h
  change KicsLean.N.L.semA σ (KicsLean.N.L.choice _ [0, 0] fun k => _) = _ at h
  simp only [KicsLean.N.L.semA] at h
  split at h
  · rename_i k _
    rcases k with _ | _ | k <;>
      simp_all [KicsLean.N.L.semA, Cleap.Std.N.L.toRef, KicsLean.NonDet.fail, Sem.map]
  · cases h

theorem oneB6_obs1 : Obs (source% oneB6) (Val.ofNat 1) :=
  ⟨Total.ofNat 1, Derives.choice_iff.mpr (.inl (.succ .nzero))⟩

theorem obs_oneB6 {v : Val .nat} (h : Obs (source% oneB6) v) : v = Val.ofNat 1 := by
  obtain ⟨ht, hd⟩ := h
  rcases Derives.choice_iff.mp hd with hd | hd <;> exact obs_oneS ⟨ht, hd⟩

@[logic_view oneB6]
theorem oneB6_laws :
    Cleap.Bridge.ViewLaws oneB6.ctx oneB6.L oneView oneZeroS (source% oneB6) fstOut :=
  filtView_laws _ _ _ _ _ _ _ oneZero_obs isOne_enc fun v hv => by
    rw [obs_oneZero hv]; exact oneB6_obs1

@[logic_capability oneB6 certified]
theorem oneB6_certified : Cleap.Bridge.Certified oneB6.ctx oneB6.L :=
  Cleap.Bridge.Certified.of_good_typed oneB6.good oneB6.typed

@[logic_capability oneB6 sound]
theorem oneB6_sound : Cleap.Bridge.SourceSound oneB6.ctx oneZeroS oneView oneB6.L :=
  oneB6_laws.sourceSound oneB6.good oneB6.typed

@[logic_capability oneB6 covered]
theorem oneB6_covered :
    Cleap.Bridge.Covered oneB6.ctx Cleap.Bridge.defaultSchedule oneZeroS oneView oneB6.L := by
  intro v hv
  rw [obs_oneZero hv]
  obtain ⟨d, br, t, hD, hI⟩ := derivation_of_semA_legal (oneB6.good 0) (oneB6.typed 0)
    (oneB6.keyCons 0 σ₁) (LegalS.refsLegal (oneB6.legal 0)) (Valuation.ofRoots_coherent _)
    (wellTyped_of_noData oneB6_noData σ₁) (oneB6_sem₁ 0)
  exact Cleap.Bridge.coversObs_of_derivation (β := N) (n := 0) oneB6.ctx
    KicsLean.Linear.intervalCloser oneB6.R oneB6.good oneB6.typed
    (fun m _ => oneB6.bbranching m) hD hI rfl

/-- The converse: the reader's one observation `1` is the projection of `(1, 0)`. Registered in
`Cleap/Bridge/B6ViewFacts.lean`. -/
theorem oneB6_lossless : Cleap.Bridge.Lossless oneZeroS (source% oneB6) fstOut := fun _ hw =>
  ⟨v10, oneZero_obs, (obs_oneB6 hw).symm⟩

/-- Definedness: every answer is `1`, which the view reads. Registered in
`Cleap/Bridge/B6ViewFacts.lean`. -/
theorem oneB6_defined : Cleap.Bridge.ViewDefined oneB6.ctx oneB6.L oneView := by
  intro n σ b _ _ h
  change (KicsLean.N.L.semA σ (oneB6.L n Supply.root).toRef).map _ = _ at h
  cases hs : KicsLean.N.L.semA σ (oneB6.L n Supply.root).toRef <;> rw [hs] at h <;> cases h
  rw [oneB6_value n σ _ hs]
  exact ⟨v10, rfl⟩

/-! ## Before: the requests -/

-- A `def`, so that the request alone fixes the type.
set_option linter.defProp false in
/-- The explicit request for the viewed theorem, before. -/
noncomputable def forBefore := logic_correct_for% oneB6 oneZeroS oneView

/-- Its type is the one its arguments fix. -/
example : Cleap.Bridge.Correct oneB6.ctx Cleap.Bridge.defaultSchedule oneZeroS oneView oneB6.L :=
  forBefore

/--
error: logic: correctness of `Cleap.Bridge.B6View.oneB6` is not assembled: the reader's relation is reached only through the supplied view, and the transfer lacks the converse (`Cleap.Bridge.Lossless`, for reader coverage); definedness (`Cleap.Bridge.ViewDefined`, for reader soundness)
-/
#guard_msgs in
example := logic_correct_reader% oneB6

/--
info: logic_correct% Cleap.Bridge.B6View.oneB6: correctness for the supplied view's relation (`logic_correct_for%` asks for it by name); the reader's relation needs the converse (`Cleap.Bridge.Lossless`, for reader coverage); definedness (`Cleap.Bridge.ViewDefined`, for reader soundness), at `Cleap.Bridge.defaultSchedule`
-/
#guard_msgs in
example := logic_correct% oneB6

end Cleap.Bridge.B6View
