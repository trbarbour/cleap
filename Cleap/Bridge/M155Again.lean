import Cleap.Bridge.M145Equal

/-!
# Cleap.Bridge.M155Again: longer sums without a loss, by a second search only where a sum was refused (step M155, an experiment)

doc/TASK-LEAN-AFTER-1201.md M155; doc/reports/REPORT-M155.md. With more bits for the sums of the rounds, the finder keeps facts that it left out before. They can take the places of others, and an answer is lost (`Cleap/Tests/M155Lost.lean`, with the limits of `#logic_neg_find`). Here is a search that
can't lose one.

* `last_keeps`: **more bits for the last sum alone lose no answer**, with no premise.
* `again`: the search with more bits for the last sum. Only if it has no answer, and it refused a sum of the rounds, the search with more bits for every sum runs too.
* `again_answers`: **it answers exactly where one of the two does.** So it has the answers of today's search and those of the longer sums, and a second search that couldn't differ isn't made.
-/

namespace Cleap.Bridge.M155Again

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round
open Cleap.Bridge.M83Sums (finish)
open Cleap.Bridge.M92Joint
open Cleap.Bridge.M145Equal

variable {n : Nat} {gs : List Con} {lim : Limits} {r f : Nat}

/-- **More bits for the last sum alone lose no answer.** The rounds are the same. -/
theorem last_keeps (hf : lim.caps.final ≤ f) (h : (M92Joint.run n gs lim).found.answers = true) : (M92Joint.run n gs (wider lim lim.caps.rounds f)).found.answers = true := by
  have hr := Nat.le_refl lim.caps.rounds
  have t1 : (firstPart n gs lim .none () ()).told.answers = true → (firstPart n gs (wider lim lim.caps.rounds f) .none () ()).told.answers = true := told_wider hr hf
  unfold M92Joint.run M92Joint.find at h ⊢
  dsimp only at h ⊢
  by_cases hb : (firstPart n gs (wider lim lim.caps.rounds f) .none () ()).told.answers = true
  · rw [ite_eq_left hb]; exact (one_answers _).trans hb
  · rw [ite_eq_right fun ha => hb (t1 ha)] at h
    rw [ite_eq_right hb]
    exact (two_answers ..).trans (told_wider hr hf ((two_answers ..).symm.trans h))

/-- With a last sum that may be at least as long as the sums of the rounds, the limit of the rounds doesn't matter to it. -/
theorem finish_same {b b' : Nat} (hb : b ≤ f) (hb' : b' ≤ f) (lines : List Line) (m : M83Sums.Met n gs) : finish (some b) (some f) lines m = finish (some b') (some f) lines m := by
  cases m with
  | reply | archive => rfl
  | clash parts =>
    unfold finish
    dsimp only
    rw [show M83Sums.both (some b) (some f) = M83Sums.both (some b') (some f) from congrArg some (show max b f = max b' f by omega)]

/-- Where no sum of the rounds was refused, more bits for them give the same end of a half. -/
theorem told_same {σ : Type} {E : M83Sums.Engine σ} (hr : lim.caps.rounds ≤ r) (hrf : r ≤ lim.caps.final) (x : End n gs σ Unit Unit) :
    x.told E (wider lim r lim.caps.final).caps = x.told E lim.caps := by
  unfold End.told
  cases x.way with
  | table => rfl
  | met m => exact congrArg Told.closed (finish_same hrf (Nat.le_trans hr hrf) _ m)

/-- **Without a refused sum of the rounds the longer sums have no answer that wasn't there.** -/
theorem nothing_new (hr : lim.caps.rounds ≤ r) (hrf : r ≤ lim.caps.final) (hc : clear (M92Joint.run n gs lim) = true) :
    (M92Joint.run n gs (wider lim r lim.caps.final)).found.answers = (M92Joint.run n gs lim).found.answers := by
  cases h : (M92Joint.run n gs lim).found.answers with
  | true => exact wider_keeps hr (Nat.le_refl _) hc h
  | false =>
    have hc1 : (firstPart n gs lim .none () ()).ending.last.held.wide = none := by
      unfold M92Joint.run M92Joint.find at hc
      dsimp only at hc
      split at hc <;> exact Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp hc).1
    have e1 : (firstPart n gs (wider lim r lim.caps.final) .none () ()).ending = (firstPart n gs lim .none () ()).ending := (rounds_wider hr _ _ _ _ _ hc1).2
    have t1 : (firstPart n gs (wider lim r lim.caps.final) .none () ()).told = (firstPart n gs lim .none () ()).told := by
      show (firstPart n gs (wider lim r lim.caps.final) .none () ()).ending.told _ _ = _
      rw [e1]; exact told_same hr hrf _
    unfold M92Joint.run M92Joint.find at h hc ⊢
    dsimp only at h hc ⊢
    rw [t1]
    by_cases ha : (firstPart n gs lim .none () ()).told.answers = true
    · rw [ite_eq_left ha] at h; exact absurd ((one_answers _).trans ha) (by rw [h]; exact Bool.false_ne_true)
    · rw [ite_eq_right ha] at h hc
      rw [ite_eq_right ha]
      refine (two_answers ..).trans (Eq.trans ?_ ((two_answers ..).symm.trans h))
      have hc2 := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp hc).2
      have e2 : (laterPart n gs (wider lim r lim.caps.final) .none (firstPart n gs (wider lim r lim.caps.final) .none () ())).ending = (laterPart n gs lim .none (firstPart n gs lim .none () ())).ending := by
        unfold laterPart
        dsimp only
        rw [e1]
        exact (rounds_wider hr _ _ _ _ _ hc2).2
      show ((laterPart n gs (wider lim r lim.caps.final) .none (firstPart n gs (wider lim r lim.caps.final) .none () ())).ending.told _ _).answers = _
      rw [e2, told_same hr hrf]; rfl

/-! ## Two searches -/

/-- What came of it. -/
structure Both (n : Nat) (gs : List Con) where
  /-- With the short sums in the rounds. -/
  short : Result n gs Unit Unit
  /-- With the long ones, if it ran. -/
  long : Option (Result n gs Unit Unit)

/-- The result that counts: the last search's. -/
def Both.result (b : Both n gs) : Result n gs Unit Unit := b.long.getD b.short

/-- **The second search runs only where it can matter**: without an answer, and after a sum of the rounds was refused. -/
def again (n : Nat) (gs : List Con) (lim : Limits) (r : Nat) : Both n gs :=
  let x := M113Look.run n gs lim
  ⟨x, if x.found.answers || clear x then none else some (M113Look.run n gs (wider lim r lim.caps.final))⟩

/-- **An answer exactly where one of the two searches has one.** -/
theorem again_answers (hr : lim.caps.rounds ≤ r) (hrf : r ≤ lim.caps.final) :
    (again n gs lim r).result.found.answers = ((M113Look.run n gs lim).found.answers || (M113Look.run n gs (wider lim r lim.caps.final)).found.answers) := by
  unfold again Both.result
  dsimp only
  cases ha : (M113Look.run n gs lim).found.answers with
  | true => exact ha
  | false => cases hc : clear (M113Look.run n gs lim) with
    | false => rfl
    | true =>
      rw [M113Look.run_same] at ha hc ⊢
      rw [M113Look.run_same]
      exact ha.trans (ha.symm.trans (nothing_new hr hrf hc).symm)

/-- **No answer of the search with shorter sums is lost**, here for the limits of `#logic_neg_find`. -/
theorem again_keeps (hf : lim.caps.final ≤ f) (hr : lim.caps.rounds ≤ r) (hrf : r ≤ f) (h : (M113Look.run n gs lim).found.answers = true) :
    (again n gs (wider lim lim.caps.rounds f) r).result.found.answers = true := by
  rw [again_answers (lim := wider lim lim.caps.rounds f) hr hrf, Bool.or_eq_true_iff]
  rw [M113Look.run_same] at h ⊢
  exact .inl (last_keeps hf h)

/-- **Nor one of the search with long sums everywhere.** -/
theorem again_long (hr : lim.caps.rounds ≤ r) (hrf : r ≤ f) (h : (M113Look.run n gs (wider lim r f)).found.answers = true) :
    (again n gs (wider lim lim.caps.rounds f) r).result.found.answers = true := by
  rw [again_answers (lim := wider lim lim.caps.rounds f) hr hrf, Bool.or_eq_true_iff]
  exact .inr h

end Cleap.Bridge.M155Again
