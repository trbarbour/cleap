import Cleap.Bridge.M220Spare

/-!
# Cleap.Bridge.M228Lost: when the longer check loses an answer of the table (step M228)

doc/TASK-LEAN-AFTER-1702.md M228; doc/reports/REPORT-M228.md. Since step M220A the check of a found result may have up to two equal parts. If it fails all the same, the table has less than with one part. Here is what a request has to be like for that to lose an answer, in the model of `M220Spare`:

* `lost_band`: no check is accepted, and **what the table needs lies in a band of one equal part for each found result**.
* `lost_part`: some check needs **more than one equal part**. With 8 alternatives that is a 32nd of the whole limit.
* `two_parts`: a check has two parts for certain if the alternative began with a part of the fast way's limit still there, or if less was used. So with one found result the check needs more than two parts at a loss (`lost_two`): a 16th of the whole limit.

A check has less than two parts only where nearly all of the fast way's limit was gone before its search, and there a loss is possible between the two (`Cleap.Tests.M228Tests`). No command reads this module.
-/

namespace Cleap.Bridge.M228Lost

open Cleap.Bridge.M186Policy (remaining)
open Cleap.Bridge.M197Found (Rule share)
open Cleap.Bridge.M220Spare

/-- Whether a check is accepted, or the table has the `need` that it takes. The fast way's limit is a quarter of `whole`. -/
def answers (r : Rule) (whole need : Nat) (ss : List Step) (u : Used) : Prop := accepts r (whole / 4) ss u = true ∨ (ran r (whole / 4) ss u).sum + need ≤ whole

instance (r : Rule) (whole need : Nat) (ss : List Step) (u : Used) : Decidable (answers r whole need ss u) := inferInstanceAs (Decidable (_ ∨ _))

/-- **A loss**: one part for each check has an answer, and up to two have none. -/
def Lost (whole need : Nat) (ss : List Step) (u : Used) : Prop := answers share.rule whole need ss u ∧ ¬ answers spare whole need ss u

instance (whole need : Nat) (ss : List Step) (u : Used) : Decidable (Lost whole need ss u) := inferInstanceAs (Decidable (_ ∧ _))

/-- **A loss is an answer of the table**, and what the table needs lies in a band that is at most an equal part wide for each found result. -/
theorem lost_band {whole need : Nat} {ss : List Step} {u : Used} (h : Lost whole need ss u) :
    accepts spare (whole / 4) ss u = false ∧ (ran share.rule (whole / 4) ss u).sum + need ≤ whole ∧ whole < (ran share.rule (whole / 4) ss u).sum + parts (whole / 4) ss + need := by
  obtain ⟨had, hasnt⟩ := h
  have no : accepts spare (whole / 4) ss u ≠ true := fun yes => hasnt (.inl yes)
  have short : ¬ (ran spare (whole / 4) ss u).sum + need ≤ whole := fun yes => hasnt (.inr yes)
  have most := ran_spare (whole / 4) ss u
  obtain yes | fits := had
  · exact absurd (accepts_mono _ ss (.inl rfl) yes) no
  · exact ⟨Bool.eq_false_iff.2 no, fits, by omega⟩

/-- Where every check needs at most an equal part, one is accepted, if there is any. -/
theorem accepts_part {limit : Nat} : ∀ (ss : List Step) (u : Used), (∀ s ∈ ss, ∀ c ∈ s.check, c.1 ≤ limit / s.all) → accepts spare limit ss u = false → ∀ s ∈ ss, s.check = none
  | [], _, _, _, _, h => absurd h List.not_mem_nil
  | s :: ss, u, few, no, t, ht => by
    simp only [accepts, Bool.or_eq_false_iff] at no
    have here : s.check = none := by
      cases hc : s.check with
      | none => rfl
      | some c =>
        have fits : c.1 ≤ s.allowed spare limit u := Nat.le_trans (few s (List.mem_cons_self ..) c hc) (Nat.le_trans (Nat.le_max_right _ _) (share_le_spare _ _ _ _ _ 0 0))
        rw [hc, Option.any_some, decide_eq_false_iff_not] at no
        exact absurd fits no.1
    obtain rfl | later := List.mem_cons.1 ht
    · exact here
    · exact accepts_part ss _ (fun s hs => few s (List.mem_cons_of_mem _ hs)) no.2 t later

theorem parts_none {limit : Nat} : ∀ (ss : List Step), (∀ s ∈ ss, s.check = none) → parts limit ss = 0
  | [], _ => rfl
  | s :: ss, h => by
    have rest := parts_none (limit := limit) ss fun s hs => h s (List.mem_cons_of_mem _ hs)
    unfold parts at rest ⊢
    rw [List.map_cons, List.sum_cons, h s (List.mem_cons_self ..), rest]
    rfl

/-- **At a loss some check needs more than an equal part.** -/
theorem lost_part {whole need : Nat} {ss : List Step} {u : Used} (h : Lost whole need ss u) : ¬ ∀ s ∈ ss, ∀ c ∈ s.check, c.1 ≤ whole / 4 / s.all := by
  intro few
  have ⟨no, fits, short⟩ := lost_band h
  rw [parts_none ss (accepts_part ss u few no)] at short
  omega

/-- **Two parts for certain**, where the alternative began with a part of the fast way's limit still there. What pieces were over doesn't matter. -/
theorem two_parts {limit : Nat} (s : Step) (u : Used) (round : s.others < s.all) (room : u.inside + limit / s.all ≤ limit) : 2 * (limit / s.all) ≤ s.allowed spare limit u := by
  have fit : (s.others + 1) * (limit / s.all) ≤ limit := Nat.le_trans (Nat.mul_le_mul_right _ round) (Nat.mul_div_le limit s.all)
  rw [Nat.succ_mul] at fit
  unfold Step.allowed Step.searched spare M186Policy.late Used.sum remaining
  have twice : 2 * s.others * (limit / s.all) = 2 * (s.others * (limit / s.all)) := Nat.mul_assoc ..
  simp only [twice]
  generalize s.others * (limit / s.all) = l at *
  generalize limit / s.all = e at *
  have inside : u.inside + min s.search (max (limit - (u.inside + u.over)) e) ≤ limit := by
    simp only [Nat.max_def, Nat.min_def]
    repeat' split
    all_goals omega
  generalize u.inside + min s.search _ = a at *
  refine Nat.le_trans (Nat.le_min.2 ⟨Nat.le_refl _, ?_⟩) (Nat.le_max_right _ _)
  omega

/-- **With that, a check that isn't accepted needs more than two parts.** For the first found result of a round that is a whole limit below `2 * s.all` times the check, up to rounding: 16 times with 8 alternatives. -/
theorem lost_two {whole need : Nat} {s : Step} {ss : List Step} {u : Used} {c : Nat × Nat} (h : Lost whole need (s :: ss) u) (found : s.check = some c) (round : s.others < s.all) (room : u.inside + whole / 4 / s.all ≤ whole / 4) :
    2 * (whole / 4 / s.all) < c.1 := by
  have no := (lost_band h).1
  simp only [accepts, Bool.or_eq_false_iff, found, Option.any_some, decide_eq_false_iff_not] at no
  exact Nat.lt_of_le_of_lt (two_parts s u round room) (Nat.lt_of_not_le no.1)

end Cleap.Bridge.M228Lost
