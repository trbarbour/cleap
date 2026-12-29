import Cleap.Tests.REP112Four
import Cleap.Bridge.REP141Faces

/-!
# Cleap.Tests.REP148Charge: what three extra lists with four common fields must weigh (step REP148)

doc/TASK-LEAN-AFTER-1314.md; results in doc/reports/REPORT-REP148.md. A table for the fields `0` to `6` has three absent extra
lists. Each has the fields `1`, `2`, `3` and `4`, and none has `5`. So four faces are tight, and the template `early` of step
REP94 is in the table.

The *charge* of a list is what it weighs with the weights of step REP112, with the opposite sign.

* **`gap`**: without `5`, all demands together weigh exactly 4,242 more than the template. **`gap_late`**: the same without `1`
  for `late`. `range`: each such list has a charge from 0 to 2,020. 984 lists have one, and both ends are reached.
* `balance_charge`: this gap is a lower bound for all charges together, for any number of extra lists.
* **`Early.charges`**: so the three together have a charge of 4,242 or more, and each one has 202 or more.
-/

namespace Cleap.Tests.REP148

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest
open Cleap.Trace.Obs.FieldsEnv.Absent (Word Kind Upto)
open Cleap.Tests.REP94 (early late words flip)
open Cleap.Tests.REP112 (weights turned noFive noOne missing Good)

/-! ## The gap -/

/-- What a list weighs, with the opposite sign. -/
def charge (v : Word) : Int := -weigh weights noFive v

/-- The fields that each list has. -/
def four : List Nat := [1, 2, 3, 4]

/-- The lists without `5` that have the four fields. -/
def long : List Word := (seqs noFive 6).filter fun v => four.all fun c => v.any (Nat.beq c)

/-- By how much the demands weigh more than the known tails. -/
def surplus (forced : List Word) (ys : List Nat) (y : Nat → Word → Int) : Int := load y ys - total (weigh y ys) (keep ys forced)

/-- **The exact gap.** -/
theorem gap : surplus (words [] early) noFive weights = 4242 := by decide +kernel

theorem gap_late : surplus (words [] late) noOne turned = 4242 := by decide +kernel

/-- **The charges.** -/
theorem range : long.length = 984 ∧ (long.all fun v => decide (0 ≤ charge v) && decide (charge v ≤ 2020)) = true ∧
    (long.any fun v => decide (charge v = 0)) = true ∧ (long.any fun v => decide (charge v = 2020)) = true := by decide +kernel

theorem mem_long {v : Word} : v ∈ long ↔ (v.Nodup ∧ ∀ x ∈ v, x ∈ noFive) ∧ ∀ c ∈ four, c ∈ v := by
  unfold long
  rw [List.mem_filter, List.all_eq_true]
  refine and_congr ⟨fun h => ⟨nodup_of_mem_seqs h, of_mem_seqs h⟩, fun h => mem_seqs_of h.1 h.2 ?_⟩ ?_
  · exact length_le_of_nodup (xs := noFive) h.1 h.2
  · refine forall_congr' fun c => imp_congr Iff.rfl (List.any_eq_true.trans ⟨fun ⟨x, hx, e⟩ => ?_, fun h => ?_⟩)
    · exact Nat.eq_of_beq_eq_true e ▸ hx
    · exact ⟨c, h, Nat.beq_refl c⟩

theorem charge_range {v : Word} (h : v ∈ long) : 0 ≤ charge v ∧ charge v ≤ 2020 :=
  (Bool.and_eq_true_iff.mp (List.all_eq_true.mp range.2.1 v h)).imp of_decide_eq_true of_decide_eq_true

/-! ## The balance -/

/-- **The extra lists carry the gap.** The tails `R` that aren't known weigh nothing or less. -/
theorem balance_charge {ws rs F R : List Word} {xs : List Nat} {y : Nat → Word → Int} (S : Surplus ws xs rs)
    (p : ws.Perm (F ++ R)) (rest : ∀ v ∈ R, weigh y xs v ≤ 0) :
    load y xs - total (weigh y xs) F ≤ total (fun v => -weigh y xs v) rs := by
  have b := S.balance y
  rw [total_perm p, total_append] at b
  have h₁ := total_le rest
  have h₂ : total (fun v => -weigh y xs v) rs + total (weigh y xs) rs = 0 := by
    rw [← total_add, total_congr (g := fun _ => 0) fun v _ => Int.add_left_neg _, total_zero]
  rw [Int.zero_mul] at h₁
  omega

/-! ## Three lists with four common fields -/

/-- **The situation**: three absent extra lists, all with `1`, `2`, `3` and `4` and without `5`, in a table with the template
`early`. -/
structure Early (ws : List Word) (p q r : Word) : Prop where
  table : Absent₃ ws (Upto 6) p q r
  template : ∀ v ∈ words [] early, v ∈ ws
  common : ∀ a ∈ [p, q, r], ∀ c ∈ four, c ∈ a
  free : ∀ a ∈ [p, q, r], 5 ∉ a

namespace Early

variable {ws : List Word} {p q r : Word} (h : Early ws p q r)
include h

theorem in_long {a : Word} (ha : a ∈ [p, q, r]) : a ∈ long := by
  have c := h.table.clean a ha
  refine mem_long.mpr ⟨⟨c.1, fun x hx => ?_⟩, h.common a ha⟩
  have : ∀ x ∈ Upto 6, x ≠ 5 → x ∈ noFive := by decide
  exact this x (c.2 x hx) fun e => h.free a ha (e ▸ hx)

/-- The face without a field that all three lists have is tight. -/
theorem tight {c : Nat} (hc : c ∈ Upto 6) (all : ∀ a ∈ [p, q, r], c ∈ a) :
    Tight (keep (without c (Upto 6)) ws) (without c (Upto 6)) :=
  (face_tight h.table.surplus (Absent.range_nodup 7) h.table.empty (fun a ha => (h.table.clean a ha).2)
    ((by decide : ∀ c ∈ Upto 6, 2 ≤ (without c (Upto 6)).length) c hc)).mpr all

/-- **The three together have a charge of 4,242 or more.** -/
theorem sum : 4242 ≤ charge p + charge q + charge r := by
  have hs := h.template
  have ht : ∀ c ∈ missing early, Tight (keep (without c (Upto 6)) ws) (without c (Upto 6)) := fun c hc =>
    h.tight ((by decide : ∀ c ∈ missing early, c ∈ Upto 6) c hc) fun a ha => h.common a ha c hc
  have hk : early ∈ [early, late] := List.mem_cons_self
  have g := REP112.early_good
  have hyx : ∀ x ∈ noFive, x ∈ Upto 6 := by decide
  have S := h.table.surplus
  have S' := S.keep (Absent.range_nodup 7) (by decide : noFive.Nodup) hyx
  have e : keep noFive [p, q, r] = [p, q, r] := List.filter_eq_self.mpr fun a ha =>
    List.all_eq_true.mpr fun x hx => decide_eq_true ((mem_long.mp (h.in_long ha)).1.2 x hx)
  rw [e] at S'
  have hF : (keep noFive (words [] early)).Nodup :=
    (Absent.fresh_iff (REP112.templates early hk).1).1.sublist List.filter_sublist
  obtain ⟨R, P⟩ := Extra.cover_perm (L := keep noFive ws) hF fun v hv =>
    mem_keep.mpr ⟨hs v (mem_keep.mp hv).1, (mem_keep.mp hv).2⟩
  have b := balance_charge (y := weights) S' P fun v hv => ?_
  · have gap : load weights noFive - total (weigh weights noFive) (keep noFive (words [] early)) = 4242 := gap
    rw [gap] at b
    have b : 4242 ≤ charge p + (charge q + (charge r + 0)) := b
    omega
  · have hvW := P.mem_iff.mpr (List.mem_append_right _ hv)
    obtain ⟨hvw, hvy⟩ := mem_keep.mp hvW
    refine (g.bound v (mem_seqs_of (S.nodup v hvw) hvy (length_le_of_nodup (xs := noFive) (S.nodup v hvw) hvy)) fun c hc =>
      Decidable.byContradiction fun no => ?_).2
    have hvF := REP112.forced_only hk hs ht hvw (S.over v hvw) hc no
    have d := P.nodup_iff.mp (h.table.distinct.sublist List.filter_sublist)
    exact (List.nodup_append.mp d).2.2 v (mem_keep.mpr ⟨hvF, hvy⟩) v hv rfl

/-- **So each of them has 202 or more.** -/
theorem charges : 4242 ≤ charge p + charge q + charge r ∧ ∀ a ∈ [p, q, r], 202 ≤ charge a ∧ charge a ≤ 2020 := by
  have s := h.sum
  have b {a : Word} (ha : a ∈ [p, q, r]) := charge_range (h.in_long ha)
  have b₁ := b (.head _)
  have b₂ := b (.tail _ (.head _))
  have b₃ := b (.tail _ (.tail _ (.head _)))
  refine ⟨s, fun a ha => ?_⟩
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨by omega, b₁.2⟩
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨by omega, b₂.2⟩
  · cases List.mem_singleton.mp ha; exact ⟨by omega, b₃.2⟩

end Early

end Cleap.Tests.REP148
