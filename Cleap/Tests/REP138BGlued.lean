import Cleap.Bridge.REP137Minority
import Cleap.Bridge.REP138Slots
import Cleap.Tests.REP139Classes
import Cleap.Tests.REP140Seven

/-!
# Cleap.Tests.REP138BGlued: three tails too many are three lists (step REP138B)

This joins steps REP137, REP138, REP139 and REP140, each of which takes what the others prove as a premise. Results in
doc/reports/REPORT-REP138B.md.

* **`glued`**: tails for seven fields that meet the condition of step REP46, three more than the least number. What is left
  over without each field comes from three lists. No premise is left.
* **`surplus`**: these three account for the surplus.
* **`seven_kind`**: any 1,960 tails are of one of the kinds of step REP140.
* **`next_bound`**: if no table for the fields `0` to `6` is a `Kind`, then seven fields need 6,400 orders. Step REP140 has this
  with a second premise, `glue`.
-/

namespace Cleap.Tests.REP138B

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest
open Cleap.Trace.Obs.Coins.Any.Chain (Order Decides)
open Extra (spare clean)

section
variable {α : Type} [DecidableEq α] {ws : List (List α)} {xs : List α} {P : α → List (List α)}

/-! ## The premises of one step from the results of another -/

/-- The spare lists of a table with three tails too many are triples in the sense of step REP137. -/
theorem triples (hn : xs.Nodup) (h₂ : 2 ≤ xs.length) (h : More 3 ws xs) : Minority.Parts₃ (spare ws xs) xs := by
  obtain ⟨three, fit⟩ := spare_fit h hn h₂
  have tail {m : α} (hm : m ∈ xs) {v : List α} (hv : v ∈ spare ws xs m) : ∃ w ∈ ws, without m w = v :=
    List.mem_map.mp ((Extra.spare_perm hn h.passes hm).mem_iff.mpr (List.mem_append_right _ hv))
  refine ⟨three, fun m hm v hv => ?_, fun m hm v hv x hx => ?_, fit⟩
  · obtain ⟨w, hw, rfl⟩ := tail hm hv
    exact (h.nodup w hw).sublist List.filter_sublist
  · obtain ⟨w, hw, rfl⟩ := tail hm hv
    exact ⟨h.over w hw x (mem_without.mp hx).1, (mem_without.mp hx).2⟩

/-- Four classes are the same thing in steps REP137 and REP139. -/
theorem four_iff {q₁ q₂ q₃ q₄ : α × α} : Present.Four P xs q₁ q₂ q₃ q₄ ↔ Minority.Four P xs q₁ q₂ q₃ q₄ :=
  ⟨fun h => ⟨h.varies, h.apart⟩, fun h => ⟨h.varies, h.apart⟩⟩

/-- **The premise of step REP139**, from step REP137. -/
theorem sorted (h : Minority.Parts₃ P xs) (hn : xs.Nodup) (h₇ : 7 ≤ xs.length) : Present.Sorted P xs where
  trans _ _ _ a b := Minority.linked_trans h hn h₇ a b
  cover _ _ _ _ F := Minority.four_cover h (four_iff.mp F)

/-- **The premise of step REP138**, from step REP137. -/
theorem assigned {f : α × α → Fin 3} (h : Minority.Parts₃ P xs) (S : Minority.Slots P xs f) : ThreeExtra.Assigned P xs f :=
  fun _ hm q r sq sr hq hr => (Minority.meets_iff h hm sq sr).symm.trans
    (S.iff q r ((Minority.meets_iff h hm sq sq).mpr hq) ((Minority.meets_iff h hm sr sr).mpr hr))

/-! ## The join -/

/-- **Three tails too many are three lists**, for seven fields. The lists are computed. -/
theorem glued (hn : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (h : More 3 ws xs) :
    let P := spare ws xs
    Glues P xs (ThreeExtra.glue₃ P xs (Minority.slot P xs)) := by
  intro P
  have T : Minority.Parts₃ P xs := triples hn (by omega) h
  have no := REP139.no_four hn h₇ all h.passes (sorted T hn (by omega))
  have S := Minority.slots_of T hn (by omega) fun q₁ q₂ q₃ q₄ F => no ⟨q₁, q₂, q₃, q₄, four_iff.mpr F⟩
  have T' : ThreeExtra.Parts₃ P xs := ⟨T.three, T.nodup, T.over, T.agree⟩
  have A := assigned T S
  exact ⟨(ThreeExtra.glue₃_nodup hn (by omega) T' A).2, fun m hm => (ThreeExtra.glue₃_fits hn (by omega) T' A m hm).symm⟩

/-- **These three lists account for the surplus.** -/
theorem surplus (hn : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (h : More 3 ws xs) :
    ∃ p q r : List α, Glues (spare ws xs) xs [p, q, r] ∧ Surplus ws xs [p, q, r] :=
  ⟨_, _, _, glued hn h₇ all h, (glued hn h₇ all h).surplus h hn⟩

end

/-! ## Any 1,960 tails -/

/-- **Any 1,960 tails that are enough for seven fields**: once they are clean, they are of one of the kinds of step REP140. -/
theorem seven_kind {ws : List (List (Fin 7))} (h : Passes ws (wanted (digits 7)) (digits 7)) (hl : ws.length = 1960) :
    ∃ a b c, Kind (ws.map (clean (digits 7))) (digits 7) a b c :=
  have ⟨_, _, _, G, _⟩ := surplus (List.nodup_finRange 7) List.length_finRange List.mem_finRange (REP140.spares h hl).1
  REP140.seven h hl ⟨_, _, _, G⟩

/-- **What 6,400 orders need**: only that no table for the fields `0` to `6` is a `Kind`. -/
theorem next_bound {c : Ty} {F : List (Order c)} (h : (Leaf.all c).length = 7) (none : ∀ ws p q r, ¬ Kind ws (digits 7) p q r)
    (hd : Decides F) : 6400 ≤ F.length := by
  refine REP140.next_bound h (fun ws xs hn h₇ M => ?_) none hd
  have all : ∀ x, x ∈ xs := fun x => Decidable.byContradiction fun no => by
    have := length_le_of_nodup (List.nodup_cons.mpr ⟨no, hn⟩) fun y _ => y.mem_all
    rw [List.length_cons, h₇, h] at this
    exact absurd this (by decide)
  obtain ⟨p, q, r, G, _⟩ := surplus hn h₇ all M
  exact ⟨p, q, r, G⟩

end Cleap.Tests.REP138B

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP138B.triples' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP138B.triples
/-- info: 'Cleap.Tests.REP138B.four_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP138B.four_iff
/-- info: 'Cleap.Tests.REP138B.sorted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP138B.sorted
/-- info: 'Cleap.Tests.REP138B.assigned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP138B.assigned
/-- info: 'Cleap.Tests.REP138B.glued' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP138B.glued
/-- info: 'Cleap.Tests.REP138B.surplus' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP138B.surplus
/-- info: 'Cleap.Tests.REP138B.seven_kind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP138B.seven_kind
/-- info: 'Cleap.Tests.REP138B.next_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP138B.next_bound
