import Cleap.Bridge.REP141Faces
import Cleap.Tests.REP127Single
import Cleap.Tests.REP128Six

/-!
# Cleap.Tests.REP141Places: a list that is alone in a face, by its places (step REP141)

doc/TASK-LEAN-AFTER-1258.md; results in doc/reports/REPORT-REP141.md. A table for seven fields has three absent extra lists.
Without some field only one of them is left. The pairs of the table put the six other fields in an order.

* **`alone`**: a list of four, five or six fields has in this order the places of one of the 3, 14 or 21 lists of steps REP121,
  REP127 and REP128. Nothing is assumed of the two others. `count`: these are 38 of the 1,800 lists.
-/

namespace Cleap.Tests.REP141

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest
open Absent (Word pos)

/-- The 38 lists of the three steps, by places. -/
def places : List Word := REP121.possible ++ (REP127.five ++ REP128.six)

/-- **The one list that is left without `x`.** The pairs of the table order the other fields as `ys`. -/
theorem alone {α : Type} [DecidableEq α] {ws : List (List α)} {xs p q r a : List α} {x : α} (h : Absent₃ ws xs p q r)
    (hx : xs.Nodup) (h₇ : xs.length = 7) (mx : x ∈ xs) (e : left x [p, q, r] = [a]) (h₄ : 4 ≤ a.length) :
    ∃ ys : List α, ys.Perm (without x xs) ∧ Runs ws ys ∧ (a.map fun y => pos y ys) ∈ places := by
  have ha := mem_left.mp (e ▸ List.mem_cons_self : a ∈ left x [p, q, r])
  have c := h.clean a ha.1
  have S := h.surplus.face hx (fun b hb => (h.clean b hb).2) x
  rw [e] at S
  have h₆ : (without x xs).length = 6 := by have := without_length hx mx; exact show (without x xs).length = 6 by omega
  have oa : ∀ y ∈ a, y ∈ without x xs := fun y hy => mem_without.mpr ⟨c.2 y hy, fun (e : y = x) => ha.2 (e ▸ hy)⟩
  obtain ⟨ys, hp, R, vs, K⟩ := Single.ranked_of S (hx.sublist List.filter_sublist) h₆ (mem_keep.mpr ⟨h.empty, nofun⟩)
    (h.distinct.sublist List.filter_sublist) c.1 oa h₄ fun hw => h.absent a ha.1 (mem_keep.mp hw).1
  refine ⟨ys, hp, R.imp fun h => (mem_keep.mp h).1, ?_⟩
  have my : ∀ y ∈ a, y ∈ ys := fun y hy => hp.mem_iff.mpr (oa y hy)
  have hd : (a.map fun y => pos y ys).Nodup := nodup_map c.1 fun y hy z hz => Absent.pos_inj (my y hy) (my z hz)
  have ho : ∀ i ∈ a.map (fun y => pos y ys), i ∈ List.range 6 := fun i hi => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hi
    exact List.mem_range.mpr (h₆ ▸ hp.length_eq ▸ Single.pos_lt (my y hy))
  have len : (a.map fun y => pos y ys).length = a.length := List.length_map _
  have le : a.length ≤ 6 := h₆ ▸ length_le_of_nodup c.1 oa
  have : a.length = 4 ∨ a.length = 5 ∨ a.length = 6 := by omega
  rcases this with l | l | l
  · exact List.mem_append_left _ (REP121.ranked_four K hd ho (len.trans l))
  · exact List.mem_append_right _ (List.mem_append_left _ (REP127.ranked_five K hd ho (len.trans l)))
  · exact List.mem_append_right _ (List.mem_append_right _ (REP128.ranked_six K hd ho (len.trans l)))

theorem count : places.length = 38 ∧ places.Nodup ∧
    ((seqs (List.range 6) 6).filter fun w => Nat.ble 4 w.length).length = 1800 := by decide +kernel

end Cleap.Tests.REP141

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP141.alone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP141.alone
/-- info: 'Cleap.Tests.REP141.count' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP141.count
