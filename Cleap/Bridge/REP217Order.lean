import Cleap.Bridge.REP175Lists
import Cleap.Bridge.REP195Orders

/-!
# Cleap.Bridge.REP217Order: a pattern in any order of its lists and fields (step REP217)

doc/trace/REP217.md; results in doc/reports/REPORT-REP217.md. A pattern says for each field which of four absent lists have it. Most proofs
start from one order of the lists and the fields. **`no_order`**: if no table has absent lists with the pattern in one order, then none has them in
another order. `arranged` is the check. Step REP208 has the same argument for its group of classes.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Orders

open Rest.Lists (mask pattern Extras)

/-- The pattern with the lists in another order. -/
def turned (s : List Nat) (ms : List (List Bool)) : List (List Bool) := ms.map fun m => s.map fun j => m.getD j false

/-- Whether the second list is the first one in some order. -/
def rearranged {β : Type} [DecidableEq β] : List β → List β → Bool
  | [], l => l.isEmpty
  | x :: xs, l => decide (x ∈ l) && rearranged xs (l.erase x)

theorem rearranged_perm {β : Type} [DecidableEq β] : ∀ {xs l : List β}, rearranged xs l = true → xs.Perm l
  | [], _, h => List.isEmpty_iff.mp h ▸ .nil
  | x :: _, _, h =>
    have ⟨m, h⟩ := Bool.and_eq_true_iff.mp h
    ((rearranged_perm h).cons x).trans (Extra.take_out (of_decide_eq_true m)).symm

/-- **Is it the pattern `F`**, in any order of the fields and the four lists? -/
def arranged (F ms : List (List Bool)) : Bool := (orders [0, 1, 2, 3]).any fun s => rearranged F (turned s ms)

/-- The fields can be put in any order of their images. -/
theorem of_map {β γ : Type} [DecidableEq β] [DecidableEq γ] {f : β → γ} : ∀ {l : List γ} {xs : List β}, l.Perm (xs.map f) →
    ∃ ys : List β, ys.Perm xs ∧ ys.map f = l
  | [], xs, p => ⟨[], by rw [List.map_eq_nil_iff.mp p.symm.eq_nil], rfl⟩
  | b :: l, xs, p => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (p.mem_iff.mp (.head _))
    have q := Extra.take_out hx
    obtain ⟨ys, p', e⟩ := of_map (p.trans (q.map f)).cons_inv
    exact ⟨x :: ys, (p'.cons x).trans q.symm, by rw [List.map_cons, e]⟩

/-- **One order is enough.** -/
theorem no_order {F : List (List Bool)} {α : Type} [DecidableEq α] {ws rs : List (List α)} {xs ys : List α}
    (no : ∀ (rs' : List (List α)) (zs : List α), Extras ws xs rs' → rs'.length = 4 → (∀ r ∈ rs', r ∈ rs) → zs.Perm xs → pattern zs rs' ≠ F)
    (E : Extras ws xs rs) (h₄ : rs.length = 4) (hy : ys.Perm xs) : arranged F (pattern ys rs) ≠ true := fun h => by
  obtain ⟨s, hs, h⟩ := List.any_eq_true.mp h
  have ps : ∀ s ∈ orders [0, 1, 2, 3], rearranged s [0, 1, 2, 3] = true := by decide +kernel
  have p : rs.Perm (s.map fun j => rs.getD j []) := by
    have q := (rearranged_perm (ps s hs)).map fun j => rs.getD j []
    have all : [0, 1, 2, 3].map (fun j => rs.getD j []) = rs := match rs, h₄ with
      | [_, _, _, _], _ => rfl
    exact all ▸ q.symm
  have e : turned s (pattern ys rs) = pattern ys (s.map fun j => rs.getD j []) := by
    unfold turned pattern
    rw [List.map_map]
    refine List.map_congr_left fun x _ => ?_
    show s.map _ = (s.map _).map _
    rw [List.map_map]
    exact List.map_congr_left fun j _ => mask_bit rs x j
  obtain ⟨zs, q, e'⟩ := of_map (e ▸ rearranged_perm h)
  exact no _ zs (E.perm p) (p.length_eq ▸ h₄) (fun r hr => p.mem_iff.mpr hr) (q.trans hy) e'

end Cleap.Trace.Obs.FieldsEnv.Orders
