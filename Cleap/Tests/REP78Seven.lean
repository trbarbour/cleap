import Cleap.Bridge.REP78Word
import Cleap.Tests.REP62Six
import Cleap.Tests.REP68Six

/-!
# Cleap.Tests.REP78Seven: seven shared fields need at least 6,397 orders (step REP78)

doc/TASK-LEAN-AFTER-867.md; results in doc/reports/REPORT-REP78.md. Step REP62 has no normal tight table for seven letters
or more, step REP61 brings each tight table into normal form, and step REP68 allows any orders.

* **`none`**, **`one_more`**: seven fields or more have no tight table, so a table that meets the condition of step REP46 has
  a tail more than the bound, 1,958 for seven. Nothing is assumed about the order of the pairs, or about which tail is the
  extra one.
* **`above`**, **`seven_lower`**: this counts at the places where seven fields or more are left. For seven fields that is
  one place, before any field is asked for. So 6,396 + 1 = 6,397 orders are needed, whatever orders they are.
* **`nothing_gained`**, `repeated`: orders that say the same count once, and a family with two of them needs 6,398.
* Controls: `six_reached`: with six fields nothing is added, and the bound is reached. `no_empty`: the premise about the
  empty tail is needed to go from words to lists. `one_place`: with eight fields nine places count.
-/

namespace Cleap.Tests.REP78Seven

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.Coins.Any.Chain

attribute [-instance] Fin.instLinearOrderPackage

/-! ## One table -/

section Table

variable {α : Type} [DecidableEq α] {ws : List (List α)} {xs : List α}

/-- **No tight table for seven fields or more.** -/
theorem none (hx : xs.Nodup) (h₇ : 7 ≤ xs.length) : ¬ Tight ws xs :=
  none_of_normal hx fun _ => REP62Six.no_seven hx h₇

/-- What is known of the size of a table for `k` fields that are left. -/
def bound (k : Nat) : Nat := if 7 ≤ k then low k + 1 else low k

theorem one_more (hx : xs.Nodup) (h : Passes ws (wanted xs) xs) : bound xs.length ≤ ws.length := by
  unfold bound
  by_cases h₇ : 7 ≤ xs.length
  · rw [ite_eq_left h₇]
    exact above_low hx (Nat.le_trans (by decide) h₇) (fun _ => REP62Six.no_seven hx h₇) h
  · rw [ite_eq_right h₇]
    exact h.length hx

theorem bound_seven : bound 7 = 1958 := by decide +kernel

end Table

/-! ## All places -/

section Orders

variable {c : Ty} {F : List (Order c)}

/-- **The bound for any orders and any number of fields.** -/
theorem above (hd : Decides F) : total bound (Leaf.all c).length ≤ F.length := least_by (fun _ _ => one_more) hd

theorem totals : total low 7 = 6396 ∧ total bound 7 = 6397 := by decide +kernel

/-- **Seven fields need at least 6,397 orders**, of whatever kind. -/
theorem seven_lower (h : (Leaf.all c).length = 7) (hd : Decides F) : 6397 ≤ F.length := by
  have := above hd
  rwa [h, totals.2] at this

/-- A list with the tidy forms of a family that decides, decides as well. -/
theorem decides_same {G : List (Order c)} (hG : ∀ o ∈ F, tidy o ∈ G.map tidy) (hd : Decides F) : Decides G :=
  decides_tidy.mpr (decides_mono (fun _ ho => by
    obtain ⟨o, h₁, rfl⟩ := List.mem_map.mp ho
    exact hG o h₁) (decides_tidy.mp hd))

/-- **Nothing is gained by asking twice.** Orders that say the same count once, whatever list `G` has them all. -/
theorem nothing_gained {G : List (Order c)} (h : (Leaf.all c).length = 7) (hG : ∀ o ∈ F, tidy o ∈ G.map tidy)
    (hd : Decides F) : 6397 ≤ G.length :=
  seven_lower h (decides_same hG hd)

/-- So with two orders that say the same a family needs one more. -/
theorem repeated {p q : List (Order c)} {o o' : Order c} (h : (Leaf.all c).length = 7) (e : tidy o = tidy o')
    (ho : o' ∈ p ++ q) (hd : Decides (p ++ o :: q)) : 6398 ≤ (p ++ o :: q).length := by
  have := nothing_gained (G := p ++ q) h (fun x hx => ?_) hd
  · rw [List.length_append, List.length_cons]
    rw [List.length_append] at this
    exact Nat.succ_le_succ this
  · rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_map_of_mem (List.mem_append_left _ hx)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact e ▸ List.mem_map_of_mem ho
      · exact List.mem_map_of_mem (List.mem_append_right _ hx)

end Orders

/-! ## Controls -/

/-- **Six fields**: nothing is added, and the bound is reached, by the 1,099 orders of step REP53. -/
theorem six_reached {c : Ty} (h : (Leaf.all c).length = 6) : total bound 6 = 1099 ∧
    Decides (family REP53Six.candidate c) ∧ (family REP53Six.candidate c).length = 1099 :=
  ⟨by decide +kernel, REP68Six.candidate_decides (Nat.le_of_eq h), REP53Six.counts h⟩

/-- One place counts for seven fields, and nine for eight: before any field, and after each one. -/
theorem one_place : total bound 7 = total low 7 + 1 ∧ total bound 8 = total low 8 + 9 := by decide +kernel

/-- `1`, `2`, `3`, `123` and `321`. -/
def odd : List (List (Fin 3)) := [[0], [1], [2], [0, 1, 2], [2, 1, 0]]

/-- **The empty tail is a premise of its own.** Erasing any field from `odd` gives each word over the others once, as step
REP62 asks. But `odd` hasn't the empty tail, so it isn't a table of step REP61. -/
theorem no_empty : Search.Tight (digits 3) (· ∈ odd) ∧ odd.length = low 3 ∧ ¬ Tight odd (digits 3) := by
  have one : ∀ m ∈ digits 3, ∀ w ∈ odd, ∀ v ∈ odd, without m w = without m v → w = v := by decide +kernel
  refine ⟨⟨by decide +kernel, fun m hm u hu hin => ?_, fun m hm w v hw hv => one m hm w hw v hv⟩, by decide +kernel,
    fun h => absurd h.empty (by decide +kernel)⟩
  have : ∀ m ∈ digits 3, ∀ u ∈ seqs (without m (digits 3)) 3, ∃ w ∈ odd, without m w = u := by decide +kernel
  have hin' : ∀ x ∈ u, x ∈ without m (digits 3) := fun x hx => mem_without.mpr (hin x hx)
  exact this m hm u (mem_seqs_of hu hin' (length_le_of_nodup hu fun x _ => List.mem_finRange x))

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP78Seven.seven_lower' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms seven_lower
/-- info: 'Cleap.Tests.REP78Seven.nothing_gained' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms nothing_gained
/-- info: 'Cleap.Tests.REP78Seven.repeated' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms repeated
/-- info: 'Cleap.Tests.REP78Seven.no_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_empty

end Cleap.Tests.REP78Seven
