import Cleap.Bridge.REP53Quick

/-!
# Cleap.Bridge.REP79Local: exchange some tails of a family, and check only what they did (step REP79)

doc/TASK-LEAN-AFTER-867.md; doc/DESIGN.md D24, D33, Q22. A family of orders is enough if its tails pass the check `quick` of
step REP53. That check goes through all tails. Here some tails `old` of a list that passes give way to `new`. All others are
*frozen*.

* `exchanged`: the list afterwards.
* `Served`: each `w` of `old` has a tail afterwards that is the same without the field `m`, for each `m`. These are the only
  demands that can be lost. **`Served.quick`**: so the list afterwards passes too.
* `exchange`: `Served`, computed, for new tails that have no field twice. **`exchange_quick`**.
* **`served_of_quick`**: and nothing less will do, if `old` has no field twice.
-/

namespace Cleap.Trace.Obs.FieldsEnv

variable {α : Type} [DecidableEq α] {ws old new : List (List α)} {xs : List α}

/-- The list with `new` in the place of `old`. -/
def exchanged (ws old new : List (List α)) : List (List α) := new ++ ws.filter fun w => !old.contains w

theorem mem_exchanged {w : List α} : w ∈ exchanged ws old new ↔ w ∈ new ∨ w ∈ ws ∧ w ∉ old := by
  unfold exchanged
  rw [List.mem_append, List.mem_filter, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]

/-- What the tails `old` did is done by `vs`. -/
def Served (vs old : List (List α)) (xs : List α) : Prop := ∀ w ∈ old, ∀ m ∈ xs, ∃ v ∈ vs, without m v = without m w

instance (vs old : List (List α)) (xs : List α) : Decidable (Served vs old xs) :=
  inferInstanceAs (Decidable (∀ w ∈ old, ∀ m ∈ xs, ∃ v ∈ vs, without m v = without m w))

/-- The check of step REP53 in words. -/
theorem quick_iff : quick ws xs = true ↔ [] ∈ ws ∧ ∀ m ∈ xs, (∃ w ∈ ws, m ∈ w) ∧
    ∀ u ∈ seqs (without m xs) xs.length, ∃ w ∈ ws, without m w = u := by
  unfold quick quickAt
  rw [Bool.and_eq_true, bare_iff, List.all_eq_true]
  refine and_congr Iff.rfl (forall_congr' fun m => imp_congr Iff.rfl ?_)
  rw [Bool.and_eq_true, fills_iff, List.any_eq_true]
  exact and_congr (exists_congr fun _ => and_congr Iff.rfl List.contains_iff_mem)
    (forall_congr' fun _ => imp_congr Iff.rfl List.mem_map)

/-- **A local exchange.** If a list passes, and what `old` did is done afterwards, the list afterwards passes. The frozen
tails need no other check. -/
theorem Served.quick (h : Served (exchanged ws old new) old xs) (hq : quick ws xs = true) (h₀ : [] ∉ old)
    (two : ∀ m ∈ xs, ∃ x ∈ xs, m ≠ x) : quick (exchanged ws old new) xs = true := by
  obtain ⟨a, b⟩ := quick_iff.mp hq
  -- Each tail stays, or another one is the same without `m`.
  have stand : ∀ m ∈ xs, ∀ w ∈ ws, ∃ v ∈ exchanged ws old new, without m v = without m w := fun m hm w hw =>
    if ho : w ∈ old then h w ho m hm else ⟨w, mem_exchanged.mpr (.inr ⟨hw, ho⟩), rfl⟩
  refine quick_iff.mpr ⟨mem_exchanged.mpr (.inr ⟨a, h₀⟩), fun m hm => ⟨?_, fun u hu => ?_⟩⟩
  · -- A tail with `m` has it also without another field.
    obtain ⟨w, hw, hmw⟩ := (b m hm).1
    obtain ⟨x, hx, ne⟩ := two m hm
    obtain ⟨v, hv, e⟩ := stand x hx w hw
    exact ⟨v, hv, (mem_without.mp (e ▸ mem_without.mpr ⟨hmw, ne⟩)).1⟩
  · obtain ⟨w, hw, e⟩ := (b m hm).2 u hu
    exact (stand m hm w hw).imp fun _ hv => ⟨hv.1, hv.2.trans e⟩

/-- **The check of an exchange**: no new tail has a field twice, the empty tail stays, and what `old` did is done. -/
def exchange (ws old new : List (List α)) (xs : List α) : Bool :=
  new.all (fun v => decide v.Nodup) && !old.contains [] &&
    let vs := exchanged ws old new
    old.all fun w => xs.all fun m => let u := without m w; vs.any fun v => decide (without m v = u)

theorem exchange_iff : exchange ws old new xs = true ↔
    (∀ v ∈ new, v.Nodup) ∧ [] ∉ old ∧ Served (exchanged ws old new) old xs := by
  unfold exchange Served
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_iff, Bool.not_eq_true',
    ← Bool.not_eq_true, List.contains_iff_mem, and_assoc]

/-- An exchange that passes its check gives a list that passes. -/
theorem exchange_quick (h : exchange ws old new xs = true) (hq : quick ws xs = true)
    (two : ∀ m ∈ xs, ∃ x ∈ xs, m ≠ x) : quick (exchanged ws old new) xs = true :=
  let ⟨_, h₀, hs⟩ := exchange_iff.mp h
  hs.quick hq h₀ two

/-- **Nothing less will do**: if the list afterwards passes, what `old` did is done. -/
theorem served_of_quick (hq : quick (exchanged ws old new) xs = true) (ho : ∀ w ∈ old, w.Nodup ∧ ∀ x ∈ w, x ∈ xs) :
    Served (exchanged ws old new) old xs := fun w hw m hm => by
  obtain ⟨hn, hin⟩ := ho w hw
  have sub : ∀ x ∈ without m w, x ∈ without m xs := fun x hx =>
    mem_without.mpr ⟨hin x (mem_without.mp hx).1, (mem_without.mp hx).2⟩
  have nd : (without m w).Nodup := hn.filter _
  exact ((quick_iff.mp hq).2 m hm).2 _ (mem_seqs_of nd sub
    (Nat.le_trans (length_le_of_nodup nd fun x hx => (mem_without.mp (sub x hx)).1) (Nat.le_refl _)))

end Cleap.Trace.Obs.FieldsEnv
