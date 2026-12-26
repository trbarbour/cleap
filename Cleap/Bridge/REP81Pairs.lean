import Cleap.Bridge.REP71One

/-!
# Cleap.Bridge.REP81Pairs: what a table has too much, however much it is (step REP81)

doc/TASK-LEAN-AFTER-928.md; doc/NOTE-TWO-SURPLUS-WORDS.md; doc/DESIGN.md D24, D33, Q22. A table that meets the condition of
step REP46 has, without any field `m`, each list over the others. Step REP71 looks at tables with one tail too many. Here
the number is free, and the tails may be any lists, also with a field twice.

* **`spare`**: what is left without `m` when each required list is taken out once. It is computed. `spare_perm`: nothing
  else is lost. **`spare_length`**: for each field there are as many as the table has tails too many.
* **`count_spare`**: without two fields `i` and `j`, a list `v` without repetitions over the others is there `|v| + 2`
  times, and once more for each spare list for `i` that is `v` without `j`.
* **`compatible`**: so the spare lists fit together in pairs: those for `i` without `j` are those for `j` without `i`, each
  as often. That needs two fields only. `two`: the case of two tails too many.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Extra

/-! ## Taking out -/

section Lists

variable {β : Type} [BEq β] [LawfulBEq β]

/-- What is left of `L` when each member of `A` is taken out once. -/
def takeAll : List β → List β → List β
  | [], L => L
  | a :: A, L => takeAll A (L.erase a)

/-- Nothing else is lost, if the members of `A` differ and are all there. -/
theorem takeAll_perm : ∀ {A L : List β}, A.Nodup → (∀ x ∈ A, x ∈ L) → L.Perm (A ++ takeAll A L)
  | [], _, _, _ => .refl _
  | a :: A, L, hn, h => by
    obtain ⟨ha, hn⟩ := List.nodup_cons.mp hn
    have p := take_out (h a List.mem_cons_self)
    refine p.trans (.cons a (takeAll_perm hn fun x hx => ?_))
    exact (List.mem_cons.mp (p.mem_iff.mp (h x (List.mem_cons_of_mem _ hx)))).resolve_left fun e => ha (e ▸ hx)

/-- Lists with each member as often are rearrangements. The core library's proof uses choice. -/
theorem perm_of_count : ∀ {A L : List β}, (∀ x, A.count x = L.count x) → A.Perm L
  | [], [], _ => .refl _
  | [], x :: L, h => by have := h x; rw [List.count_cons_self] at this; cases this
  | a :: A, L, h => by
    have ha : a ∈ L := List.count_pos_iff.mp (by rw [← h a, List.count_cons_self]; exact Nat.succ_pos _)
    have p := take_out ha
    refine .trans (.cons a (perm_of_count fun x => ?_)) p.symm
    have := h x
    rw [p.count_eq, List.count_cons, List.count_cons] at this
    exact Nat.add_right_cancel this

end Lists

/-! ## Spare lists -/

variable {α : Type} [DecidableEq α] {ws : List (List α)} {xs : List α}

/-- **The spare lists for the field `m`**: the tails without `m`, less one of each required list. -/
def spare (ws : List (List α)) (xs : List α) (m : α) : List (List α) := takeAll (targets xs m) (ws.map (without m))

theorem spare_perm (hn : xs.Nodup) (h : Passes ws (wanted xs) xs) {m : α} (hm : m ∈ xs) :
    (ws.map (without m)).Perm (targets xs m ++ spare ws xs m) :=
  takeAll_perm (targets_nodup hn m) (h.onto hn hm)

/-- **For each field there are as many as the table has tails too many.** -/
theorem spare_length (hn : xs.Nodup) (h₂ : 2 ≤ xs.length) (h : Passes ws (wanted xs) xs) {m : α} (hm : m ∈ xs) :
    ws.length = low xs.length + (spare ws xs m).length := by
  rw [← targets_length hn h₂ hm, ← List.length_append, ← (spare_perm hn h hm).length_eq, List.length_map]

/-- **The count without two fields.** -/
theorem count_spare (hn : xs.Nodup) (h : Passes ws (wanted xs) xs) {i j : α} (hi : i ∈ xs) (hj : j ∈ xs) (ne : j ≠ i)
    {v : List α} (hv : v.Nodup) (hs : ∀ x ∈ v, x ∈ xs ∧ x ≠ i ∧ x ≠ j) :
    ((ws.map (without i)).map (without j)).count v = v.length + 2 + ((spare ws xs i).map (without j)).count v := by
  rw [((spare_perm hn h hi).map (without j)).count_eq, List.map_append, List.count_append, targets_count hn hj ne hv hs]

/-- The required lists for `i` without `j` are those for `j` without `i`, each as often. -/
theorem targets_swap (hn : xs.Nodup) {i j : α} (hi : i ∈ xs) (hj : j ∈ xs) (ne : j ≠ i) (v : List α) :
    ((targets xs i).map (without j)).count v = ((targets xs j).map (without i)).count v := by
  -- A list that is there has no repetitions, and only the other fields.
  have good : ∀ {i j : α}, v ∈ (targets xs i).map (without j) → v.Nodup ∧ ∀ x ∈ v, x ∈ xs ∧ x ≠ i ∧ x ≠ j :=
    fun h => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
      obtain ⟨hd, hs⟩ := mem_targets.mp hu
      exact ⟨hd.sublist List.filter_sublist, fun x hx =>
        ⟨(hs x (mem_without.mp hx).1).1, (hs x (mem_without.mp hx).1).2, (mem_without.mp hx).2⟩⟩
  by_cases c : v.Nodup ∧ ∀ x ∈ v, x ∈ xs ∧ x ≠ i ∧ x ≠ j
  · rw [targets_count hn hj ne c.1 c.2, targets_count hn hi ne.symm c.1 fun x hx =>
      ⟨(c.2 x hx).1, (c.2 x hx).2.2, (c.2 x hx).2.1⟩]
  · rw [List.count_eq_zero.mpr fun h => c (good h), List.count_eq_zero.mpr fun h =>
      c ⟨(good h).1, fun x hx => ⟨((good h).2 x hx).1, ((good h).2 x hx).2.2, ((good h).2 x hx).2.1⟩⟩]

/-- **The spare lists fit together in pairs**, with their multiplicities. The tails may be any lists. -/
theorem compatible (hn : xs.Nodup) (h : Passes ws (wanted xs) xs) {i j : α} (hi : i ∈ xs) (hj : j ∈ xs) (ne : j ≠ i) :
    ((spare ws xs i).map (without j)).Perm ((spare ws xs j).map (without i)) := perm_of_count fun v => by
  have both : (ws.map (without i)).map (without j) = (ws.map (without j)).map (without i) := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun w _ => without_comm j i w
  have e := congrArg (List.count v) both
  rw [((spare_perm hn h hi).map (without j)).count_eq, ((spare_perm hn h hj).map (without i)).count_eq,
    List.map_append, List.map_append, List.count_append, List.count_append, targets_swap hn hi hj ne v] at e
  exact Nat.add_left_cancel e

/-- **Two tails too many**: two spare lists for each field. They may be the same, and nothing is said of a tail that has
them all. -/
theorem two (hn : xs.Nodup) (h₂ : 2 ≤ xs.length) (h : Passes ws (wanted xs) xs) (hl : ws.length = low xs.length + 2) {m : α}
    (hm : m ∈ xs) : ∃ p q, spare ws xs m = [p, q] := by
  have e := Nat.add_left_cancel (hl.symm.trans (spare_length hn h₂ h hm))
  match spare ws xs m, e with
  | [p, q], _ => exact ⟨p, q, rfl⟩

/-- A table with some tails added has them as its spare lists, each without the field. -/
theorem spare_added (hn : xs.Nodup) (h₂ : 2 ≤ xs.length) (h : Tight ws xs) (es : List (List α)) {m : α} (hm : m ∈ xs) :
    (spare (es ++ ws) xs m).Perm (es.map (without m)) := by
  obtain ⟨hp, hl⟩ := (tight_iff hn h₂).mp h
  have hs : spare ws xs m = [] := List.eq_nil_of_length_eq_zero (by
    have := spare_length hn h₂ hp hm
    omega)
  have p := spare_perm hn hp hm
  have q := spare_perm hn (hp.mono fun _ => List.mem_append_right es) hm
  rw [hs, List.append_nil] at p
  rw [List.map_append] at q
  exact ((List.perm_append_left_iff _).mp (List.perm_append_comm.trans ((p.symm.append_left _).trans q))).symm

end Cleap.Trace.Obs.FieldsEnv.Extra
