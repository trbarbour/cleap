import Cleap.Bridge.REP71One

/-!
# Cleap.Bridge.REP84Faces: tails too many, on some of the fields (step REP84)

doc/TASK-LEAN-AFTER-928.md; doc/DESIGN.md D24, D33, Q22. A table has *the surplus* `rs` if its tails without any field
`m` are the lists over the other fields, once each, and those of `rs` without `m` once more. The brief has two lists `p`
and `q` in place of `rs`. Nothing here needs that there are two, so `rs` is any list of lists. Nobody says that they are
in the table.

* **`Surplus.keep`**: leave out all tails with a field that isn't in `ys`, whole. The rest is a table for `ys`, and its
  surplus are the lists of `rs` over `ys`. `Surplus.size`: so its size is known.
* `Surplus.tight`, `Surplus.oneMore`: no list left means a tight table, and one a table with one tail too many. Its
  extra list is that one.
* **`face_tight`**: without the field `x`, the table is tight exactly if all lists of the surplus have `x`.
* `Surplus.passes_iff`: a table with a surplus meets the condition of step REP46 exactly if it has the empty tail.
* **`Surplus.erase`**: a tail that is in the surplus can be left out, and the surplus loses it. **`erase_iff`**: with
  two lists and five fields or more, only such a tail can.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Rest

open Cleap.Trace.Obs.FieldsEnv.Extra (mem_targets targets_nodup targets_length take_out same_perm OneMore extra
  once_of_map distinct_of_map)

variable {α : Type} [DecidableEq α]

/-- **A table with the surplus `rs`.** Its tails, and the lists of `rs`, have no repetitions and only the fields. -/
structure Surplus (ws : List (List α)) (xs : List α) (rs : List (List α)) : Prop where
  nodup : ∀ w ∈ ws, w.Nodup
  over : ∀ w ∈ ws, ∀ x ∈ w, x ∈ xs
  all : ∀ m ∈ xs, (ws.map (without m)).Perm (rs.map (without m) ++ Extra.targets xs m)

variable {ws rs : List (List α)} {xs ys : List α}

/-! ## Fewer fields -/

theorem keep_cons (ys w : List α) (ws : List (List α)) :
    keep ys (w :: ws) = if ∀ x ∈ w, x ∈ ys then w :: keep ys ws else keep ys ws := by
  unfold keep
  rw [List.filter_cons]
  by_cases h : ∀ x ∈ w, x ∈ ys
  · rw [ite_eq_left h, ite_eq_left (List.all_eq_true.mpr fun x hx => decide_eq_true (h x hx))]
  · rw [ite_eq_right h, ite_eq_right fun a => h fun x hx => of_decide_eq_true (List.all_eq_true.mp a x hx)]

theorem keep_perm {vs : List (List α)} (h : ws.Perm vs) : (keep ys ws).Perm (keep ys vs) := h.filter _

theorem keep_append (ws vs : List (List α)) : keep ys (ws ++ vs) = keep ys ws ++ keep ys vs := List.filter_append ..

/-- To leave out whole tails, and to erase a field that stays, can be done in any order. -/
theorem keep_map {m : α} (hm : m ∈ ys) : ∀ ws : List (List α),
    keep ys (ws.map (without m)) = (keep ys ws).map (without m)
  | [] => rfl
  | w :: ws => by
    rw [List.map_cons, keep_cons, keep_cons, keep_map hm ws]
    have : (∀ x ∈ without m w, x ∈ ys) ↔ ∀ x ∈ w, x ∈ ys := by
      constructor
      · intro h x hx
        by_cases e : x = m
        · exact e ▸ hm
        · exact h x (mem_without.mpr ⟨hx, e⟩)
      · exact fun h x hx => h x (mem_without.mp hx).1
    by_cases h : ∀ x ∈ w, x ∈ ys
    · rw [ite_eq_left h, ite_eq_left (this.mpr h)]; rfl
    · rw [ite_eq_right h, ite_eq_right fun a => h (this.mp a)]

/-- Each demand of the smaller table is one of the larger, once. -/
theorem keep_targets (hn : xs.Nodup) (hy : ys.Nodup) (hs : ∀ y ∈ ys, y ∈ xs) (m : α) :
    (keep ys (Extra.targets xs m)).Perm (Extra.targets ys m) :=
  same_perm (targets_nodup hy m) ((targets_nodup hn m).sublist List.filter_sublist) fun u => by
    rw [mem_keep, mem_targets, mem_targets]
    exact ⟨fun ⟨⟨h, a⟩, b⟩ => ⟨h, fun x hx => ⟨b x hx, (a x hx).2⟩⟩,
      fun ⟨h, a⟩ => ⟨⟨h, fun x hx => ⟨hs x (a x hx).1, (a x hx).2⟩⟩, fun x hx => (a x hx).1⟩⟩

/-- **On fewer fields the surplus is what lies over them.** -/
theorem Surplus.keep (h : Surplus ws xs rs) (hn : xs.Nodup) (hy : ys.Nodup) (hs : ∀ y ∈ ys, y ∈ xs) :
    Surplus (keep ys ws) ys (keep ys rs) where
  nodup w hw := h.nodup w (mem_keep.mp hw).1
  over w hw := (mem_keep.mp hw).2
  all m hm := by
    have := keep_perm (ys := ys) (h.all m (hs m hm))
    rw [keep_map hm, keep_append, keep_map hm] at this
    exact this.trans (.append_left _ (keep_targets hn hy hs m))

/-- Two steps down are one. -/
theorem keep_keep {zs : List α} (hs : ∀ z ∈ zs, z ∈ ys) (ws : List (List α)) :
    FieldsEnv.keep zs (FieldsEnv.keep ys ws) = FieldsEnv.keep zs ws := by
  unfold FieldsEnv.keep
  rw [List.filter_filter]
  refine List.filter_congr fun w _ => ?_
  cases h : w.all fun x => decide (x ∈ zs) with
  | false => rfl
  | true =>
    exact List.all_eq_true.mpr fun x hx => decide_eq_true (hs x (of_decide_eq_true (List.all_eq_true.mp h x hx)))

/-! ## Sizes -/

/-- The number of tails. With one field left it is another one: that table can be the empty tail alone. -/
theorem Surplus.size (h : Surplus ws xs rs) (hn : xs.Nodup) (h₂ : 2 ≤ xs.length) :
    ws.length = low xs.length + rs.length := by
  obtain ⟨m, _, hm, _, _⟩ := two_of hn h₂
  have := (h.all m hm).length_eq
  rwa [List.length_map, List.length_append, List.length_map, targets_length hn h₂ hm, Nat.add_comm] at this

/-- A table with a surplus meets the condition exactly if it has the empty tail. -/
theorem Surplus.passes_iff (h : Surplus ws xs rs) (hn : xs.Nodup) (h₂ : 2 ≤ xs.length) :
    Passes ws (wanted xs) xs ↔ [] ∈ ws := by
  refine ⟨fun p => p.1, fun ho => ⟨ho, fun m hm t ht => ?_⟩⟩
  have onto : ∀ m ∈ xs, ∀ u : List α, u.Nodup → (∀ x ∈ u, x ∈ xs ∧ x ≠ m) → ∃ w ∈ ws, without m w = u :=
    fun m hm u hu hs => List.mem_map.mp ((h.all m hm).mem_iff.mpr
      (List.mem_append_right _ (mem_targets.mpr ⟨hu, hs⟩)))
  have ht := (List.mem_filter.mp ht).1
  refine ⟨onto m hm _ ((nodup_of_mem_seqs ht).sublist List.filter_sublist) fun x hx =>
    ⟨of_mem_seqs ht x (mem_without.mp hx).1, (mem_without.mp hx).2⟩, fun _ => ?_⟩
  -- The tail that is `[m]` without another field has `m`.
  obtain ⟨a, b, ha, hb, ne⟩ := two_of hn h₂
  obtain ⟨m', hm', ne⟩ : ∃ m' ∈ xs, m' ≠ m := by
    by_cases e : a = m
    · exact ⟨b, hb, fun e' => ne (e.trans e'.symm)⟩
    · exact ⟨a, ha, e⟩
  obtain ⟨w, hw, e⟩ := onto m' hm' [m] (List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩) fun x hx => by
    cases List.mem_singleton.mp hx; exact ⟨hm, ne.symm⟩
  exact ⟨w, hw, (mem_without.mp (e ▸ List.mem_cons_self : m ∈ without m' w)).1⟩

/-- **No surplus**: the table is tight, and the other way round. -/
theorem tight_iff_none (hn : xs.Nodup) (h₂ : 2 ≤ xs.length) : Tight ws xs ↔ Surplus ws xs [] ∧ [] ∈ ws := by
  constructor
  · intro h
    refine ⟨⟨h.nodup, h.over, fun m hm => ?_⟩, h.empty⟩
    show (ws.map (without m)).Perm (Extra.targets xs m)
    refine same_perm (targets_nodup hn m) (nodup_map h.distinct (h.once m hm)) fun u => ?_
    rw [mem_targets, List.mem_map]
    exact ⟨fun ⟨v, hv, e⟩ => e ▸ ⟨(h.nodup v hv).sublist List.filter_sublist, fun x hx =>
      ⟨h.over v hv x (mem_without.mp hx).1, (mem_without.mp hx).2⟩⟩, fun ⟨hu, hs⟩ => h.each m hm u hu hs⟩
  · rintro ⟨h, ho⟩
    exact (tight_iff hn h₂).mpr ⟨(h.passes_iff hn h₂).mpr ho, Nat.le_of_eq (h.size hn h₂)⟩

/-- **One list is left**: one tail too many, and this list is the extra one of step REP71. -/
theorem Surplus.oneMore {p : List α} (h : Surplus ws xs [p]) (hn : xs.Nodup) (h₄ : 4 ≤ xs.length) (ho : [] ∈ ws) :
    OneMore ws xs ∧ extra ws xs = p := by
  have h₂ := Nat.le_trans (by decide : 2 ≤ 4) h₄
  have o : OneMore ws xs := ⟨(h.passes_iff hn h₂).mpr ho, h.size hn h₂, h.nodup, h.over⟩
  exact ⟨o, ((o.extra_only hn h₄ p).mp h.all).symm⟩

/-- **Without the field `x` the table is tight exactly if all lists of the surplus have `x`.** -/
theorem face_tight (h : Surplus ws xs rs) (hn : xs.Nodup) (ho : [] ∈ ws) (hr : ∀ r ∈ rs, ∀ y ∈ r, y ∈ xs) {x : α}
    (h₂ : 2 ≤ (without x xs).length) : Tight (keep (without x xs) ws) (without x xs) ↔ ∀ r ∈ rs, x ∈ r := by
  have hn' : (without x xs).Nodup := hn.sublist List.filter_sublist
  have hk := h.keep hn hn' fun y hy => (mem_without.mp hy).1
  constructor
  · intro ht r hr'
    have e := ((tight_iff hn' h₂).mp ht).2
    rw [hk.size hn' h₂] at e
    have none : keep (without x xs) rs = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp (Nat.le_of_add_le_add_left e))
    refine Decidable.byContradiction fun hx => ?_
    have : r ∈ keep (without x xs) rs := mem_keep.mpr ⟨hr', fun y hy => mem_without.mpr
      ⟨hr r hr' y hy, fun e => hx (e ▸ hy)⟩⟩
    rw [none] at this; cases this
  · intro a
    have none : keep (without x xs) rs = [] := Extra.filter_no fun r hr => Bool.eq_false_iff.mpr fun e =>
      (mem_without.mp (of_decide_eq_true (List.all_eq_true.mp e x (a r hr)))).2 rfl
    rw [none] at hk
    exact (tight_iff_none hn' h₂).mpr ⟨hk, mem_keep.mpr ⟨ho, nofun⟩⟩

/-! ## To leave out a tail -/

/-- **A tail that is in the surplus can be left out.** -/
theorem Surplus.erase (h : Surplus ws xs rs) {v : List α} (hv : v ∈ ws) (hr : v ∈ rs) :
    Surplus (ws.erase v) xs (rs.erase v) where
  nodup w hw := h.nodup w (List.mem_of_mem_erase hw)
  over w hw := h.over w (List.mem_of_mem_erase hw)
  all m hm := List.Perm.cons_inv (((take_out hv).map (without m)).symm.trans ((h.all m hm).trans
    (((take_out hr).map (without m)).append_right _)))

/-- Any tail can be put in. -/
theorem Surplus.cons (h : Surplus ws xs rs) {v : List α} (hv : v.Nodup) (hs : ∀ x ∈ v, x ∈ xs) :
    Surplus (v :: ws) xs (v :: rs) where
  nodup w hw := (List.mem_cons.mp hw).elim (· ▸ hv) (h.nodup w)
  over w hw := (List.mem_cons.mp hw).elim (· ▸ hs) (h.over w)
  all m hm := (h.all m hm).cons _

/-- A member of the table can be left out exactly if for each field some list of the surplus is the same without it.
This list may be another one for each field. -/
theorem Surplus.free_iff (h : Surplus ws xs rs) (hn : xs.Nodup) {v : List α} (hv : v ∈ ws) :
    (∀ m ∈ xs, ∀ u ∈ Extra.targets xs m, u ∈ (ws.erase v).map (without m)) ↔
      ∀ m ∈ xs, ∃ r ∈ rs, without m r = without m v := by
  refine forall_congr' fun m => forall_congr' fun hm => ?_
  have hp := ((take_out hv).map (without m)).symm.trans (h.all m hm)
  have ht : without m v ∈ Extra.targets xs m := mem_targets.mpr ⟨(h.nodup v hv).sublist List.filter_sublist,
    fun x hx => ⟨h.over v hv x (mem_without.mp hx).1, (mem_without.mp hx).2⟩⟩
  have once := List.nodup_iff_count.mp (targets_nodup hn m)
  constructor
  · intro a
    have c := hp.count_eq (without m v)
    rw [List.map_cons, List.count_cons_self, List.count_append] at c
    have pos := List.count_pos_iff.mpr (a _ ht)
    have : 0 < (rs.map (without m)).count (without m v) := by
      have := once (without m v)
      omega
    exact List.mem_map.mp (List.count_pos_iff.mp this)
  · rintro ⟨r, hr, e⟩ u hu
    have c := hp.count_eq u
    rw [List.map_cons, List.count_append] at c
    have pos := List.count_pos_iff.mpr hu
    refine List.count_pos_iff.mp ?_
    by_cases eu : without m v = u
    · have := List.count_pos_iff.mpr (eu ▸ e ▸ List.mem_map_of_mem (f := without m) hr :
        u ∈ rs.map (without m))
      rw [eu, List.count_cons_self] at c
      omega
    · rw [List.count_cons_of_ne eu] at c
      omega

/-- **With two lists `p` and `q` and five fields or more, only these two can be left out**, if they are there. -/
theorem erase_iff {p q v : List α} (h : Surplus ws xs [p, q]) (hn : xs.Nodup) (h₅ : 5 ≤ xs.length) (hv : v ∈ ws) :
    (∀ m ∈ xs, ∀ u ∈ Extra.targets xs m, u ∈ (ws.erase v).map (without m)) ↔ v = p ∨ v = q := by
  rw [h.free_iff hn hv]
  constructor
  · intro a
    have three : ∀ (r : List α) (l : List α), l.Nodup → 3 ≤ l.length → (∀ m ∈ l, without m r = without m v) → v = r :=
      fun r l hl h₃ e => (Extra.parts_unique hl h₃ e).symm
    let f : α → Bool := fun m => decide (without m p = without m v)
    have count : ∀ l : List α, (l.filter f).length + (l.filter fun x => !f x).length = l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons x l ih =>
        rw [List.filter_cons, List.filter_cons, List.length_cons, ← ih]
        cases f x
        · exact (Nat.add_assoc ..).symm
        · exact Nat.add_right_comm ..
    by_cases h₃ : 3 ≤ (xs.filter f).length
    · exact .inl (three p _ (hn.sublist List.filter_sublist) h₃ fun m hm => of_decide_eq_true (List.mem_filter.mp hm).2)
    · have h₃ : 3 ≤ (xs.filter fun x => !f x).length := by have := count xs; omega
      refine .inr (three q _ (hn.sublist List.filter_sublist) h₃ fun m hm => ?_)
      obtain ⟨hm, hf⟩ := List.mem_filter.mp hm
      obtain ⟨r, hr, e⟩ := a m hm
      rcases List.mem_cons.mp hr with rfl | hr
      · rw [show f m = true from decide_eq_true e] at hf; cases hf
      · cases List.mem_singleton.mp hr; exact e
  · rintro (rfl | rfl) m _
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩

/-- The same for the condition of step REP46: what is left meets it exactly if the tail is one of the two, and the empty
tail is still there. -/
theorem erase_passes {p q v : List α} (h : Surplus ws xs [p, q]) (hn : xs.Nodup) (h₅ : 5 ≤ xs.length) (hv : v ∈ ws) :
    Passes (ws.erase v) (wanted xs) xs ↔ (v = p ∨ v = q) ∧ [] ∈ ws.erase v := by
  constructor
  · exact fun a => ⟨(erase_iff h hn h₅ hv).mp fun m hm u hu => a.onto hn hm u hu, a.1⟩
  · rintro ⟨a, ho⟩
    have hr : v ∈ [p, q] := a.elim (· ▸ List.mem_cons_self) (· ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    exact ((h.erase hv hr).passes_iff hn (Nat.le_trans (by decide) h₅)).mpr ho

/-! ## Two lists -/

/-- How many of the two lists are left without `x`: those that don't have `x`. -/
theorem two_left {p q : List α} (hp : ∀ y ∈ p, y ∈ xs) (hq : ∀ y ∈ q, y ∈ xs) (x : α) : keep (without x xs) [p, q] =
    if x ∈ p then (if x ∈ q then [] else [q]) else if x ∈ q then [p] else [p, q] := by
  have one : ∀ r : List α, (∀ y ∈ r, y ∈ xs) → ((∀ y ∈ r, y ∈ without x xs) ↔ x ∉ r) := fun r hr =>
    ⟨fun a hx => (mem_without.mp (a x hx)).2 rfl, fun a y hy => mem_without.mpr ⟨hr y hy, fun e => a (e ▸ hy)⟩⟩
  rw [keep_cons, keep_cons, show keep (without x xs) [] = [] from rfl]
  by_cases a : x ∈ p <;> by_cases b : x ∈ q
  · rw [ite_eq_left a, ite_eq_left b, ite_eq_right fun h => (one p hp).mp h a, ite_eq_right fun h => (one q hq).mp h b]
  · rw [ite_eq_left a, ite_eq_right b, ite_eq_right fun h => (one p hp).mp h a, ite_eq_left ((one q hq).mpr b)]
  · rw [ite_eq_right a, ite_eq_left b, ite_eq_left ((one p hp).mpr a), ite_eq_right fun h => (one q hq).mp h b]
  · rw [ite_eq_right a, ite_eq_right b, ite_eq_left ((one p hp).mpr a), ite_eq_left ((one q hq).mpr b)]

/-- **The faces of a table with two tails too many**, one for each field `x`. If both lists have `x`, the face is tight.
If one has it, the face has one tail too many, and its extra list is the other one. If none has it, both are left. -/
theorem faces {p q : List α} (h : Surplus ws xs [p, q]) (hn : xs.Nodup) (h₅ : 5 ≤ xs.length) (ho : [] ∈ ws)
    (hp : ∀ y ∈ p, y ∈ xs) (hq : ∀ y ∈ q, y ∈ xs) {x : α} (hx : x ∈ xs) :
    let ys := without x xs
    let vs := keep ys ws
    (x ∈ p → x ∈ q → Tight vs ys) ∧ (x ∈ p → x ∉ q → OneMore vs ys ∧ extra vs ys = q) ∧
      (x ∉ p → x ∈ q → OneMore vs ys ∧ extra vs ys = p) ∧ (x ∉ p → x ∉ q → Surplus vs ys [p, q]) := by
  have hn' : (without x xs).Nodup := hn.sublist List.filter_sublist
  have h₄ : 4 ≤ (without x xs).length := by have := without_length hn hx; omega
  have hk := h.keep hn hn' fun y hy => (mem_without.mp hy).1
  have ho' : [] ∈ keep (without x xs) ws := mem_keep.mpr ⟨ho, nofun⟩
  rw [two_left hp hq] at hk
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
  · rw [ite_eq_left a, ite_eq_left b] at hk
    exact (tight_iff_none hn' (Nat.le_trans (by decide) h₄)).mpr ⟨hk, ho'⟩
  · rw [ite_eq_left a, ite_eq_right b] at hk; exact hk.oneMore hn' h₄ ho'
  · rw [ite_eq_right a, ite_eq_left b] at hk; exact hk.oneMore hn' h₄ ho'
  · rwa [ite_eq_right a, ite_eq_right b] at hk

end Cleap.Trace.Obs.FieldsEnv.Rest
