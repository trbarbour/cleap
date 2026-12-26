import Cleap.Bridge.REP61Tight

/-!
# Cleap.Bridge.REP74Table: tables in which one tail is absent (step REP74)

doc/TASK-LEAN-AFTER-867.md; doc/DESIGN.md D24, D33, Q22. Steps REP46 to REP62 look for the least number of tests for a
tail. If a table has one tail more than the least number, a word `w` may be absent. Then each demand has one tail, but
those of `w` have two.

* **`Surplus`**: this definition, by counting. `surplus_of` is a check for small tables.
* `Surplus.each`, `Surplus.once`, `Surplus.other`: a tail for each demand, no more than one, and a second one for `w`.
* **`Surplus.face`**: the tails without one of the fields of `w` are a tight table (step REP61) for the other fields.
* **`Surplus.three`**: `w` is empty or has at least three fields.
* `Surplus.map`: other names for the fields.
-/

namespace Cleap.Trace.Obs.FieldsEnv

variable {α : Type} [DecidableEq α]

/-- **A table without the tail `w`.** For each field `m` and each list `u` over the others, one tail gives `u` when `m` is
erased, and two if `w` gives it too. -/
structure Surplus (ws : List (List α)) (w : List α) (xs : List α) : Prop where
  empty : [] ∈ ws
  distinct : ws.Nodup
  nodup : ∀ v ∈ ws, v.Nodup
  over : ∀ v ∈ ws, ∀ x ∈ v, x ∈ xs
  absent : w ∉ ws
  quota : ∀ m ∈ xs, ∀ u : List α, u.Nodup → (∀ x ∈ u, x ∈ xs ∧ x ≠ m) →
    (ws.filter fun v => decide (without m v = u)).length = if u = without m w then 2 else 1

/-- A check for small tables: the demands are finitely many. -/
theorem surplus_of {ws : List (List α)} {w xs : List α} (empty : [] ∈ ws) (distinct : ws.Nodup) (nodup : ∀ v ∈ ws, v.Nodup)
    (over : ∀ v ∈ ws, ∀ x ∈ v, x ∈ xs) (absent : w ∉ ws)
    (quota : ∀ m ∈ xs, ∀ u ∈ seqs xs xs.length, m ∉ u →
      (ws.filter fun v => decide (without m v = u)).length = if u = without m w then 2 else 1) : Surplus ws w xs :=
  ⟨empty, distinct, nodup, over, absent, fun m hm u hu hs => quota m hm u
    (mem_seqs_of hu (fun x hx => (hs x hx).1) (length_le_of_nodup hu fun x hx => (hs x hx).1)) fun h => (hs m h).2 rfl⟩

theorem without_nodup {m : α} {v : List α} (h : v.Nodup) : (without m v).Nodup := h.sublist List.filter_sublist

theorem without_over {m : α} {v xs : List α} (h : ∀ x ∈ v, x ∈ xs) : ∀ x ∈ without m v, x ∈ xs ∧ x ≠ m :=
  fun _ hx => ⟨h _ (mem_without.mp hx).1, (mem_without.mp hx).2⟩

section
variable {ws : List (List α)} {w xs : List α} (h : Surplus ws w xs)
include h

theorem Surplus.each {m : α} (hm : m ∈ xs) {u : List α} (hu : u.Nodup) (hs : ∀ x ∈ u, x ∈ xs ∧ x ≠ m) :
    ∃ v ∈ ws, without m v = u := by
  have q := h.quota m hm u hu hs
  match e : ws.filter fun v => decide (without m v = u) with
  | [] =>
    rw [e] at q
    by_cases c : u = without m w
    · rw [ite_eq_left c] at q; cases q
    · rw [ite_eq_right c] at q; cases q
  | v :: _ =>
    have := List.mem_filter.mp (e ▸ List.mem_cons_self : v ∈ ws.filter fun v => decide (without m v = u))
    exact ⟨v, this.1, of_decide_eq_true this.2⟩

/-- Only one tail gives `u`, unless `u` is what the absent tail gives. -/
theorem Surplus.once {m : α} (hm : m ∈ xs) {v v' : List α} (hv : v ∈ ws) (hv' : v' ∈ ws) (e : without m v = without m v')
    (ne : without m v ≠ without m w) : v = v' := by
  have q := h.quota m hm (without m v) (without_nodup (h.nodup v hv)) (without_over (h.over v hv))
  rw [ite_eq_right ne] at q
  have a : v ∈ ws.filter fun x => decide (without m x = without m v) := List.mem_filter.mpr ⟨hv, decide_eq_true rfl⟩
  have b : v' ∈ ws.filter fun x => decide (without m x = without m v) := List.mem_filter.mpr ⟨hv', decide_eq_true e.symm⟩
  match f : ws.filter fun x => decide (without m x = without m v), q with
  | [x], _ =>
    rw [f] at a b
    exact (List.mem_singleton.mp a).trans (List.mem_singleton.mp b).symm

/-- Whatever `p` is, another tail gives what the absent tail gives. -/
theorem Surplus.other (hw : w.Nodup) (ho : ∀ x ∈ w, x ∈ xs) {m : α} (hm : m ∈ xs) (p : List α) :
    ∃ v ∈ ws, v ≠ p ∧ without m v = without m w := by
  have q := h.quota m hm (without m w) (without_nodup hw) (without_over ho)
  rw [ite_eq_left rfl] at q
  have d := h.distinct.sublist (List.filter_sublist (p := fun x => decide (without m x = without m w)))
  match f : ws.filter fun x => decide (without m x = without m w), q with
  | [x, y], _ =>
    rw [f] at d
    have ne : x ≠ y := fun e => (List.nodup_cons.mp d).1 (e ▸ List.mem_cons_self)
    have hx := List.mem_filter.mp (f ▸ List.mem_cons_self : x ∈ ws.filter fun x => decide (without m x = without m w))
    have hy := List.mem_filter.mp
      (f ▸ List.mem_cons_of_mem _ List.mem_cons_self : y ∈ ws.filter fun x => decide (without m x = without m w))
    by_cases e : x = p
    · exact ⟨y, hy.1, fun e' => ne (e.trans e'.symm), of_decide_eq_true hy.2⟩
    · exact ⟨x, hx.1, e, of_decide_eq_true hx.2⟩

/-- **A face**: the tails without one of the fields of the absent tail are a tight table for the others. -/
theorem Surplus.face {i : α} (hi : i ∈ w) {ys : List α} (hs : ∀ y ∈ ys, y ∈ xs ∧ y ≠ i) : Tight (keep ys ws) ys where
  empty := mem_keep.mpr ⟨h.empty, nofun⟩
  distinct := h.distinct.sublist List.filter_sublist
  nodup v hv := h.nodup v (mem_keep.mp hv).1
  over v hv := (mem_keep.mp hv).2
  each m hm u hu hi := by
    obtain ⟨v, hv, e⟩ := h.each (hs m hm).1 hu fun x hx => ⟨(hs x (hi x hx).1).1, (hi x hx).2⟩
    refine ⟨v, mem_keep.mpr ⟨hv, fun x hx => ?_⟩, e⟩
    by_cases c : x = m
    · exact c ▸ hm
    · exact (hi x (e ▸ mem_without.mpr ⟨hx, c⟩)).1
  once m hm v hv v' hv' e := h.once (hs m hm).1 (mem_keep.mp hv).1 (mem_keep.mp hv').1 e fun e' => by
    have : i ∈ without m v := e' ▸ mem_without.mpr ⟨hi, (hs m hm).2.symm⟩
    exact (hs i ((mem_keep.mp hv).2 i (mem_without.mp this).1)).2 rfl

/-- **The absent tail has at least three fields**, if it isn't empty. -/
theorem Surplus.three (hw : w.Nodup) (ho : ∀ x ∈ w, x ∈ xs) (ne : w ≠ []) : 3 ≤ w.length := by
  match w, hw, ho, ne, h with
  | [x], hw, ho, _, h =>
    -- only `[]` and `[x]` give the empty tail, and `[x]` is absent
    have hx := ho x List.mem_cons_self
    obtain ⟨v, hv, n, e⟩ := h.other hw ho hx []
    rw [without_same] at e
    rcases put_in (h.nodup v hv) e with rfl | ⟨p, q, e', rfl⟩
    · exact (n rfl).elim
    · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp e'.symm
      exact (h.absent hv).elim
  | [x, y], hw, ho, _, h =>
    have hx := ho x List.mem_cons_self
    have hy := ho y (List.mem_cons_of_mem _ List.mem_cons_self)
    have nxy : x ≠ y := fun e => (List.nodup_cons.mp hw).1 (e ▸ List.mem_cons_self)
    -- `[x]` must be there, because `[x, y]` is absent
    obtain ⟨v, hv, n, e⟩ := h.other hw ho hy [y, x]
    rw [without_other nxy, without_same] at e
    have hv : [x] ∈ ws := by
      rcases put_in (h.nodup v hv) e with rfl | ⟨p, q, e', rfl⟩
      · exact hv
      · match p, q, e' with
        | [], _, rfl => exact (n rfl).elim
        | [_], [], rfl => exact (h.absent hv).elim
        | _ :: _ :: _, _, e => cases (List.cons.inj e).2
        | [_], _ :: _, e => cases (List.cons.inj e).2
    -- and then the empty tail has two words without `x`
    have e₁ : without x [x] = [] := without_same
    have e₂ : without x [x, y] = [y] := by rw [without_same, without_other nxy.symm]; rfl
    cases h.once hx hv h.empty (e₁.trans rfl) (by rw [e₁, e₂]; exact nofun)
  | _ :: _ :: _ :: _, _, _, _, _ => exact Nat.le_add_left 3 _

end

/-- Other names for the fields. -/
theorem Surplus.map {β : Type} [DecidableEq β] {f : α → β} (hf : ∀ x y, f x = f y → x = y) {ws : List (List α)}
    {w xs : List α} (h : Surplus ws w xs) : Surplus (ws.map (List.map f)) (w.map f) (xs.map f) where
  empty := List.mem_map.mpr ⟨[], h.empty, rfl⟩
  distinct := nodup_map h.distinct fun _ _ _ _ e => List.map_inj_right (fun _ _ => hf _ _) |>.mp e
  nodup _ hv₀ := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv₀
    exact nodup_map (h.nodup v hv) fun x _ y _ => hf x y
  over _ hv₀ _ hx := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv₀
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact List.mem_map_of_mem (h.over v hv y hy)
  absent hw := by
    obtain ⟨v, hv, e⟩ := List.mem_map.mp hw
    exact h.absent ((List.map_inj_right fun _ _ => hf _ _).mp e ▸ hv)
  quota _ hm₀ u hu hs := by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hm₀
    obtain ⟨v, rfl⟩ : ∃ v : List α, v.map f = u := by
      clear hu
      induction u with
      | nil => exact ⟨[], rfl⟩
      | cons x u ih =>
        obtain ⟨v, rfl⟩ := ih fun y hy => hs y (List.mem_cons_of_mem _ hy)
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp (hs x List.mem_cons_self).1
        exact ⟨y :: v, rfl⟩
    have q := h.quota m hm v ((List.pairwise_map.mp hu).imp fun h e => h (congrArg f e)) fun x hx => by
      obtain ⟨h₁, h₂⟩ := hs _ (List.mem_map_of_mem hx)
      obtain ⟨y, hy, e⟩ := List.mem_map.mp h₁
      exact ⟨hf _ _ e ▸ hy, fun e => h₂ (congrArg f e)⟩
    have inj {a b : List α} : a.map f = b.map f ↔ a = b := List.map_inj_right fun _ _ => hf _ _
    have e : (ws.map (List.map f)).filter (fun x => decide (without (f m) x = v.map f)) =
        (ws.filter fun x => decide (without m x = v)).map (List.map f) := by
      rw [List.filter_map]
      refine congrArg _ (List.filter_congr fun x _ => ?_)
      show decide (without (f m) (x.map f) = v.map f) = _
      rw [without_map hf]
      exact decide_eq_decide.mpr inj
    rw [e, List.length_map, q, without_map hf]
    by_cases c : v = without m w
    · rw [ite_eq_left c, ite_eq_left (inj.mpr c)]
    · rw [ite_eq_right c, ite_eq_right fun e => c (inj.mp e)]

/-- Only which fields there are counts, not how they are listed. -/
theorem Surplus.congr {ws : List (List α)} {w xs ys : List α} (h : Surplus ws w xs) (e : ∀ x, x ∈ xs ↔ x ∈ ys) :
    Surplus ws w ys where
  empty := h.empty
  distinct := h.distinct
  nodup := h.nodup
  over v hv x hx := (e x).mp (h.over v hv x hx)
  absent := h.absent
  quota m hm u hu hs := h.quota m ((e m).mpr hm) u hu fun x hx => ⟨(e x).mpr (hs x hx).1, (hs x hx).2⟩
end Cleap.Trace.Obs.FieldsEnv
