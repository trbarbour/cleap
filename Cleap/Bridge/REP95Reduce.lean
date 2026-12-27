import Cleap.Bridge.REP95Walk

/-!
# Cleap.Bridge.REP95Reduce: from any table without a tail of three fields to one form (step REP95)

doc/TASK-LEAN-AFTER-976.md. A table for six fields or more lacks a tail of three fields.

* **`OneMore.surplus`**: a table in the sense of step REP71 with one tail too many, whose extra tail isn't one of its tails,
  is a table without this tail in the sense of step REP74.
* `OneMore.extra_eq`: a quick way to see what the extra tail is.
* `Surplus.mirror`: all tails read backwards.
* **`Surplus.within`**: the tails for some of the fields, among them those of the absent tail, are such a table too.
* `label`, `six_of`: names for six numbers, and the choice of six.
* `named`: the three fields of the absent tail get the names 0, 1, 2, and the others 3, 4, 5 in the order of their pairs.
* **`Normal`**, **`normal_of`**: moreover the tail `2, 0, 1` isn't there. If it is, the table read backwards is taken.
-/

namespace Cleap.Trace.Obs.FieldsEnv

variable {α : Type} [DecidableEq α]

/-- **The step from one tail too many to an absent tail.** -/
theorem Extra.OneMore.surplus {ws : List (List α)} {xs : List α} (h : Extra.OneMore ws xs) (hn : xs.Nodup)
    (h₄ : 4 ≤ xs.length) (he : [] ∈ ws) (ha : Extra.extra ws xs ∉ ws) : Surplus ws (Extra.extra ws xs) xs where
  empty := he
  distinct := List.nodup_iff_count.mpr fun v => Nat.le_of_not_lt fun hv =>
    ha (h.extra_twice hn h₄ hv ▸ List.count_pos_iff.mp (Nat.lt_of_succ_lt hv))
  nodup := h.nodup
  over := h.over
  absent := ha
  quota m hm u hu hs := by
    have p := (h.extra_only hn h₄ _).mpr rfl m hm
    have one := (Extra.targets_nodup hn m).count (a := u)
    rw [ite_eq_left (Extra.mem_targets.mpr ⟨hu, hs⟩)] at one
    have c := p.count_eq u
    rw [List.count_cons, one, List.count, List.countP_map, List.countP_eq_length_filter] at c
    rw [List.filter_congr (q := (fun x => x == u) ∘ without m) fun v _ => by
      show decide _ = (without m v == u); rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq], c]
    by_cases e : u = without m (Extra.extra ws xs)
    · rw [ite_eq_left e, ite_eq_left (beq_iff_eq.mpr e.symm)]
    · rw [ite_eq_right e, ite_eq_right fun e' => e (beq_iff_eq.mp e').symm]

/-- A list whose parts are there twice each is the extra list. This is quicker to check than to compute `extra`. -/
theorem Extra.OneMore.extra_eq {ws : List (List α)} {xs : List α} (h : Extra.OneMore ws xs) (hn : xs.Nodup)
    (h₄ : 4 ≤ xs.length) {w : List α} (hw : ∀ m ∈ xs, 2 ≤ (ws.map (without m)).count (without m w)) :
    w = Extra.extra ws xs := by
  refine Extra.parts_unique hn (Nat.le_of_succ_le h₄) fun m hm => ?_
  obtain ⟨hp, hs⟩ := h.one_surplus hn (Nat.le_trans (by decide) h₄) hm
  rw [(h.extra_without hn h₄).1 m hm]
  exact (Extra.twice_iff (Extra.targets_nodup hn m) hs hp _).mp (hw m hm)

/-- **Fewer fields**: the tails for the fields `ys` are a table without the same tail, if `ys` has its fields. -/
theorem Surplus.within {ws : List (List α)} {w xs ys : List α} (h : Surplus ws w xs) (hs : ∀ y ∈ ys, y ∈ xs) :
    Surplus (keep ys ws) w ys where
  empty := mem_keep.mpr ⟨h.empty, nofun⟩
  distinct := h.distinct.sublist List.filter_sublist
  nodup v hv := h.nodup v (mem_keep.mp hv).1
  over v hv := (mem_keep.mp hv).2
  absent hw := h.absent (mem_keep.mp hw).1
  quota m hm u hu hi := by
    rw [← h.quota m (hs m hm) u hu fun x hx => ⟨hs x (hi x hx).1, (hi x hx).2⟩, keep, List.filter_filter]
    refine congrArg _ (List.filter_congr fun v _ => ?_)
    by_cases e : without m v = u
    · rw [decide_eq_true e, Bool.true_and, List.all_eq_true]
      intro x hx
      by_cases c : x = m
      · exact decide_eq_true (c ▸ hm)
      · exact decide_eq_true (hi x (e ▸ mem_without.mpr ⟨hx, c⟩)).1
    · rw [decide_eq_false e, Bool.false_and]

/-- **All tails read backwards.** -/
theorem Surplus.mirror {ws : List (List α)} {w xs : List α} (h : Surplus ws w xs) :
    Surplus (ws.map List.reverse) w.reverse xs where
  empty := List.mem_map.mpr ⟨[], h.empty, rfl⟩
  distinct := nodup_map h.distinct fun _ _ _ _ e => List.reverse_inj.mp e
  nodup _ h' := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h'
    exact Bij.nodup_back.mpr (h.nodup v hv)
  over _ h' x hx := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h'
    exact h.over v hv x (List.mem_reverse.mp hx)
  absent hw := by
    obtain ⟨v, hv, e⟩ := List.mem_map.mp hw
    exact h.absent (List.reverse_inj.mp e ▸ hv)
  quota m hm u hu hs := by
    have q := h.quota m hm u.reverse (Bij.nodup_back.mpr hu) fun x hx => hs x (List.mem_reverse.mp hx)
    have back {a b : List α} : a.reverse = b ↔ a = b.reverse :=
      ⟨fun e => by rw [← e, List.reverse_reverse], fun e => by rw [e, List.reverse_reverse]⟩
    rw [List.filter_map, List.length_map, List.filter_congr (q := fun v => decide (without m v = u.reverse)) fun v _ => ?_, q,
      Bij.without_reverse]
    · by_cases c : u.reverse = without m w
      · rw [ite_eq_left c, ite_eq_left (back.mp c)]
      · rw [ite_eq_right c, ite_eq_right fun e => c (back.mpr e)]
    · show decide (without m v.reverse = u) = _
      rw [Bij.without_reverse]
      exact decide_eq_decide.mpr back

namespace Missing

open Absent (pos pos_inj pos_list)

/-- The form that the search needs. -/
structure Normal (ws : List (List Nat)) : Prop where
  table : Surplus ws [0, 1, 2] (List.range 6)
  low : [3, 4] ∈ ws
  mid : [3, 5] ∈ ws
  high : [4, 5] ∈ ws
  turn : [2, 0, 1] ∉ ws

/-- Six numbers get the names `0` to `5` in the order `q`, by a function that keeps all numbers apart. -/
def label (q : List Nat) (x : Nat) : Nat := if x ∈ q then pos x q else x + 6

theorem pos_lt {x : Nat} : ∀ {q : List Nat}, x ∈ q → pos x q < q.length
  | y :: q, h => by
    unfold pos
    by_cases e : x = y
    · rw [ite_eq_left e]; exact Nat.succ_pos _
    · rw [ite_eq_right e]; exact Nat.succ_lt_succ (pos_lt ((List.mem_cons.mp h).resolve_left e))

theorem label_inj {q : List Nat} (hl : q.length = 6) (x y : Nat) (e : label q x = label q y) : x = y := by
  unfold label at e
  by_cases hx : x ∈ q <;> by_cases hy : y ∈ q
  · rw [ite_eq_left hx, ite_eq_left hy] at e; exact pos_inj hx hy e
  · rw [ite_eq_left hx, ite_eq_right hy] at e; have := pos_lt hx; omega
  · rw [ite_eq_right hx, ite_eq_left hy] at e; have := pos_lt hy; omega
  · rw [ite_eq_right hx, ite_eq_right hy] at e; omega

theorem label_list {q : List Nat} (hq : q.Nodup) (hl : q.length = 6) : q.map (label q) = List.range 6 := by
  have e : ∀ x ∈ q, label q x = 0 + pos x q := fun x hx => (ite_eq_left hx).trans (Nat.zero_add _).symm
  rw [List.map_congr_left e, pos_list hq, hl]
  exact List.range_eq_range'.symm

/-- `w` and three other letters. -/
theorem six_of {xs w : List Nat} (hx : xs.Nodup) (hl : 6 ≤ xs.length) (hw : w.Nodup) (ho : ∀ x ∈ w, x ∈ xs) (h₃ : w.length = 3) :
    ∃ ys : List Nat, ys.Nodup ∧ ys.length = 6 ∧ (∀ x ∈ w, x ∈ ys) ∧ ∀ y ∈ ys, y ∈ xs := by
  have hr : (xs.filter fun x => decide (x ∉ w)).Nodup := hx.sublist List.filter_sublist
  have hq : (w ++ xs.filter fun x => decide (x ∉ w)).Nodup := List.nodup_append.mpr
    ⟨hw, hr, fun x hx y hy e => of_decide_eq_true (List.mem_filter.mp hy).2 (e ▸ hx)⟩
  have P := (Absent.perm_of hx hq fun x => by
    rw [List.mem_append, List.mem_filter, decide_eq_true_iff]
    by_cases e : x ∈ w
    · exact ⟨fun _ => .inl e, fun _ => ho x e⟩
    · exact ⟨fun h => .inr ⟨h, e⟩, fun h => (h.resolve_left e).1⟩).length_eq
  rw [List.length_append] at P
  refine ⟨w ++ (xs.filter fun x => decide (x ∉ w)).take 3, hq.sublist ((List.Sublist.refl _).append (List.take_sublist _ _)), ?_,
    fun x hx => List.mem_append.mpr (.inl hx), fun y hy => ?_⟩
  · rw [List.length_append, List.length_take]; omega
  · rcases List.mem_append.mp hy with h | h
    · exact ho y h
    · exact (List.mem_filter.mp (List.mem_of_mem_take h)).1

/-- **Names**: the absent tail becomes `0, 1, 2`, and the pairs of the other fields run forwards. -/
theorem named {xs : List Nat} (hx : xs.Nodup) (hl : xs.length = 6) {ws : List (List Nat)} {a b c : Nat}
    (hw : [a, b, c].Nodup) (ho : ∀ x ∈ [a, b, c], x ∈ xs) (S : Surplus ws [a, b, c] xs) :
    ∃ ws' : List (List Nat), Surplus ws' [0, 1, 2] (List.range 6) ∧ [3, 4] ∈ ws' ∧ [3, 5] ∈ ws' ∧ [4, 5] ∈ ws' := by
  have T := S.face (i := a) List.mem_cons_self (ys := without a xs) fun y hy => mem_without.mp hy
  have hr₀ : (xs.filter fun x => decide (x ∉ [a, b, c])).Nodup := hx.sublist List.filter_sublist
  have p := arrange_perm (keep (without a xs) ws) (xs.filter fun x => decide (x ∉ [a, b, c]))
  have R := T.arrange_runs hr₀ fun y hy => mem_without.mpr
    ⟨(List.mem_filter.mp hy).1, fun e => of_decide_eq_true (List.mem_filter.mp hy).2 (e ▸ List.mem_cons_self)⟩
  generalize arrange (keep (without a xs) ws) (xs.filter fun x => decide (x ∉ [a, b, c])) = r at p R
  have mem {x : Nat} : x ∈ r ↔ x ∈ xs ∧ x ∉ [a, b, c] := by rw [p.mem_iff, List.mem_filter, decide_eq_true_iff]
  have hq : ([a, b, c] ++ r).Nodup :=
    List.nodup_append.mpr ⟨hw, p.nodup_iff.mpr hr₀, fun x hx y hy e => (mem.mp hy).2 (e ▸ hx)⟩
  have hm : ∀ x, x ∈ xs ↔ x ∈ [a, b, c] ++ r := fun x => by
    rw [List.mem_append, mem]
    by_cases e : x ∈ [a, b, c]
    · exact ⟨fun _ => .inl e, fun _ => ho x e⟩
    · exact ⟨fun h => .inr ⟨h, e⟩, fun h => (h.resolve_left e).1⟩
  have len := (Absent.perm_of hx hq hm).length_eq.symm.trans hl
  have hf := label_inj len
  have m := label_list hq len
  generalize label ([a, b, c] ++ r) = f at hf m
  have m : ([a, b, c] ++ r).map f = [0, 1, 2] ++ [3, 4, 5] := m
  have S' := (S.congr hm).map hf
  rw [m] at S'
  rw [List.map_append] at m
  obtain ⟨m₁, m₂⟩ := List.append_inj m rfl
  rw [m₁] at S'
  have len : r.length = 3 := (List.length_map f).symm.trans (congrArg List.length m₂)
  match r, len, m₂, R with
  | [d, e, g], _, m₂, R =>
    obtain ⟨e₁, m₂⟩ := List.cons.inj m₂
    obtain ⟨e₂, m₂⟩ := List.cons.inj m₂
    obtain ⟨e₃, _⟩ := List.cons.inj m₂
    obtain ⟨h₁, R⟩ := List.pairwise_cons.mp R
    have pair {x y i j : Nat} (h : [x, y] ∈ keep (without a xs) ws) (hi : f x = i) (hj : f y = j) :
        [i, j] ∈ ws.map (List.map f) := List.mem_map.mpr ⟨_, (mem_keep.mp h).1, by rw [← hi, ← hj]; rfl⟩
    exact ⟨_, S', pair (h₁ e List.mem_cons_self) e₁ e₂, pair (h₁ g (List.mem_cons_of_mem _ List.mem_cons_self)) e₁ e₃,
      pair ((List.pairwise_cons.mp R).1 g List.mem_cons_self) e₂ e₃⟩

/-- The names after reading backwards: `0` and `2` change places, and `3` and `5`. -/
def turned (x : Nat) : Nat := if x < 3 then 2 - x else if x < 6 then 8 - x else x

theorem turned_turned (x : Nat) : turned (turned x) = x := by
  unfold turned
  repeat' split
  all_goals omega

/-- **Each table is one of the form that the search needs**, under other names or also read backwards. -/
theorem normal_of {xs : List Nat} (hx : xs.Nodup) (hl : xs.length = 6) {ws : List (List Nat)} {w : List Nat}
    (hw : w.Nodup) (ho : ∀ x ∈ w, x ∈ xs) (h₃ : w.length = 3) (S : Surplus ws w xs) : ∃ ws' : List (List Nat), Normal ws' := by
  match w, h₃, hw, ho, S with
  | [a, b, c], _, hw, ho, S =>
    obtain ⟨ws', S', h₁, h₂, h₃⟩ := named hx hl hw ho S
    by_cases t : [2, 0, 1] ∈ ws'
    · have inj : ∀ x y, turned x = turned y → x = y := fun x y e => by
        rw [← turned_turned x, e, turned_turned]
      have M := (S'.mirror.map inj).congr (ys := List.range 6) (by
        rw [show (List.range 6).map turned = [2, 1, 0, 5, 4, 3] by decide]
        intro x
        constructor
        · exact (by decide : ∀ x ∈ [2, 1, 0, 5, 4, 3], x ∈ List.range 6) x
        · exact (by decide : ∀ x ∈ List.range 6, x ∈ [2, 1, 0, 5, 4, 3]) x)
      have mem {v u : List Nat} (hv : v ∈ ws') (e : v.reverse.map turned = u) :
          u ∈ (ws'.map List.reverse).map (List.map turned) :=
        List.mem_map.mpr ⟨_, List.mem_map_of_mem hv, e⟩
      refine ⟨_, M, mem h₃ rfl, mem h₂ rfl, mem h₁ rfl, fun h => ?_⟩
      obtain ⟨_, h, e⟩ := List.mem_map.mp h
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      have e : v = [1, 2, 0] := by
        have e := congrArg (fun l => (l.map turned).reverse) e
        rw [List.map_map, List.map_congr_left (f := turned ∘ turned) (g := id) fun x _ => turned_turned x, List.map_id, List.reverse_reverse] at e
        exact e
      -- both words give `2, 0` without `1`
      exact absurd (S'.once (m := 1) (by decide) t (e ▸ hv) (by decide) (by decide)) (by decide)
    · exact ⟨ws', S', h₁, h₂, h₃, t⟩

end Missing

end Cleap.Trace.Obs.FieldsEnv
