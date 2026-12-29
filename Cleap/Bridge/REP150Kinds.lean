import Cleap.Bridge.REP110Reduce

/-!
# Cleap.Bridge.REP150Kinds: one absent list of three fields, and names for the other one (step REP150)

doc/TASK-LEAN-AFTER-1314.md; doc/DESIGN.md D24, D33, Q22. A table for six fields lacks two lists `p` and `r`, and `p` has three
fields. Then other names for the fields turn `p` into `0, 1, 2`, and the new fields of `r` into `3`, `4` and so on, in the order
in which `r` has them.

* `order`, `renamed`: these names, and `r` under them. **`to_renamed`**: the table under these names. **`renamed_neat`**: `r` is
  then one of finitely many lists, `neat`.
* `turns`: `r` under the names that also come from reading all tails backwards, or from the other list if it has three fields
  too. **`reduce`**: so only one of these lists must be refuted.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Pairs

open Absent (Word pos)

/-- The fields of `xs`: first those of `p`, then the new ones of `r`, then the others. -/
def order (xs : List Nat) (p r : Word) : List Nat :=
  p ++ (r.filter (fun x => !decide (x ∈ p)) ++ xs.filter fun x => !decide (x ∈ p) && !decide (x ∈ r))

/-- `r` with these names. -/
def renamed (xs : List Nat) (p r : Word) : Word := r.map (name (order xs p r))

/-- How many fields of `r` are new. -/
def fresh (r : Word) : Nat := (r.filter (Nat.ble 3)).length

/-- The lists with these lengths and numbers of new fields whose new fields are `3`, `4` and so on, in this order. -/
def neat (n : Nat) (ok : Nat → Nat → Bool) : List Word := (seqs (List.range n) n).filter fun r =>
  decide (r.filter (Nat.ble 3) = List.range' 3 (fresh r)) && ok r.length (fresh r)

section
variable {xs : List Nat} {p r : Word}

theorem order_nodup (hx : xs.Nodup) (hp : p.Nodup) (hr : r.Nodup) : (order xs p r).Nodup := by
  have no {q : Nat → Bool} {l : List Nat} {x : Nat} (h : x ∈ l.filter fun x => !decide (x ∈ p) && q x) : x ∉ p := by
    have h := (Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2).1
    rwa [Bool.not_eq_true', decide_eq_false_iff_not] at h
  have no' {x : Nat} (h : x ∈ r.filter fun x => !decide (x ∈ p)) : x ∈ r ∧ x ∉ p := by
    have h := List.mem_filter.mp h
    exact ⟨h.1, by have h := h.2; rwa [Bool.not_eq_true', decide_eq_false_iff_not] at h⟩
  refine List.nodup_append.mpr ⟨hp, List.nodup_append.mpr ⟨hr.sublist List.filter_sublist, hx.sublist List.filter_sublist,
    fun x hx y hy e => ?_⟩, fun x hx y hy e => ?_⟩
  · have h := (Bool.and_eq_true_iff.mp (List.mem_filter.mp hy).2).2
    rw [Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact h (e ▸ (no' hx).1)
  · subst e
    rcases List.mem_append.mp hy with h | h
    · exact (no' h).2 hx
    · exact no h hx

theorem mem_order (op : ∀ x ∈ p, x ∈ xs) (or : ∀ x ∈ r, x ∈ xs) (x : Nat) : x ∈ xs ↔ x ∈ order xs p r := by
  unfold order
  rw [List.mem_append, List.mem_append, List.mem_filter, List.mem_filter]
  constructor
  · intro h
    by_cases a : x ∈ p
    · exact .inl a
    · by_cases b : x ∈ r
      · exact .inr (.inl ⟨b, by rw [decide_eq_false a]; rfl⟩)
      · exact .inr (.inr ⟨h, by rw [decide_eq_false a, decide_eq_false b]; rfl⟩)
  · rintro (h | h | h)
    · exact op x h
    · exact or x h.1
    · exact h.1

theorem order_length (hx : xs.Nodup) (hp : p.Nodup) (hr : r.Nodup) (op : ∀ x ∈ p, x ∈ xs) (or : ∀ x ∈ r, x ∈ xs) :
    (order xs p r).length = xs.length :=
  (Absent.perm_of (order_nodup hx hp hr) hx fun x => (mem_order op or x).symm).length_eq

theorem name_first (hx : xs.Nodup) (hp : p.Nodup) (hr : r.Nodup) (h₃ : p.length = 3) :
    p.map (name (order xs p r)) = [0, 1, 2] := by
  have e' : p.map (name (order xs p r)) ++ (r.filter (fun x => !decide (x ∈ p)) ++ xs.filter fun x => !decide (x ∈ p) && !decide (x ∈ r)).map
      (name (order xs p r)) = List.range (order xs p r).length := by
    rw [← List.map_append]; exact name_list (order_nodup hx hp hr (r := r))
  have l : 3 ≤ (order xs p r).length := by unfold order; rw [List.length_append]; omega
  have := congrArg (List.take 3) e'
  rw [List.take_append_of_le_length (by rw [List.length_map]; omega), List.take_of_length_le (by rw [List.length_map]; omega),
    List.take_range, Nat.min_eq_left l] at this
  exact this

/-- **The table under these names.** -/
theorem to_renamed {ws : List Word} (S : Lacks ws [p, r] xs) (hx : xs.Nodup) (hp : p.Nodup) (hr : r.Nodup)
    (op : ∀ x ∈ p, x ∈ xs) (or : ∀ x ∈ r, x ∈ xs) (h₃ : p.length = 3) :
    ∃ ws', Lacks ws' [[0, 1, 2], renamed xs p r] (List.range xs.length) := by
  have hn := order_nodup hx hp hr (r := r)
  have N := named S hn (mem_order op or)
  rw [order_length hx hp hr op or] at N
  rw [show [p, r].map (List.map (name (order xs p r))) = [p.map (name (order xs p r)), renamed xs p r] from rfl,
    name_first hx hp hr h₃] at N
  exact ⟨_, N⟩

/-- **The other list is then one of finitely many.** -/
theorem renamed_neat (hx : xs.Nodup) (hp : p.Nodup) (hr : r.Nodup) (op : ∀ x ∈ p, x ∈ xs) (or : ∀ x ∈ r, x ∈ xs)
    (h₃ : p.length = 3) {ok : Nat → Nat → Bool} (h : ok r.length (r.filter fun x => !decide (x ∈ p)).length = true) :
    renamed xs p r ∈ neat xs.length ok := by
  have hn := order_nodup hx hp hr (r := r)
  have hl := order_length hx hp hr op or
  have e := name_list hn
  have new : ∀ x ∈ r, Nat.ble 3 (name (order xs p r) x) = !decide (x ∈ p) := fun x hx' => by
    have first := name_first hx hp hr h₃ (r := r)
    by_cases a : x ∈ p
    · rw [decide_eq_true a]
      have := first ▸ List.mem_map_of_mem (f := name (order xs p r)) a
      exact (by decide : ∀ y ∈ [0, 1, 2], Nat.ble 3 y = !true) _ this
    · rw [decide_eq_false a]
      refine Nat.ble_eq_true_of_le (Nat.le_of_not_lt fun c => a ?_)
      have : name (order xs p r) x ∈ p.map (name (order xs p r)) := first ▸ (by
        have : ∀ y < 3, y ∈ [0, 1, 2] := by decide
        exact this _ c)
      obtain ⟨y, hy, e⟩ := List.mem_map.mp this
      exact name_inj _ _ e ▸ hy
  have f : (renamed xs p r).filter (Nat.ble 3) = (r.filter fun x => !decide (x ∈ p)).map (name (order xs p r)) := by
    unfold renamed
    rw [List.filter_map]
    exact congrArg _ (List.filter_congr fun x hx' => new x hx')
  have g : (r.filter fun x => !decide (x ∈ p)).map (name (order xs p r)) =
      List.range' 3 (r.filter fun x => !decide (x ∈ p)).length := by
    have e' : p.map (name (order xs p r)) ++ ((r.filter fun x => !decide (x ∈ p)).map (name (order xs p r)) ++
        (xs.filter fun x => !decide (x ∈ p) && !decide (x ∈ r)).map (name (order xs p r))) =
        List.range (order xs p r).length := by rw [← List.map_append, ← List.map_append]; exact e
    have l : 3 + (r.filter fun x => !decide (x ∈ p)).length ≤ (order xs p r).length := by
      unfold order; rw [List.length_append, List.length_append]; omega
    have := congrArg (fun l => (l.take (3 + (r.filter fun x => !decide (x ∈ p)).length)).drop 3) e'
    rw [← List.append_assoc] at this
    have this := (congrArg (List.drop 3) (List.take_left' (by rw [List.length_append, List.length_map, List.length_map, h₃]))).symm.trans
      this
    rw [List.drop_left' (by rw [List.length_map]; exact h₃)] at this
    rw [this, List.take_range, Nat.min_eq_left l, List.range_eq_range', List.drop_range']
    simp only [Nat.zero_add, Nat.add_sub_cancel_left]
  have k : fresh (renamed xs p r) = (r.filter fun x => !decide (x ∈ p)).length := by unfold fresh; rw [f, List.length_map]
  refine List.mem_filter.mpr ⟨?_, ?_⟩
  · have hd : (renamed xs p r).Nodup := nodup_map hr fun x _ y _ => name_inj x y
    have hm : ∀ x ∈ renamed xs p r, x ∈ List.range xs.length := fun x hx' => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx'
      exact hl ▸ e ▸ List.mem_map_of_mem ((mem_order op or y).mp (or y hy))
    exact mem_seqs_of hd hm (by have := length_le_of_nodup hd hm; rwa [List.length_range] at this)
  · rw [f, g, k, decide_eq_true rfl, show (renamed xs p r).length = r.length from List.length_map _]
    exact h

end

/-! ## One of some lists is enough -/

/-- `r` with the names that come from `0, 1, 2` and from `r`, if this has three fields, and from both read backwards. -/
def turns (n : Nat) (r : Word) : List Word :=
  let p := [0, 1, 2]
  [r, renamed (List.range n) p.reverse r.reverse] ++
    if r.length = 3 then [renamed (List.range n) r p, renamed (List.range n) r.reverse p.reverse] else []

/-- **If one of these lists can't be absent together with `0, 1, 2`, then `r` can't.** -/
theorem reduce {n : Nat} (h₃ : 3 ≤ n) {r u : Word} (hr : r.Nodup) (or : ∀ x ∈ r, x ∈ List.range n) (hu : u ∈ turns n r)
    (no : ∀ ws, ¬ Lacks ws [[0, 1, 2], u] (List.range n)) (ws : List Word) : ¬ Lacks ws [[0, 1, 2], r] (List.range n) := by
  intro S
  have hx := Absent.range_nodup n
  have hp : ([0, 1, 2] : Word).Nodup := by decide
  have op : ∀ x ∈ ([0, 1, 2] : Word), x ∈ List.range n := fun x hx => List.mem_range.mpr <| by
    have := (by decide : ∀ x ∈ [0, 1, 2], x < 3) x hx
    omega
  have back {l : Word} (h : l.Nodup) : l.reverse.Nodup := Bij.nodup_back.mpr h
  have over {l : Word} (h : ∀ x ∈ l, x ∈ List.range n) : ∀ x ∈ l.reverse, x ∈ List.range n :=
    fun x hx => h x (List.mem_reverse.mp hx)
  have go {p r : Word} {ws : List Word} (S : Lacks ws [p, r] (List.range n)) (hp : p.Nodup) (hr : r.Nodup)
      (op : ∀ x ∈ p, x ∈ List.range n) (or : ∀ x ∈ r, x ∈ List.range n) (h : p.length = 3)
      (e : u = renamed (List.range n) p r) : False := by
    obtain ⟨ws', S'⟩ := to_renamed S hx hp hr op or h
    rw [List.length_range, ← e] at S'
    exact no _ S'
  unfold turns at hu
  rcases List.mem_append.mp hu with hu | hu
  · rcases List.mem_cons.mp hu with rfl | hu
    · exact no _ S
    · exact go S.mirror (back hp) (back hr) (over op) (over or) rfl (List.mem_singleton.mp hu)
  · by_cases c : r.length = 3
    · rw [ite_eq_left c] at hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact go S.swap hr hp or op c rfl
      · exact go S.swap.mirror (back hr) (back hp) (over or) (over op) ((List.length_reverse).trans c) (List.mem_singleton.mp hu)
    · rw [ite_eq_right c] at hu; cases hu

end Cleap.Trace.Obs.FieldsEnv.Pairs
