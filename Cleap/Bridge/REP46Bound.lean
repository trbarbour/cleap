import Cleap.Bridge.REP46Cover

/-!
# Cleap.Bridge.REP46Bound: how small a family can be that meets the condition (step REP46)

doc/TASK-LEAN-AFTER-726.md; doc/DESIGN.md D24, D33, Q22. This is about the condition `Meets` of step REP46, and says
nothing about families that decide every client without meeting it.

Fix the fields before the result, and let `k ≥ 2` be left. Take one of them, `m`. Each tail over the other `k - 1`
fields is a target, so it is one of the tested tails without `m`. A tested tail gives one such tail. So there are at
least as many tested tails as lists without repetitions over `k - 1` fields (`arrangements`). If one field is left, two
tails are needed: the empty one, and one with the field, for its value.

* **`least`**: a family that meets the condition has at least `total low n` orders, for `n` fields in any nesting. The
  family is any list of orders, with or without repetitions.
* `family_length`: the size of a family given by patterns.
-/

namespace Cleap.Trace.Obs.FieldsEnv

/-! ## Counting lists without repetitions -/

section Count

variable {α : Type} [DecidableEq α]

/-- The number of lists without repetitions over `k` things. -/
def arrangements : Nat → Nat
  | 0 => 1
  | k + 1 => 1 + (k + 1) * arrangements k

theorem mem_without {m x : α} {t : List α} : x ∈ without m t ↔ x ∈ t ∧ x ≠ m := by
  unfold without
  rw [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]

theorem without_self {m : α} {t : List α} (h : m ∉ t) : without m t = t :=
  List.filter_eq_self.mpr fun x hx => by rw [decide_eq_false fun e : x = m => h (e ▸ hx)]; rfl

theorem without_length {m : α} : ∀ {xs : List α}, xs.Nodup → m ∈ xs → (without m xs).length + 1 = xs.length
  | x :: xs, h, hm => by
    obtain ⟨hx, h⟩ := List.nodup_cons.mp h
    by_cases e : x = m
    · subst e
      have : without x (x :: xs) = xs := by
        rw [without, List.filter_cons, decide_eq_true rfl]; exact without_self hx
      rw [this, List.length_cons]
    · have : without m (x :: xs) = x :: without m xs := by
        rw [without, List.filter_cons, decide_eq_false e]; rfl
      rw [this, List.length_cons, List.length_cons, without_length h ((List.mem_cons.mp hm).resolve_left (Ne.symm e))]

theorem filter_none {β : Type} {p : β → Bool} : ∀ l : List β, (∀ x, p x = false) → l.filter p = []
  | [], _ => rfl
  | x :: l, h => by rw [List.filter_cons, h x]; exact filter_none l h

/-- Leaving out the lists with `m` is the same as leaving out `m`. -/
theorem seqs_without (m : α) : ∀ (n : Nat) (xs : List α),
    (seqs xs n).filter (fun l => !decide (m ∈ l)) = seqs (without m xs) n
  | 0, _ => rfl
  | n + 1, xs => by
    have key : ∀ ys : List α, (ys.flatMap fun x => ((seqs xs n).filter fun l => !decide (x ∈ l)).map (x :: ·)).filter
        (fun l => !decide (m ∈ l)) =
        (without m ys).flatMap fun x => ((seqs (without m xs) n).filter fun l => !decide (x ∈ l)).map (x :: ·) := by
      intro ys
      induction ys with
      | nil => rfl
      | cons y ys ih =>
        rw [List.flatMap_cons, List.filter_append, ih, List.filter_map]
        by_cases e : y = m
        · subst e
          have none_ : ((seqs xs n).filter fun l => !decide (y ∈ l)).filter
              ((fun l => !decide (y ∈ l)) ∘ (y :: ·)) = [] :=
            filter_none _ fun l => by
              show (!decide (y ∈ y :: l)) = false
              rw [decide_eq_true List.mem_cons_self]; rfl
          have : without y (y :: ys) = without y ys := by rw [without, List.filter_cons, decide_eq_true rfl]; rfl
          rw [none_, this]
          rfl
        · have : without m (y :: ys) = y :: without m ys := by rw [without, List.filter_cons, decide_eq_false e]; rfl
          rw [this, List.flatMap_cons, ← seqs_without m n xs, List.filter_filter, List.filter_filter]
          refine congrArg (fun l => List.map (y :: ·) l ++ _) (List.filter_congr fun l _ => ?_)
          have : decide (m ∈ y :: l) = decide (m ∈ l) := decide_eq_decide.mpr
            ⟨fun h => (List.mem_cons.mp h).resolve_left (Ne.symm e), List.mem_cons_of_mem _⟩
          show ((!decide (m ∈ y :: l)) && _) = _
          rw [this, Bool.and_comm]
    show List.filter _ ([] :: _) = _
    rw [List.filter_cons, decide_eq_false List.not_mem_nil]
    exact congrArg ([] :: ·) (key xs)

theorem flatMap_length {β γ : Type} {f : β → List γ} {k : Nat} : ∀ {xs : List β}, (∀ x ∈ xs, (f x).length = k) →
    (xs.flatMap f).length = xs.length * k
  | [], _ => (Nat.zero_mul k).symm
  | x :: xs, h => by
    rw [List.flatMap_cons, List.length_append, h x List.mem_cons_self,
      flatMap_length fun y hy => h y (List.mem_cons_of_mem _ hy), List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem seqs_length : ∀ {n : Nat} {xs : List α}, xs.Nodup → xs.length ≤ n → (seqs xs n).length = arrangements xs.length
  | 0, [], _, _ => rfl
  | n + 1, [], _, _ => rfl
  | n + 1, x :: xs, h, hn => by
    show (_ :: List.flatMap _ _).length = _
    rw [List.length_cons, flatMap_length (k := arrangements xs.length) fun y hy => ?_]
    · exact Nat.add_comm ..
    have hl := without_length h hy
    rw [List.length_cons] at hl
    have hl := Nat.succ.inj hl
    have hd : (without y (x :: xs)).Nodup := h.sublist List.filter_sublist
    rw [List.length_map, seqs_without, seqs_length hd (hl ▸ Nat.le_of_succ_le_succ hn), hl]

theorem seqs_nodup : ∀ (n : Nat) {xs : List α}, xs.Nodup → (seqs xs n).Nodup
  | 0, _, _ => List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩
  | n + 1, xs, h => by
    refine List.nodup_cons.mpr ⟨fun h => ?_, ?_⟩
    · obtain ⟨x, _, h⟩ := List.mem_flatMap.mp h
      obtain ⟨_, _, e⟩ := List.mem_map.mp h
      cases e
    · refine List.pairwise_flatMap.mpr ⟨fun x _ => ?_, h.imp fun {x y} hxy l hx l' hy e => ?_⟩
      · exact List.pairwise_map.mpr (((seqs_nodup n h).sublist List.filter_sublist).imp fun h e => h (List.cons.inj e).2)
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
        exact hxy (List.cons.inj e).1

/-! ## One list of fields before the result -/

/-- The least number of tails, when `k` fields are left. -/
def low : Nat → Nat
  | 0 => 1
  | 1 => 2
  | k + 2 => arrangements (k + 1)

/-- **The tested tails at one place.** The targets are those of step REP29: at most one field, or not all. -/
theorem Passes.length {ws : List (List α)} {xs : List α} (hx : xs.Nodup) (h : Passes ws
    ((seqs xs xs.length).filter fun t => decide (t.length ≤ 1) || decide (t.length < xs.length)) xs) :
    low xs.length ≤ ws.length := by
  have two : ∀ {x : α} {l : List α}, xs = x :: l → 2 ≤ ws.length := fun {x l} e => by
    have hx : x ∈ xs := e ▸ List.mem_cons_self
    have ht : [x] ∈ (seqs xs xs.length).filter fun t => decide (t.length ≤ 1) || decide (t.length < xs.length) :=
      List.mem_filter.mpr ⟨mem_seqs_of (List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩)
        (fun y hy => List.mem_singleton.mp hy ▸ hx) (by rw [e]; exact Nat.succ_le_succ (Nat.zero_le _)), rfl⟩
    obtain ⟨w, hw, hxw⟩ := (h.2 x hx _ ht).2 List.mem_cons_self
    have ne : ([] : List α) ≠ w := fun e => by cases e; cases hxw
    exact length_le_of_nodup (l := [[], w]) (List.nodup_cons.mpr ⟨fun h => ne (List.mem_singleton.mp h),
      List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩⟩) fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact h.1
        · cases List.mem_singleton.mp hy; exact hw
  match hl : xs with
  | [] => exact List.length_pos_of_mem h.1
  | [_] => exact two rfl
  | x :: y :: l =>
    rw [← hl] at h hx
    have hx' : x ∈ xs := hl ▸ List.mem_cons_self
    have len := without_length hx hx'
    have hn : (without x xs).Nodup := hx.sublist List.filter_sublist
    have le : (without x xs).length ≤ xs.length := len ▸ Nat.le_succ _
    have size : (seqs (without x xs) xs.length).length = low (x :: y :: l).length := by
      rw [seqs_length hn le]
      refine congrArg arrangements (Nat.succ.inj ?_)
      rw [Nat.succ_eq_add_one, len, hl]
      rfl
    rw [← size]
    refine Nat.le_trans (length_le_of_nodup (xs := ws.map (without x)) (seqs_nodup _ hn) fun t ht => ?_)
      (Nat.le_of_eq (List.length_map _))
    have hm := of_mem_seqs ht
    have hd := nodup_of_mem_seqs ht
    have short : t.length < xs.length := by rw [← len]; exact Nat.lt_succ_of_le (length_le_of_nodup hd hm)
    obtain ⟨w, hw, e⟩ := (h.2 x hx' t (List.mem_filter.mpr ⟨mem_seqs_of hd (fun z hz => (mem_without.mp (hm z hz)).1)
      (Nat.le_of_lt short), by rw [decide_eq_true short, Bool.or_true]⟩)).1
    exact List.mem_map.mpr ⟨w, hw, e.trans (without_self fun h => (mem_without.mp (hm x h)).2 rfl)⟩

/-! ## All lists of fields before the result -/

/-- How many members each part of `n` things has. -/
def sizes : Nat → List Nat
  | 0 => [0]
  | n + 1 => sizes n ++ (sizes n).map (· + 1)

/-- The sum of `f k` over the parts of `n` things, where `k` things are left. -/
def total (f : Nat → Nat) (n : Nat) : Nat := ((sizes n).map fun j => f (n - j)).sum

omit [DecidableEq α] in
theorem parts_sizes : ∀ xs : List α, (parts xs).map List.length = sizes xs.length
  | [] => rfl
  | x :: xs => by
    have ih := parts_sizes xs
    show (parts xs ++ (parts xs).map (x :: ·)).map _ = sizes xs.length ++ (sizes xs.length).map (· + 1)
    rw [List.map_append, List.map_map, ← ih, List.map_map]
    rfl

omit [DecidableEq α] in
theorem sublist_of_parts : ∀ {xs g : List α}, g ∈ parts xs → g.Sublist xs
  | [], _, h => by cases List.mem_singleton.mp h; exact .slnil
  | x :: xs, g, h => by
    rcases List.mem_append.mp h with h | h
    · exact (sublist_of_parts h).cons x
    · obtain ⟨g', h', rfl⟩ := List.mem_map.mp h
      exact (sublist_of_parts h').cons_cons x

omit [DecidableEq α] in
theorem parts_nodup : ∀ {xs : List α}, xs.Nodup → (parts xs).Nodup
  | [], _ => List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩
  | x :: xs, h => by
    obtain ⟨hx, h⟩ := List.nodup_cons.mp h
    have ih := parts_nodup h
    refine List.nodup_append.mpr ⟨ih, List.pairwise_map.mpr (ih.imp fun h e => h (List.cons.inj e).2), ?_⟩
    rintro g hg g' hg' rfl
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg'
    exact hx ((sublist_of_parts hg).subset List.mem_cons_self)

omit [DecidableEq α] in
theorem split_length (p : α → Bool) : ∀ l : List α, (l.filter p).length + (l.filter fun x => !p x).length = l.length
  | [] => rfl
  | x :: l => by
    have ih := split_length p l
    rw [List.filter_cons, List.filter_cons]
    cases p x with
    | false => exact congrArg (· + 1) ih
    | true =>
      show (l.filter p).length + 1 + _ = l.length + 1
      rw [Nat.add_right_comm]
      exact congrArg (· + 1) ih

/-- What isn't in a part, counted. -/
theorem filter_length : ∀ {g xs : List α}, xs.Nodup → g.Nodup → (∀ x ∈ g, x ∈ xs) →
    (xs.filter fun x => !decide (x ∈ g)).length + g.length = xs.length
  | [], xs, _, _, _ => by
    rw [List.filter_eq_self.mpr fun x _ => by rw [decide_eq_false List.not_mem_nil]; rfl]; rfl
  | m :: g, xs, hx, hg, hm => by
    obtain ⟨hmg, hg⟩ := List.nodup_cons.mp hg
    have hmx := hm m List.mem_cons_self
    have e : (xs.filter fun x => !decide (x ∈ m :: g)) = (without m xs).filter fun x => !decide (x ∈ g) := by
      rw [without, List.filter_filter]
      refine List.filter_congr fun x _ => ?_
      rw [show decide (x ∈ m :: g) = (decide (x = m) || decide (x ∈ g)) from by
        rw [← Bool.decide_or]; exact decide_eq_decide.mpr List.mem_cons, Bool.not_or, Bool.and_comm]
    have hd : (without m xs).Nodup := hx.sublist List.filter_sublist
    rw [e, List.length_cons, ← Nat.add_assoc, filter_length hd hg fun x h =>
      mem_without.mpr ⟨hm x (List.mem_cons_of_mem _ h), fun e : x = m => hmg (e ▸ h)⟩]
    exact without_length hx hmx

end Count

variable {c : Ty}

theorem rest_length {g : List (Leaf c)} (hg : g ∈ parts (Leaf.all c)) :
    (rest g).length = (Leaf.all c).length - g.length := by
  have hs := sublist_of_parts hg
  have := filter_length (nodup_all c) ((nodup_all c).sublist hs) fun x _ => x.mem_all
  unfold rest
  omega

theorem sum_parts (f : Nat → Nat) :
    ((parts (Leaf.all c)).map fun g => f (rest g).length).sum = total f (Leaf.all c).length := by
  unfold total
  rw [← parts_sizes, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun g hg => congrArg f (rest_length hg))

/-- The orders with these fields before the result, counted together, are no more than all. -/
theorem sum_tails : ∀ {gs : List (List (Leaf c))}, gs.Nodup → ∀ F : List (List (Leaf c) × List (Leaf c)),
    (gs.map fun g => (tailsAt F g).length).sum ≤ F.length
  | [], _, _ => Nat.zero_le _
  | g :: gs, h, F => by
    obtain ⟨hg, h⟩ := List.nodup_cons.mp h
    have ih := sum_tails h (F.filter fun o => !decide (o.1 = g))
    have e : (gs.map fun g' => (tailsAt (F.filter fun o => !decide (o.1 = g)) g').length) =
        gs.map fun g' => (tailsAt F g').length := by
      refine List.map_congr_left fun g' hg' => ?_
      unfold tailsAt
      rw [List.filter_filter]
      refine congrArg (fun l => (List.map _ l).length) (List.filter_congr fun o _ => ?_)
      by_cases ho : o.1 = g'
      · rw [decide_eq_true ho, decide_eq_false fun e => hg (by rw [← e, ho]; exact hg')]; rfl
      · rw [decide_eq_false ho]; rfl
    rw [e] at ih
    rw [List.map_cons, List.sum_cons, ← split_length (fun o => decide (o.1 = g)) F, tailsAt, List.length_map]
    exact Nat.add_le_add_left ih _

/-- **A family that meets the condition isn't smaller than this.** -/
theorem least {F : List (List (Leaf c) × List (Leaf c))} (hF : Meets F) : total low (Leaf.all c).length ≤ F.length := by
  refine Nat.le_trans ?_ (sum_tails (parts_nodup (nodup_all c)) F)
  rw [← sum_parts]
  have : ∀ gs : List (List (Leaf c)), (∀ g ∈ gs, g ∈ parts (Leaf.all c)) →
      (gs.map fun g => low (rest g).length).sum ≤ (gs.map fun g => (tailsAt F g).length).sum := by
    intro gs
    induction gs with
    | nil => exact fun _ => Nat.le_refl _
    | cons g gs ih =>
      intro h
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      exact Nat.add_le_add ((hF g (h g List.mem_cons_self)).length (rest_nodup g))
        (ih fun g hg => h g (List.mem_cons_of_mem _ hg))
  exact this _ fun _ h => h

/-- The size of a family given by patterns. -/
theorem family_length (T : Patterns) (c : Ty) :
    (family T c).length = total (fun k => (T k).length) (Leaf.all c).length := by
  rw [← sum_parts fun k => (T k).length, family, List.length_flatMap]
  exact congrArg List.sum (List.map_congr_left fun g _ => List.length_map _)

end Cleap.Trace.Obs.FieldsEnv
