import Cleap.Bridge.REP71Glue

/-!
# Cleap.Bridge.REP82Pairs: two lists from what's left of them without each field (step REP82)

doc/TASK-LEAN-AFTER-928.md; doc/NOTE-TWO-SURPLUS-WORDS.md; doc/DESIGN.md D24, D33, Q22. For each field `m` two lists
are given, and nobody says which of them belongs to which list of another field. Are there two lists `p` and `q` that
leave these two without `m`, for every `m`?

* **`glue₂`**: the two lists, computed. **`glue₂_fits`**: with seven fields or more they are right, if any two pairs
  agree on what they share. `glue₂_nodup`: they have no repetitions and only the fields.
* **`pair_unique`**: with five fields or more there is no other pair, but for the order of the two.
* `vote`: a pair that agrees with five others, each time in one of two ways, agrees with all of them in the same way.

The way of the proof: tell the two lists of one field apart by what they say about two fields `x` and `y` (`keep`).
That gives an order of the two for all fields but `x` and `y`, five at least. For `x` and `y` themselves the five others
decide (`vote`). After that, step REP71 glues the first lists, and the second ones.
-/

namespace Cleap.Trace.Obs.FieldsEnv.TwoExtra

open Cleap.Trace.Obs.FieldsEnv.Extra (without_comm Parts glue glue_fits glue_nodup)

variable {α β : Type}

/-! ## Pairs without an order -/

/-- The same two things, in either order. Two equal ones count twice. -/
def Same₂ (u v : β × β) : Prop := u = v ∨ u = v.swap

instance [DecidableEq β] (u v : β × β) : Decidable (Same₂ u v) := inferInstanceAs (Decidable (_ ∨ _))

/-- Do the same with both. -/
def both {γ : Type} (f : β → γ) (u : β × β) : γ × γ := (f u.1, f u.2)

theorem Same₂.refl (u : β × β) : Same₂ u u := .inl rfl

theorem Same₂.symm {u v : β × β} : Same₂ u v → Same₂ v u
  | .inl h => .inl h.symm
  | .inr h => .inr (by rw [h, Prod.swap_swap])

theorem Same₂.trans {u v w : β × β} (h : Same₂ u v) (h' : Same₂ v w) : Same₂ u w := by
  rcases h with rfl | rfl
  · exact h'
  · rcases h' with rfl | rfl
    · exact .inr rfl
    · exact .inl (Prod.swap_swap _)

theorem Same₂.both {γ : Type} (f : β → γ) {u v : β × β} : Same₂ u v → Same₂ (both f u) (both f v)
  | .inl h => .inl (h ▸ rfl)
  | .inr h => .inr (h ▸ rfl)

/-- The same as multisets. -/
theorem same₂_iff_perm {a b c d : β} : Same₂ (a, b) (c, d) ↔ [a, b].Perm [c, d] := by
  constructor
  · rintro (h | h) <;> cases h
    · exact .refl _
    · exact .swap ..
  · intro h
    have ha : a ∈ [c, d] := h.subset List.mem_cons_self
    rcases List.mem_cons.mp ha with rfl | ha
    · cases List.singleton_perm_singleton.mp h.cons_inv
      exact .inl rfl
    · cases List.mem_singleton.mp ha
      cases List.singleton_perm_singleton.mp (h.trans (.swap ..)).cons_inv
      exact .inr rfl

variable [DecidableEq α]

/-! ## Five others decide -/

/-- Three fields determine two lists. -/
theorem eq_of_three {u v : List α × List α} {xs : List α} (hn : xs.Nodup) (h₃ : 3 ≤ xs.length)
    (h : ∀ m ∈ xs, both (without m) u = both (without m) v) : u = v := by
  have three : ∀ x y, ∃ m ∈ xs, m ≠ x ∧ m ≠ y := fun x y => by
    obtain ⟨m, hm, hf⟩ := Extra.another (few := [x, y]) hn h₃
    exact ⟨m, hm, fun e => hf (e ▸ List.mem_cons_self), fun e => hf (e ▸ List.mem_cons_of_mem _ List.mem_cons_self)⟩
  exact Prod.ext (eq_of_without three fun m hm => congrArg Prod.fst (h m hm))
    (eq_of_without three fun m hm => congrArg Prod.snd (h m hm))

theorem both_comm (m n : α) (u : List α × List α) :
    both (without m) (both (without n) u) = both (without n) (both (without m) u) :=
  Prod.ext (without_comm m n _) (without_comm m n _)

section Vote

variable {u : List α × List α} {v : α → List α × List α} {J : List α}

/-- If three agree in this way, all do. -/
theorem all_of_three (hv : ∀ j ∈ J, ∀ k ∈ J, j ≠ k → both (without k) (v j) = both (without j) (v k))
    (h : ∀ j ∈ J, Same₂ (both (without j) u) (v j)) {U : List α} (hU : U.Nodup) (h₃ : 3 ≤ U.length)
    (hs : ∀ j ∈ U, j ∈ J ∧ both (without j) u = v j) : ∀ j ∈ J, both (without j) u = v j := by
  intro j hj
  by_cases hm : j ∈ U
  · exact (hs j hm).2
  rcases h j hj with e | e
  · exact e
  refine eq_of_three hU h₃ fun k hk => ?_
  rw [hv j hj k (hs k hk).1 fun e => hm (e ▸ hk), ← (hs k hk).2, both_comm]

/-- **Five others decide.** The pair `u` agrees with each of them in one of two ways, and they agree with each other.
Then `u` agrees with all of them in the same way. -/
theorem vote (hJ : J.Nodup) (h₅ : 5 ≤ J.length)
    (hv : ∀ j ∈ J, ∀ k ∈ J, j ≠ k → both (without k) (v j) = both (without j) (v k))
    (h : ∀ j ∈ J, Same₂ (both (without j) u) (v j)) :
    (∀ j ∈ J, both (without j) u = v j) ∨ ∀ j ∈ J, both (without j) u.swap = v j := by
  have count : ∀ (p : α → Bool) (l : List α), (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
    intro p l
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.filter_cons, List.filter_cons, List.length_cons, ← ih]
      cases p x
      · exact (Nat.add_assoc ..).symm
      · exact Nat.add_right_comm ..
  let p : α → Bool := fun j => decide (both (without j) u = v j)
  by_cases h₃ : 3 ≤ (J.filter p).length
  · exact .inl (all_of_three hv h (hJ.sublist List.filter_sublist) h₃ fun j hj =>
      ⟨(List.mem_filter.mp hj).1, decide_eq_true_iff.mp (List.mem_filter.mp hj).2⟩)
  · have h₃ : 3 ≤ (J.filter fun x => !p x).length := by have := count p J; omega
    have h' : ∀ j ∈ J, Same₂ (both (without j) u.swap) (v j) := fun j hj =>
      Same₂.trans (.inr rfl) (h j hj)
    refine .inr (all_of_three hv h' (hJ.sublist List.filter_sublist) h₃ fun j hj => ⟨(List.mem_filter.mp hj).1, ?_⟩)
    obtain ⟨hj, hp⟩ := List.mem_filter.mp hj
    rcases h j hj with e | e
    · rw [show p j = true from decide_eq_true e] at hp; cases hp
    · show (both (without j) u).swap = v j
      rw [e, Prod.swap_swap]

end Vote

/-- **There is at most one pair with given parts**, but for the order of the two, with five fields or more. -/
theorem pair_unique {u v : List α × List α} {xs : List α} (hn : xs.Nodup) (h₅ : 5 ≤ xs.length)
    (h : ∀ m ∈ xs, Same₂ (both (without m) u) (both (without m) v)) : Same₂ u v := by
  have h₃ := Nat.le_trans (by decide : 3 ≤ 5) h₅
  rcases vote hn h₅ (fun j _ k _ _ => both_comm k j v) h with h | h
  · exact .inl (eq_of_three hn h₃ h)
  · exact .inr (by rw [← eq_of_three hn h₃ h, Prod.swap_swap])

/-! ## What a list says about two fields -/

/-- The list on the two fields `x` and `y`: which of them it has, and in which order. -/
def keep (x y : α) (w : List α) : List α := w.filter fun z => decide (z = x ∨ z = y)

theorem keep_without {x y m : α} (hx : m ≠ x) (hy : m ≠ y) (w : List α) : keep x y (without m w) = keep x y w := by
  unfold keep without
  rw [List.filter_filter]
  refine List.filter_congr fun z _ => ?_
  by_cases h : z = x ∨ z = y
  · have : z ≠ m := by rintro rfl; exact h.elim hx hy
    rw [decide_eq_true h, decide_eq_false this]; rfl
  · rw [decide_eq_false h]; rfl

/-- **Lists that say the same about any two fields are the same.** -/
theorem eq_of_keep {xs : List α} : ∀ {w v : List α}, (∀ x ∈ w, x ∈ xs) → (∀ x ∈ v, x ∈ xs) →
    (∀ x ∈ xs, ∀ y ∈ xs, keep x y w = keep x y v) → w = v
  | [], [], _, _, _ => rfl
  | [], y :: v, _, hv, h => by
    have := h y (hv y List.mem_cons_self) y (hv y List.mem_cons_self)
    rw [keep, keep, List.filter_cons, decide_eq_true (.inl rfl)] at this
    cases this
  | x :: w, [], hw, _, h => by
    have := h x (hw x List.mem_cons_self) x (hw x List.mem_cons_self)
    rw [keep, keep, List.filter_cons, decide_eq_true (.inl rfl)] at this
    cases this
  | x :: w, y :: v, hw, hv, h => by
    have e := h x (hw x List.mem_cons_self) y (hv y List.mem_cons_self)
    rw [keep, keep, List.filter_cons, List.filter_cons, decide_eq_true (.inl rfl), decide_eq_true (.inr rfl)] at e
    cases (List.cons.inj e).1
    refine congrArg (x :: ·) (eq_of_keep (fun z hz => hw z (List.mem_cons_of_mem _ hz))
      (fun z hz => hv z (List.mem_cons_of_mem _ hz)) fun a ha b hb => ?_)
    have e := h a ha b hb
    rw [keep, keep, List.filter_cons, List.filter_cons] at e
    cases hd : decide (x = a ∨ x = b) with
    | false => rw [hd] at e; exact e
    | true => rw [hd] at e; exact (List.cons.inj e).2

/-! ## The two lists -/

/-- **Pairs that agree**: each without its field, and any two of them on what they share, in either order. -/
structure Parts₂ (P : α → List α × List α) (xs : List α) : Prop where
  nodup : ∀ m ∈ xs, (P m).1.Nodup ∧ (P m).2.Nodup
  over : ∀ m ∈ xs, ∀ x, x ∈ (P m).1 ∨ x ∈ (P m).2 → x ∈ xs ∧ x ≠ m
  agree : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → Same₂ (both (without j) (P i)) (both (without i) (P j))

/-- A field `i` with two different lists, and two other fields about which they differ. The first one there is. -/
def clue (P : α → List α × List α) (xs : List α) : Option (α × α × α) :=
  (xs.flatMap fun i => (without i xs).flatMap fun x => (without i xs).map fun y => (i, x, y)).find? fun c =>
    !decide (keep c.2.1 c.2.2 (P c.1).1 = keep c.2.1 c.2.2 (P c.1).2)

/-- The list that says `a` about `x` and `y` comes first. -/
def aim (x y : α) (a : List α) (u : List α × List α) : List α × List α := if keep x y u.1 = a then u else u.swap

/-- **The pairs in one order.** For the two fields of the clue all others decide. -/
def orient (P : α → List α × List α) (xs : List α) (m : α) : List α × List α :=
  match clue P xs with
  | none => P m
  | some (i, x, y) =>
    let t := fun j => aim x y (keep x y (P i).1) (P j)
    if m = x ∨ m = y then
      if ∀ j ∈ without x (without y xs), both (without j) (P m) = both (without m) (t j) then P m else (P m).swap
    else t m

/-- **The two lists with these parts.** -/
def glue₂ (P : α → List α × List α) (xs : List α) : List α × List α :=
  (glue (fun m => (orient P xs m).1) xs, glue (fun m => (orient P xs m).2) xs)

theorem aim_same (x y : α) (a : List α) (u : List α × List α) : Same₂ (aim x y a u) u := by
  unfold aim; split
  · exact .inl rfl
  · exact .inr rfl

/-- It is one of the two orders of the pair. -/
theorem orient_same (P : α → List α × List α) (xs : List α) (m : α) : Same₂ (orient P xs m) (P m) := by
  unfold orient
  split
  · exact .refl _
  · dsimp only
    split
    · split
      · exact .refl _
      · exact .inr rfl
    · exact aim_same ..

section

variable {P : α → List α × List α} {xs : List α}

theorem clue_some {i x y : α} (h : clue P xs = some (i, x, y)) : i ∈ xs ∧ (x ∈ xs ∧ x ≠ i) ∧ (y ∈ xs ∧ y ≠ i) ∧
    keep x y (P i).1 ≠ keep x y (P i).2 := by
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  obtain ⟨i', hi, hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨x', hx, hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨y', hy, e⟩ := List.mem_map.mp hm
  cases e
  exact ⟨hi, mem_without.mp hx, mem_without.mp hy, of_decide_eq_false (Bool.not_eq_true' _ |>.mp hp)⟩

theorem clue_none (h : Parts₂ P xs) (hc : clue P xs = none) : ∀ m ∈ xs, (P m).1 = (P m).2 := by
  intro m hm
  refine eq_of_keep (xs := without m xs) (fun x hx => mem_without.mpr (h.over m hm x (.inl hx)))
    (fun x hx => mem_without.mpr (h.over m hm x (.inr hx))) fun x hx y hy => ?_
  have := List.find?_eq_none.mp hc (m, x, y) (List.mem_flatMap.mpr ⟨m, hm, List.mem_flatMap.mpr ⟨x, hx,
    List.mem_map.mpr ⟨y, hy, rfl⟩⟩⟩)
  by_cases e : keep x y (P m).1 = keep x y (P m).2
  · exact e
  · exact (this (by rw [decide_eq_false e]; rfl)).elim

/-- **In this order the pairs agree list by list.** -/
theorem orient_agree (hn : xs.Nodup) (h₇ : 7 ≤ xs.length) (h : Parts₂ P xs) : ∀ m ∈ xs, ∀ n ∈ xs, m ≠ n →
    both (without n) (orient P xs m) = both (without m) (orient P xs n) := by
  cases hc : clue P xs with
  | none =>
    have e : ∀ m, orient P xs m = P m := fun m => by unfold orient; rw [hc]
    intro m hm n hn' ne
    rw [e, e]
    rcases h.agree m hm n hn' ne with a | a
    · exact a
    · rw [a]
      show (without m (P n).2, without m (P n).1) = (without m (P n).1, without m (P n).2)
      rw [clue_none h hc n hn']
  | some c =>
    obtain ⟨i, x, y⟩ := c
    obtain ⟨hi, ⟨_, hx⟩, ⟨_, hy⟩, ne⟩ := clue_some hc
    let J := without x (without y xs)
    let t := fun j => aim x y (keep x y (P i).1) (P j)
    have hJ : ∀ {j}, j ∈ J ↔ j ∈ xs ∧ j ≠ y ∧ j ≠ x := fun {j} => by
      rw [mem_without, mem_without]; exact and_assoc
    have nJ : J.Nodup := (hn.sublist List.filter_sublist).sublist List.filter_sublist
    have shorter : ∀ (m : α) (l : List α), l.Nodup → l.length ≤ (without m l).length + 1 := fun m l hl => by
      by_cases hm : m ∈ l
      · exact Nat.le_of_eq (without_length hl hm).symm
      · rw [without_self hm]; exact Nat.le_succ _
    have h₅ : 5 ≤ J.length := by
      have a := shorter y xs hn
      have b := shorter x (without y xs) (hn.sublist List.filter_sublist)
      exact Nat.le_of_add_le_add_right (b := 2) (Nat.le_trans h₇ (Nat.le_trans a (Nat.add_le_add_right b 1)))
    -- What the two lists of a field say about `x` and `y`.
    have say : ∀ j ∈ J, both (keep x y) (t j) = both (keep x y) (P i) := by
      intro j hj
      obtain ⟨hj, jy, jx⟩ := hJ.mp hj
      have s : Same₂ (both (keep x y) (P j)) (both (keep x y) (P i)) := by
        by_cases e : j = i
        · exact .inl (e ▸ rfl)
        · have := (h.agree j hj i hi e).both (keep x y)
          unfold both at this ⊢
          rwa [keep_without hx.symm hy.symm, keep_without hx.symm hy.symm, keep_without jx jy, keep_without jx jy]
            at this
      rcases s with e | e
      · have a : t j = P j := ite_eq_left (congrArg Prod.fst e)
        rw [a]; exact e
      · have a : t j = (P j).swap := ite_eq_right fun a => ne (a.symm.trans (congrArg Prod.fst e))
        rw [a]
        show (both (keep x y) (P j)).swap = _
        rw [e, Prod.swap_swap]
    have inside : ∀ j ∈ J, ∀ k ∈ J, j ≠ k → both (without k) (t j) = both (without j) (t k) := by
      intro j hj k hk e
      have a : ∀ k, Same₂ (t k) (P k) := fun k => aim_same ..
      have s := ((a j).both (without k)).trans ((h.agree j (hJ.mp hj).1 k (hJ.mp hk).1 e).trans
        ((a k).both (without j)).symm)
      rcases s with s | s
      · exact s
      · have a := congrArg (keep x y) (congrArg Prod.fst s)
        change keep x y (without k (t j).1) = keep x y (without j (t k).2) at a
        rw [keep_without (hJ.mp hk).2.2 (hJ.mp hk).2.1, keep_without (hJ.mp hj).2.2 (hJ.mp hj).2.1] at a
        exact (ne ((congrArg Prod.fst (say j hj)).symm.trans (a.trans (congrArg Prod.snd (say k hk))))).elim
    have at_J : ∀ j ∈ J, orient P xs j = t j := fun j hj => by
      unfold orient; rw [hc]
      exact ite_eq_right fun e => e.elim (hJ.mp hj).2.2 (hJ.mp hj).2.1
    -- Any field agrees with all of `J`.
    have outside : ∀ m ∈ xs, ∀ j ∈ J, m ≠ j → both (without j) (orient P xs m) = both (without m) (t j) := by
      intro m hm j hj e
      by_cases hs : m = x ∨ m = y
      · have away : ∀ j ∈ J, m ≠ j := fun j hj e => by
          subst e; exact hs.elim (hJ.mp hj).2.2 (hJ.mp hj).2.1
        have v := vote (u := P m) (v := fun j => both (without m) (t j)) nJ h₅
          (fun j hj k hk e => by rw [both_comm, inside j hj k hk e, both_comm])
          (fun j hj => (h.agree m hm j (hJ.mp hj).1 (away j hj)).trans ((aim_same x y _ (P j)).both _).symm)
        have eq : orient P xs m = if ∀ j ∈ J, both (without j) (P m) = both (without m) (t j) then P m
            else (P m).swap := by
          unfold orient; rw [hc]; exact ite_eq_left hs
        rw [eq]
        by_cases a : ∀ j ∈ J, both (without j) (P m) = both (without m) (t j)
        · rw [ite_eq_left a]; exact a j hj
        · rw [ite_eq_right a]; exact (v.resolve_left a) j hj
      · have hmJ : m ∈ J := hJ.mpr ⟨hm, fun e => hs (.inr e), fun e => hs (.inl e)⟩
        rw [at_J m hmJ]; exact inside m hmJ j hj e
    intro m hm n hn' e
    by_cases hmJ : m ∈ J
    · rw [at_J m hmJ, outside n hn' m hmJ e.symm]
    by_cases hnJ : n ∈ J
    · rw [at_J n hnJ, outside m hm n hnJ e]
    refine eq_of_three nJ (Nat.le_trans (by decide) h₅) fun j hj => ?_
    rw [both_comm, outside m hm j hj fun e => hmJ (e ▸ hj), both_comm j m, outside n hn' j hj fun e => hnJ (e ▸ hj),
      both_comm]

/-- The lists of one side are the parts of a list. -/
theorem orient_parts (hn : xs.Nodup) (h₇ : 7 ≤ xs.length) (h : Parts₂ P xs) :
    Parts (fun m => (orient P xs m).1) xs ∧ Parts (fun m => (orient P xs m).2) xs := by
  have side : ∀ m ∈ xs, (orient P xs m).1.Nodup ∧ (orient P xs m).2.Nodup ∧
      (∀ x ∈ (orient P xs m).1, x ∈ xs ∧ x ≠ m) ∧ ∀ x ∈ (orient P xs m).2, x ∈ xs ∧ x ≠ m := by
    intro m hm
    have a := h.nodup m hm
    have b := h.over m hm
    rcases orient_same P xs m with e | e <;> rw [e]
    · exact ⟨a.1, a.2, fun x hx => b x (.inl hx), fun x hx => b x (.inr hx)⟩
    · exact ⟨a.2, a.1, fun x hx => b x (.inr hx), fun x hx => b x (.inl hx)⟩
  have g := orient_agree hn h₇ h
  exact ⟨⟨fun m hm => (side m hm).1, fun m hm => (side m hm).2.2.1,
      fun i hi j hj e => congrArg Prod.fst (g i hi j hj e)⟩,
    ⟨fun m hm => (side m hm).2.1, fun m hm => (side m hm).2.2.2, fun i hi j hj e => congrArg Prod.snd (g i hi j hj e)⟩⟩

/-- **Pairs that agree come from two lists**, with seven fields or more. The two may be equal, and they may be the same
without some field. -/
theorem glue₂_fits (hn : xs.Nodup) (h₇ : 7 ≤ xs.length) (h : Parts₂ P xs) :
    ∀ m ∈ xs, Same₂ (both (without m) (glue₂ P xs)) (P m) := by
  intro m hm
  have h₄ := Nat.le_trans (by decide : 4 ≤ 7) h₇
  obtain ⟨a, b⟩ := orient_parts hn h₇ h
  have e : both (without m) (glue₂ P xs) = orient P xs m :=
    Prod.ext (glue_fits hn h₄ a m hm) (glue_fits hn h₄ b m hm)
  exact e ▸ orient_same P xs m

/-- The two lists have no repetitions and only the fields. -/
theorem glue₂_nodup (hn : xs.Nodup) (h₇ : 7 ≤ xs.length) (h : Parts₂ P xs) :
    ((glue₂ P xs).1.Nodup ∧ ∀ x ∈ (glue₂ P xs).1, x ∈ xs) ∧ (glue₂ P xs).2.Nodup ∧ ∀ x ∈ (glue₂ P xs).2, x ∈ xs := by
  have h₄ := Nat.le_trans (by decide : 4 ≤ 7) h₇
  exact ⟨glue_nodup hn h₄ (orient_parts hn h₇ h).1, glue_nodup hn h₄ (orient_parts hn h₇ h).2⟩

/-- The parts of two lists agree. -/
theorem parts₂_of {u : List α × List α} (h₁ : u.1.Nodup ∧ ∀ x ∈ u.1, x ∈ xs) (h₂ : u.2.Nodup ∧ ∀ x ∈ u.2, x ∈ xs) :
    Parts₂ (fun m => both (without m) u) xs where
  nodup _ _ := ⟨h₁.1.sublist List.filter_sublist, h₂.1.sublist List.filter_sublist⟩
  over _ _ x hx := hx.elim (fun hx => ⟨h₁.2 x (mem_without.mp hx).1, (mem_without.mp hx).2⟩)
    fun hx => ⟨h₂.2 x (mem_without.mp hx).1, (mem_without.mp hx).2⟩
  agree i _ j _ _ := .inl (both_comm j i u)

/-- **In one statement**: with seven fields or more, pairs agree exactly if they come from two lists, and then `glue₂`
finds them. There is no other pair, but for the order of the two. -/
theorem pairs_iff (hn : xs.Nodup) (h₇ : 7 ≤ xs.length) : Parts₂ P xs ↔ ∃ u : List α × List α,
    (u.1.Nodup ∧ ∀ x ∈ u.1, x ∈ xs) ∧ (u.2.Nodup ∧ ∀ x ∈ u.2, x ∈ xs) ∧
      (∀ m ∈ xs, Same₂ (both (without m) u) (P m)) ∧
      ∀ v : List α × List α, (∀ m ∈ xs, Same₂ (both (without m) v) (P m)) → Same₂ v u := by
  constructor
  · intro h
    refine ⟨glue₂ P xs, (glue₂_nodup hn h₇ h).1, (glue₂_nodup hn h₇ h).2, glue₂_fits hn h₇ h, fun v hv => ?_⟩
    exact pair_unique hn (Nat.le_trans (by decide) h₇) fun m hm => (hv m hm).trans (glue₂_fits hn h₇ h m hm).symm
  · rintro ⟨u, h₁, h₂, hu, _⟩
    have h := parts₂_of (xs := xs) h₁ h₂
    refine ⟨fun m hm => ?_, fun m hm x hx => ?_, fun i hi j hj e => ?_⟩
    · have a := h.nodup m hm
      rcases (hu m hm).symm with e | e <;> rw [e]
      · exact a
      · exact ⟨a.2, a.1⟩
    · rcases (hu m hm).symm with e | e <;> rw [e] at hx
      · exact h.over m hm x hx
      · exact h.over m hm x hx.symm
    · exact ((hu i hi).both (without j)).symm.trans ((h.agree i hi j hj e).trans ((hu j hj).both (without i)))

/-- From the parts of two lists `glue₂` makes these lists again, in one of the two orders. -/
theorem glue₂_without {u : List α × List α} (hn : xs.Nodup) (h₇ : 7 ≤ xs.length)
    (h₁ : u.1.Nodup ∧ ∀ x ∈ u.1, x ∈ xs) (h₂ : u.2.Nodup ∧ ∀ x ∈ u.2, x ∈ xs) :
    Same₂ (glue₂ (fun m => both (without m) u) xs) u :=
  pair_unique hn (Nat.le_trans (by decide) h₇) (glue₂_fits hn h₇ (parts₂_of h₁ h₂))

end

end Cleap.Trace.Obs.FieldsEnv.TwoExtra
