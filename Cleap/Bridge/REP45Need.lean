import Cleap.Bridge.REP38Need
import Cleap.Bridge.REP45Link

/-!
# Cleap.Bridge.REP45Need: witnesses for any number of fields, and the orders under other names (step REP45)

doc/TASK-LEAN-AFTER-692.md; doc/DESIGN.md D24, Q22. `Cleap/Bridge/REP38Need.lean` has witnesses over four labels and
four coins. Here they have `k` labels and `n` coins.

* `Wit`, `Wit.agrees`, `Wit.move`: a witness, the orders in which its pieces agree, and its transport to the fields of
  any nesting, under any names.
* **`Wit.sees`**: if a witness over the labels differs in the orders `seen` alone, then the programs that it becomes
  differ in the orders with those names and agree in all the others.
* **`orders_names`**: the orders of any nesting of `k` bits are the orders over the labels with names. So counting them
  is counting labels, and no list of nestings is needed.
-/

namespace Cleap.Trace.Obs.Coins.Any

open KicsLean
open FieldsEnv

-- With this instance `i ∈ l` for labels would be decided by an equality whose laws use the axiom of choice.
attribute [-instance] Fin.instLinearOrderPackage

variable {k n : Nat}

/-- An order over the labels: the fields before the result, and those after it. -/
abbrev Label (k : Nat) : Type := List (Fin k) × List (Fin k)

/-! ## Several hidden fields -/

section Hidden

variable {α : Type} [DecidableEq α]

/-- `hide_iff` for each of the fields `H`. -/
theorem hidden_iff {F : α → Field n} {κ : α → Fin n} (p : Piece α × Piece α) (g t : List α) : ∀ (H : List α),
    (∀ i ∈ H, Own F i (κ i)) →
    (obs F (hidden H p).1 g t = obs F (hidden H p).2 g t ↔ ((∀ i ∈ H, i ∈ g) → obs F p.1 g t = obs F p.2 g t))
  | [], _ => ⟨fun h _ => h, fun h => h fun _ h => (List.not_mem_nil h).elim⟩
  | i :: H, o => by
    refine (hide_iff (o i List.mem_cons_self) _ _ g t).trans ?_
    rw [hidden_iff p g t H fun j hj => o j (List.mem_cons_of_mem _ hj), List.forall_mem_cons]
    exact ⟨fun h hi => h hi.1 hi.2, fun h hi hH => h ⟨hi, hH⟩⟩

end Hidden

/-! ## Witnesses -/

/-- An environment and two pieces over the labels. -/
structure Wit (k n : Nat) where
  /-- The fields that must come before the result, each with a coin of its own. -/
  behind : List (Fin k)
  own : Fin k → Fin n
  field : Fin k → Field n
  pieces : Piece (Fin k) × Piece (Fin k)
  hides : ∀ i ∈ behind, field i = .wait (own i) ∧ ∀ j, j ≠ i → (field j).Avoids (own i)

/-- Whether the two pieces agree in this order. -/
def Wit.agrees (w : Wit k n) (o : Label k) : Bool :=
  !(w.behind.all fun i => decide (i ∈ o.1)) || decide (obs w.field w.pieces.1 o.1 o.2 = obs w.field w.pieces.2 o.1 o.2)

theorem Wit.agrees_iff (w : Wit k n) (o : Label k) : w.agrees o = true ↔
    obs w.field (hidden w.behind w.pieces).1 o.1 o.2 = obs w.field (hidden w.behind w.pieces).2 o.1 o.2 := by
  rw [hidden_iff (κ := w.own) _ _ _ _ fun i hi => ⟨(w.hides i hi).1, (w.hides i hi).2⟩]
  unfold agrees
  rw [Bool.or_eq_true_iff, decide_eq_true_iff, Bool.not_eq_true']
  constructor
  · rintro (h | h) hi
    · rw [List.all_eq_true.mpr fun i h => decide_eq_true (hi i h)] at h
      cases h
    · exact h
  · intro h
    cases ha : w.behind.all fun i => decide (i ∈ o.1) with
    | false => exact .inl rfl
    | true => exact .inr (h fun i hi => of_decide_eq_true (List.all_eq_true.mp ha i hi))

/-! ## Names for the labels -/

/-- The `k` fields of `c` in some order. -/
structure Names (c : Ty) (k : Nat) where
  name : Fin k → Leaf c
  label : Leaf c → Fin k
  label_name : ∀ i, label (name i) = i
  name_label : ∀ l, name (label l) = l

variable {c : Ty}

/-- The names in a list. -/
def Names.ofList (p : List (Leaf c)) (hp : p.Nodup) (hk : p.length = k) (all : ∀ l, l ∈ p) : Names c k where
  name i := p[i.val]'(hk.symm ▸ i.isLt)
  label l := ⟨p.idxOf l, hk ▸ List.idxOf_lt_length_of_mem (all l)⟩
  label_name i := Fin.ext (hp.idxOf_getElem i.val (hk.symm ▸ i.isLt))
  name_label l := List.getElem_idxOf (List.idxOf_lt_length_of_mem (all l))

/-- **The witness with other names, in any nesting.** -/
theorem Wit.move (w : Wit k n) (π : Names c k) : ∃ (d : Tm [] c) (e e' : Tm [.shared c] .bit), ∀ o : Label k,
    SameOn d e e' (order (o.1.map π.name) (o.2.map π.name)) ↔ w.agrees o = true := by
  refine ⟨env fun l => w.field (π.label l), ((hidden w.behind w.pieces).1.map π.name).tm,
    ((hidden w.behind w.pieces).2.map π.name).tm, fun o => ?_⟩
  have e : (fun i => w.field (π.label (π.name i))) = w.field := funext fun i => congrArg _ (π.label_name i)
  rw [same_iff, obs_map, obs_map, e, w.agrees_iff]

/-! ## The orders over any list of names -/

section Lists

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- `orders` of step REP29, for any list `xs` of fields. -/
def ordersOf (xs : List α) : List (List α × List α) := (parts xs).flatMap fun g =>
  let r := xs.filter fun l => !decide (l ∈ g)
  ((seqs r r.length).filter fun t => decide (t.length ≤ 1) || decide (t.length < r.length)).map (g, ·)

theorem orders_eq (c : Ty) : orders c = ordersOf (Leaf.all c) := rfl

omit [DecidableEq α] in
theorem parts_sub : ∀ {xs g : List α}, g ∈ parts xs → ∀ l ∈ g, l ∈ xs
  | [], _, h, l, hl => by cases List.mem_singleton.mp h; cases hl
  | x :: xs, g, h, l, hl => by
    rcases List.mem_append.mp h with h | h
    · exact List.mem_cons_of_mem _ (parts_sub h l hl)
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
      rcases List.mem_cons.mp hl with rfl | hl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (parts_sub hg l hl)

/-- **A part is what the list says of its members**: so it is known from its members alone. -/
theorem parts_eq : ∀ {xs g : List α}, xs.Nodup → g ∈ parts xs → xs.filter (fun l => decide (l ∈ g)) = g
  | [], _, _, h => by cases List.mem_singleton.mp h; rfl
  | x :: xs, g, hx, h => by
    obtain ⟨hn, hx⟩ := List.nodup_cons.mp hx
    rw [List.filter_cons]
    rcases List.mem_append.mp h with h | h
    · rw [decide_eq_false fun hg => hn (parts_sub h x hg)]
      exact parts_eq hx h
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
      rw [decide_eq_true List.mem_cons_self]
      refine congrArg (x :: ·) (Eq.trans (List.filter_congr fun l hl => decide_eq_decide.mpr ?_) (parts_eq hx hg))
      exact List.mem_cons.trans ⟨fun h => h.resolve_left fun e => hn (e ▸ hl), .inr⟩

omit [DecidableEq α] in
theorem parts_take : ∀ (xs : List α) (i : Nat), xs.take i ∈ parts xs
  | [], i => by rw [List.take_nil]; exact List.mem_cons_self
  | x :: xs, 0 => List.mem_append_left _ (parts_take xs 0)
  | x :: xs, i + 1 => List.mem_append_right _ (List.mem_map.mpr ⟨_, parts_take xs i, rfl⟩)

omit [DecidableEq α] in
theorem parts_single : ∀ {xs : List α} {x : α}, x ∈ xs → [x] ∈ parts xs
  | y :: xs, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨[], parts_take xs 0, rfl⟩)
    · exact List.mem_append_left _ (parts_single h)

/-- The members of a part and the others are all there are. -/
theorem parts_length {xs g : List α} (hx : xs.Nodup) (hg : g ∈ parts xs) :
    (xs.filter fun l => !decide (l ∈ g)).length + g.length = xs.length := by
  have split : ∀ (p : α → Bool) (xs : List α), (xs.filter fun l => !p l).length + (xs.filter p).length = xs.length := by
    intro p xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.filter_cons, List.filter_cons]
      cases p x
      · exact (Nat.succ_add ..).trans (congrArg (· + 1) ih)
      · exact congrArg (· + 1) ih
  have h := split (fun l => decide (l ∈ g)) xs
  rwa [parts_eq hx hg] at h

/-- **Which orders there are**: at most one field after the result, or another field that isn't asked for at all. -/
theorem mem_ordersOf {xs : List α} (hx : xs.Nodup) {g t : List α} : (g, t) ∈ ordersOf xs ↔
    g ∈ parts xs ∧ t.Nodup ∧ (∀ l ∈ t, l ∈ xs ∧ l ∉ g) ∧ (t.length ≤ 1 ∨ ∃ b ∈ xs, b ∉ g ∧ b ∉ t) := by
  have mem : ∀ {l}, l ∈ xs.filter (fun l => !decide (l ∈ g)) ↔ l ∈ xs ∧ l ∉ g := fun {l} => by
    rw [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · intro h
    obtain ⟨g', hg, h⟩ := List.mem_flatMap.mp h
    obtain ⟨t', ht, e⟩ := List.mem_map.mp h
    cases e
    obtain ⟨h₁, h₂⟩ := List.mem_filter.mp ht
    refine ⟨hg, nodup_of_mem_seqs h₁, fun l hl => mem.mp (of_mem_seqs h₁ l hl), ?_⟩
    rcases Bool.or_eq_true_iff.mp h₂ with h | h
    · exact .inl (of_decide_eq_true h)
    · refine .inr ?_
      have h := of_decide_eq_true h
      cases hf : (xs.filter fun l => !decide (l ∈ g)).filter fun l => !decide (l ∈ t) with
      | nil =>
        refine (Nat.not_le.mpr h (length_le_of_nodup (hx.sublist List.filter_sublist) fun b hb => ?_)).elim
        refine Decidable.byContradiction fun hbt => ?_
        have : b ∈ (xs.filter fun l => !decide (l ∈ g)).filter fun l => !decide (l ∈ t) :=
          List.mem_filter.mpr ⟨hb, by rw [decide_eq_false hbt]; rfl⟩
        rw [hf] at this
        cases this
      | cons b l =>
        have hb := hf ▸ List.mem_cons_self (a := b) (l := l)
        obtain ⟨hb, ht⟩ := List.mem_filter.mp hb
        rw [Bool.not_eq_true', decide_eq_false_iff_not] at ht
        exact ⟨b, (mem.mp hb).1, (mem.mp hb).2, ht⟩
  · rintro ⟨hg, ht, hr, hl⟩
    have ht' : ∀ l ∈ t, l ∈ xs.filter fun l => !decide (l ∈ g) := fun l hl => mem.mpr (hr l hl)
    refine List.mem_flatMap.mpr ⟨g, hg, List.mem_map.mpr ⟨t, List.mem_filter.mpr
      ⟨mem_seqs_of ht ht' (length_le_of_nodup ht ht'), ?_⟩, rfl⟩⟩
    rcases hl with hl | ⟨b, hb, hbg, hbt⟩
    · rw [decide_eq_true hl]; rfl
    · refine Bool.or_eq_true_iff.mpr (.inr (decide_eq_true ?_))
      exact length_le_of_nodup (List.nodup_cons.mpr ⟨hbt, ht⟩) fun l hl => by
        rcases List.mem_cons.mp hl with rfl | hl
        · exact mem.mpr ⟨hb, hbg⟩
        · exact ht' l hl

/-- An order with other names. -/
def rename (f : α → β) (o : List α × List α) : List β × List β := (o.1.map f, o.2.map f)

section Rename

variable {f : α → β} (hf : ∀ {x y}, f x = f y → x = y)
include hf

omit [DecidableEq α] [DecidableEq β] in
theorem mem_rename {x : α} {l : List α} : f x ∈ l.map f ↔ x ∈ l :=
  ⟨fun h => let ⟨_, hy, e⟩ := List.mem_map.mp h; hf e ▸ hy, List.mem_map_of_mem⟩

theorem filter_rename (g : List α) : ∀ xs : List α, (xs.map f).filter (fun l => !decide (l ∈ g.map f)) =
    (xs.filter fun l => !decide (l ∈ g)).map f
  | [] => rfl
  | x :: xs => by
    rw [List.map_cons, List.filter_cons, List.filter_cons, decide_eq_decide.mpr (mem_rename hf), filter_rename g xs]
    cases decide (x ∈ g) <;> rfl

theorem seqs_rename (xs : List α) : ∀ n : Nat, seqs (xs.map f) n = (seqs xs n).map (·.map f)
  | 0 => rfl
  | n + 1 => by
    show [] :: _ = [] :: _
    refine congrArg _ ?_
    rw [List.flatMap_map, List.map_flatMap]
    refine congrArg (List.flatMap · xs) (funext fun x => ?_)
    rw [seqs_rename xs n, List.filter_map, List.map_map, List.map_map]
    refine congrArg _ (List.filter_congr fun l _ => ?_)
    exact congrArg _ (decide_eq_decide.mpr (mem_rename hf))

omit hf [DecidableEq α] [DecidableEq β] in
theorem parts_rename : ∀ xs : List α, parts (xs.map f) = (parts xs).map (·.map f)
  | [] => rfl
  | x :: xs => by
    show parts (xs.map f) ++ (parts (xs.map f)).map (f x :: ·) = (parts xs ++ (parts xs).map (x :: ·)).map _
    rw [parts_rename xs, List.map_append, List.map_map, List.map_map]
    rfl

/-- **The orders over the names are the orders over the labels, with names.** -/
theorem ordersOf_rename (xs : List α) : ordersOf (xs.map f) = (ordersOf xs).map (rename f) := by
  unfold ordersOf
  rw [parts_rename, List.flatMap_map, List.map_flatMap]
  refine congrArg (List.flatMap · (parts xs)) (funext fun g => ?_)
  simp only [filter_rename hf, seqs_rename hf, List.filter_map, List.map_map, List.length_map]
  refine congrArg _ (List.filter_congr fun t _ => ?_)
  simp only [Function.comp, List.length_map]

end Rename

end Lists

/-! ## The orders of a nesting, by labels -/

/-- All labels. -/
abbrev every (k : Nat) : List (Fin k) := List.finRange k

/-- The names in the list of all fields. -/
def Names.base (hk : (Leaf.all c).length = k) : Names c k := .ofList (Leaf.all c) (nodup_all c) hk (·.mem_all)

theorem Names.inj (π : Names c k) {i j : Fin k} (h : π.name i = π.name j) : i = j := by
  rw [← π.label_name i, h, π.label_name]

theorem Names.names_map (π : Names c k) (s : List (Leaf c)) : (s.map π.label).map π.name = s := by
  rw [List.map_map]
  exact (List.map_congr_left fun l _ => π.name_label l).trans (List.map_id _)

theorem Names.ofList_all {p : List (Leaf c)} (hp : p.Nodup) (hk : p.length = k) (all : ∀ l, l ∈ p) :
    (every k).map (Names.ofList p hp hk all).name = p := by
  refine List.ext_getElem (by rw [List.length_map, List.length_finRange, hk]) fun i h₁ h₂ => ?_
  rw [List.getElem_map, List.getElem_finRange]
  rfl

/-- **The orders of any nesting of `k` bits.** -/
theorem orders_names (hk : (Leaf.all c).length = k) :
    orders c = (ordersOf (every k)).map (rename (Names.base hk).name) := by
  have e : (every k).map (Names.base hk).name = Leaf.all c := Names.ofList_all (nodup_all c) hk (·.mem_all)
  rw [orders_eq, ← ordersOf_rename (Names.base hk).inj, e]

/-- The order with the names of the labels `s`, and the fields before the result as `orders` lists them. -/
def Names.put (π : Names c k) (s : Label k) : List (Leaf c) × List (Leaf c) :=
  ((Leaf.all c).filter fun l => decide (π.label l ∈ s.1), s.2.map π.name)

/-- The labels of an order, those before the result in their usual sequence. -/
def Names.norm (π : Names c k) (o : List (Leaf c) × List (Leaf c)) : Label k :=
  ((every k).filter fun i => decide (π.name i ∈ o.1), o.2.map π.label)

theorem Names.put_norm (π : Names c k) {o : List (Leaf c) × List (Leaf c)} (ho : o ∈ orders c) : π.put (π.norm o) = o := by
  obtain ⟨g, t⟩ := o
  have hg := ((mem_ordersOf (nodup_all c)).mp ho).1
  refine Prod.ext (Eq.trans (List.filter_congr fun l _ => decide_eq_decide.mpr ?_) (parts_eq (nodup_all c) hg)) (π.names_map t)
  show π.label l ∈ (every k).filter _ ↔ _
  rw [List.mem_filter, decide_eq_true_iff, π.name_label]
  exact ⟨fun h => h.2, fun h => ⟨List.mem_finRange _, h⟩⟩

theorem Names.norm_mem (π : Names c k) {o : List (Leaf c) × List (Leaf c)} (ho : o ∈ orders c) :
    π.norm o ∈ ordersOf (every k) := by
  obtain ⟨g, t⟩ := o
  obtain ⟨_, ht, hr, hl⟩ := (mem_ordersOf (nodup_all c)).mp ho
  have inj : ∀ {l l' : Leaf c}, π.label l = π.label l' → l = l' := fun {l l'} h => by
    rw [← π.name_label l, h, π.name_label]
  have mem : ∀ {l : Leaf c}, π.label l ∈ (π.norm (g, t)).1 → l ∈ g := fun {l} h => by
    have := of_decide_eq_true (List.mem_filter.mp h).2
    rwa [π.name_label] at this
  refine (mem_ordersOf (List.nodup_finRange k)).mpr ⟨filter_parts _ _, List.pairwise_map.mpr (ht.imp fun h e => h (inj e)),
    fun i hi => ?_, ?_⟩
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hi
    exact ⟨List.mem_finRange _, fun h => (hr l hl).2 (mem h)⟩
  · rcases hl with hl | ⟨b, _, hbg, hbt⟩
    · exact .inl ((List.length_map _).symm ▸ hl)
    · refine .inr ⟨π.label b, List.mem_finRange _, fun h => hbg (mem h), fun h => ?_⟩
      obtain ⟨l, hl, e⟩ := List.mem_map.mp h
      exact hbt (inj e ▸ hl)

theorem Names.norm_eq (π : Names c k) {a : List (Fin k)} (ha : a ∈ parts (every k)) (t : List (Fin k)) :
    π.norm (rename π.name (a, t)) = (a, t) := by
  refine Prod.ext (Eq.trans (List.filter_congr fun i _ => decide_eq_decide.mpr (mem_rename π.inj))
    (parts_eq (List.nodup_finRange k) ha)) ?_
  show (t.map π.name).map π.label = t
  rw [List.map_map]
  exact (List.map_congr_left fun i _ => π.label_name i).trans (List.map_id _)

theorem Names.put_eq (π : Names c k) {a : List (Fin k)} (ha : a.map π.name ∈ parts (Leaf.all c)) (t : List (Fin k)) :
    π.put (a, t) = rename π.name (a, t) := by
  refine Prod.ext (Eq.trans (List.filter_congr fun l _ => decide_eq_decide.mpr ?_) (parts_eq (nodup_all c) ha)) rfl
  show _ ↔ l ∈ a.map π.name
  rw [← π.name_label l, mem_rename π.inj, π.name_label]

/-- The witness differs in the orders `seen` alone. -/
def Wit.Only (w : Wit k n) (seen : List (Label k)) : Prop := ∀ o ∈ ordersOf (every k), w.agrees o = !decide (o ∈ seen)

instance (w : Wit k n) (seen : List (Label k)) : Decidable (w.Only seen) :=
  inferInstanceAs (Decidable (∀ o ∈ ordersOf (every k), _))

/-- For the pieces of `swap` it is enough to compute `blind`. -/
theorem Wit.only_swap {w : Wit k n} {seen : List (Label k)} (i : Fin k) (κ : Fin n) (hp : w.pieces = swap i)
    (hi : w.field i = .wait κ) (h : ∀ o ∈ ordersOf (every k), (!(w.behind.all fun j => decide (j ∈ o.1)) ||
      blind w.field κ o.2 (reads w.field o.1 St.none)) = !decide (o ∈ seen)) : w.Only seen := fun o ho => by
  rw [← h o ho]
  unfold agrees
  rw [hp]
  exact congrArg _ (Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (swap_iff hi o.1 o.2)))

/-- **The programs of a witness differ in the orders with the names of `seen`, and in no others.** The names are any, and
so is the nesting of the fields. -/
theorem Wit.sees {w : Wit k n} {seen : List (Label k)} (h : w.Only seen) (π : Names c k) :
    ∃ (d : Tm [] c) (e e' : Tm [.shared c] .bit), ∀ o ∈ orders c, SameOn d e e' (order o.1 o.2) ↔ π.norm o ∉ seen := by
  obtain ⟨d, e, e', hw⟩ := w.move π
  refine ⟨d, e, e', fun o ho => ?_⟩
  have key := hw (π.norm o)
  rw [h _ (π.norm_mem ho), Bool.not_eq_true', decide_eq_false_iff_not] at key
  refine Iff.trans ?_ key
  have e₂ : (π.norm o).2.map π.name = o.2 := π.names_map _
  have mem : ∀ l, l ∈ (π.norm o).1.map π.name ↔ l ∈ o.1 := fun l => by
    rw [← π.name_label l, mem_rename π.inj]
    show _ ∈ (every k).filter _ ↔ _
    rw [List.mem_filter, decide_eq_true_iff]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_finRange _, h⟩⟩
  rw [e₂]
  exact ⟨before (fun l => (mem l).mpr) fun l => (mem l).mp, before (fun l => (mem l).mp) fun l => (mem l).mpr⟩

/-- Names that begin with the fields `s`. -/
theorem Names.start (hk : (Leaf.all c).length = k) {s : List (Leaf c)} (hs : s.Nodup) : ∃ π : Names c k,
    ∃ r, (every k).map π.name = s ++ r := by
  let r := (Leaf.all c).filter fun l => !decide (l ∈ s)
  have hr : ∀ l, l ∈ r ↔ l ∉ s := fun l => mem_rest (g := s)
  have hn : (s ++ r).Nodup := List.nodup_append.mpr ⟨hs, (nodup_all c).sublist List.filter_sublist,
    fun x hx y hy e => (hr y).mp hy (e ▸ hx)⟩
  have all : ∀ l, l ∈ s ++ r := fun l => List.mem_append.mpr <| by
    by_cases hl : l ∈ s
    · exact .inl hl
    · exact .inr ((hr l).mpr hl)
  have len : (s ++ r).length = k := Nat.le_antisymm
    (hk ▸ length_le_of_nodup hn fun l _ => l.mem_all) (hk ▸ length_le_of_nodup (nodup_all c) fun l _ => all l)
  exact ⟨.ofList (s ++ r) hn len all, r, Names.ofList_all hn len all⟩

end Cleap.Trace.Obs.Coins.Any
