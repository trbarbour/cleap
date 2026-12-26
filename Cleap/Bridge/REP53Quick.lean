import Cleap.Bridge.REP46Bound

/-!
# Cleap.Bridge.REP53Quick: a faster check for a family of orders, and what a least one looks like (step REP53)

doc/TASK-LEAN-AFTER-754.md; doc/DESIGN.md D24, D33, Q22. Step REP46 has a condition on the tails of a family of orders
(`Passes`) that makes the family enough. Its checks compare each tail that is wanted with each that is there.

* `fills`: whether a list has all lists without repetitions over some things. It sorts the list by the first member, then
  by the second, and so on, so each member of each list is looked at a few times only. **`fills_iff`**: it says so exactly.
* `quick`, **`quick_passes`**: the condition of step REP46 by this check.
* **`one_each`, `left_wanted`**: if there are no more tails than the condition needs, any two of them differ also without
  any one field, and each without a field is a list without repetitions over the others. **`nodup`**: so none is there
  twice, and none has a field twice.
* **`no_exchange`**: and no tail can be exchanged for another list.
-/

namespace Cleap.Trace.Obs.FieldsEnv

section Check

variable {α : Type} [DecidableEq α]

/-- What follows `x` in the lists that begin with it. -/
def under (x : α) : List (List α) → List (List α)
  | [] => []
  | [] :: ws => under x ws
  | (y :: w) :: ws => if y = x then w :: under x ws else under x ws

theorem mem_under {x : α} {w : List α} : ∀ {ws : List (List α)}, w ∈ under x ws ↔ x :: w ∈ ws
  | [] => ⟨nofun, nofun⟩
  | [] :: ws => by
    show w ∈ under x ws ↔ _
    rw [mem_under, List.mem_cons]
    exact ⟨.inr, fun h => h.resolve_left nofun⟩
  | (y :: v) :: ws => by
    show w ∈ (if y = x then v :: under x ws else under x ws) ↔ _
    rw [List.mem_cons, List.cons.injEq]
    by_cases h : y = x
    · rw [ite_eq_left h, List.mem_cons, mem_under]
      exact or_congr_left ⟨fun e => ⟨h.symm, e⟩, And.right⟩
    · rw [ite_eq_right h, mem_under]
      exact ⟨.inr, fun e => e.resolve_left fun e => h e.1.symm⟩

/-- Whether the empty list is there. -/
def bare : List (List α) → Bool
  | [] => false
  | [] :: _ => true
  | (_ :: _) :: ws => bare ws

omit [DecidableEq α] in
theorem bare_iff : ∀ {ws : List (List α)}, bare ws = true ↔ [] ∈ ws
  | [] => ⟨nofun, nofun⟩
  | [] :: _ => ⟨fun _ => List.mem_cons_self, fun _ => rfl⟩
  | (y :: v) :: ws => by
    show bare ws = true ↔ _
    rw [bare_iff, List.mem_cons]
    exact ⟨.inr, fun h => h.resolve_left nofun⟩

/-- Whether all lists without repetitions over `xs`, of at most this length, are there. -/
def fills : Nat → List (List α) → List α → Bool
  | 0, ws, _ => bare ws
  | n + 1, ws, xs => bare ws && xs.all fun x => fills n (under x ws) (without x xs)

theorem fills_iff : ∀ {n : Nat} {ws : List (List α)} {xs : List α}, fills n ws xs = true ↔ ∀ t ∈ seqs xs n, t ∈ ws
  | 0, ws, xs => bare_iff.trans ⟨fun h t ht => List.mem_singleton.mp ht ▸ h, fun h => h _ List.mem_cons_self⟩
  | n + 1, ws, xs => by
    unfold fills
    rw [Bool.and_eq_true, bare_iff, List.all_eq_true]
    constructor
    · rintro ⟨h₀, h⟩ t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact h₀
      obtain ⟨x, hx, ht⟩ := List.mem_flatMap.mp ht
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ht
      exact mem_under.mp (fills_iff.mp (h x hx) l (seqs_without x n xs ▸ hl))
    · refine fun h => ⟨h _ List.mem_cons_self, fun x hx => fills_iff.mpr fun l hl => mem_under.mpr (h _ ?_)⟩
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨l, (seqs_without x n xs).symm ▸ hl, rfl⟩⟩)

/-- The check for the field `m`: without it the tails are all lists over the others, and some tail has it. -/
def quickAt (ws : List (List α)) (xs : List α) (m : α) : Bool :=
  ws.any (·.contains m) && fills xs.length (ws.map (without m)) (without m xs)

/-- **The check.** -/
def quick (ws : List (List α)) (xs : List α) : Bool := bare ws && xs.all (quickAt ws xs)

/-- It is `covers` of step REP46, computed in another way. -/
theorem quick_covers {ws : List (List α)} {xs : List α} : quick ws xs = covers ws xs := by
  rw [Bool.eq_iff_iff]
  unfold quick covers quickAt
  rw [Bool.and_eq_true, Bool.and_eq_true, bare_iff, List.contains_iff_mem, List.all_eq_true, List.all_eq_true]
  refine and_congr Iff.rfl (forall_congr' fun m => imp_congr Iff.rfl ?_)
  rw [Bool.and_eq_true, Bool.and_eq_true, fills_iff, List.all_eq_true]
  exact and_congr Iff.rfl (forall_congr' fun _ => imp_congr Iff.rfl List.contains_iff_mem.symm)

/-- **It implies the condition**, also for the tails that have every field. -/
theorem quick_passes {ws ts : List (List α)} {xs : List α} (h : quick ws xs = true)
    (ht : ∀ t ∈ ts, t ∈ seqs xs xs.length) : Passes ws ts xs :=
  covers_passes (quick_covers.symm.trans h) ht

end Check

/-! ## Families of the least size -/

section Tight

/-- **No room for others**: a list that is no longer than `l`, and has all of `l`, has nothing else and nothing twice. -/
theorem no_room {β : Type} {l p q : List β} {u : β} (hl : l.Nodup) (hs : ∀ x ∈ l, x ∈ p ++ u :: q)
    (hle : (p ++ u :: q).length ≤ l.length) : u ∈ l ∧ u ∉ p ++ q := by
  have len : (p ++ u :: q).length = (p ++ q).length + 1 := by
    rw [List.length_append, List.length_append, List.length_cons]; rfl
  have no : ¬ ∀ x ∈ l, x ∈ p ++ q := fun h => by
    have := length_le_of_nodup hl h
    omega
  have back : ∀ {x}, x ∈ p ++ u :: q → x = u ∨ x ∈ p ++ q := fun {x} h => by
    rcases List.mem_append.mp h with h | h
    · exact .inr (List.mem_append_left _ h)
    · exact (List.mem_cons.mp h).imp id (List.mem_append_right _)
  refine ⟨?_, fun hu => no fun x hx => (back (hs x hx)).elim (· ▸ hu) id⟩
  -- If `u` weren't in `l`, all of `l` would be among the others.
  have dec : ∀ {l' : List β}, (∀ x ∈ l', x ∈ p ++ u :: q) → u ∈ l' ∨ ∀ x ∈ l', x ∈ p ++ q := fun {l'} => by
    induction l' with
    | nil => exact fun _ => .inr nofun
    | cons y l' ih =>
      intro h
      rcases back (h y List.mem_cons_self) with rfl | hy
      · exact .inl List.mem_cons_self
      · refine (ih fun x hx => h x (List.mem_cons_of_mem _ hx)).imp (List.mem_cons_of_mem _) fun h x hx => ?_
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hy
        · exact h x hx
  exact (dec hs).resolve_right no

variable {α : Type} [DecidableEq α]

/-- The tails that the condition wants, for `xs` left: those of step REP29. -/
abbrev wanted (xs : List α) : List (List α) :=
  (seqs xs xs.length).filter fun t => decide (t.length ≤ 1) || decide (t.length < xs.length)

/-- Every list without repetitions over the other fields is a tail without `m`. -/
theorem Passes.onto {ws : List (List α)} {xs : List α} (hx : xs.Nodup) (h : Passes ws (wanted xs) xs) {m : α}
    (hm : m ∈ xs) : ∀ u ∈ seqs (without m xs) xs.length, u ∈ ws.map (without m) := fun u hu => by
  have hin := of_mem_seqs hu
  have hd := nodup_of_mem_seqs hu
  have short : u.length < xs.length := by
    rw [← without_length hx hm]
    exact Nat.lt_succ_of_le (length_le_of_nodup hd hin)
  obtain ⟨w, hw, e⟩ := (h.2 m hm u (List.mem_filter.mpr ⟨mem_seqs_of hd (fun z hz => (mem_without.mp (hin z hz)).1)
    (Nat.le_of_lt short), by rw [decide_eq_true short, Bool.or_true]⟩)).1
  exact List.mem_map.mpr ⟨w, hw, e.trans (without_self fun h => (mem_without.mp (hin m h)).2 rfl)⟩

/-- **In a family of the least size each tail does its own work**: without any field `m` it is a list without repetitions
over the others, and no other tail is the same without `m`. -/
theorem one_each {p q : List (List α)} {w : List α} {xs : List α} (hx : xs.Nodup) (h₂ : 2 ≤ xs.length)
    (h : Passes (p ++ w :: q) (wanted xs) xs) (hl : (p ++ w :: q).length ≤ low xs.length) {m : α} (hm : m ∈ xs) :
    without m w ∈ seqs (without m xs) xs.length ∧ ∀ v ∈ p ++ q, without m v ≠ without m w := by
  have hn : (without m xs).Nodup := hx.sublist List.filter_sublist
  have len := without_length hx hm
  have size : (seqs (without m xs) xs.length).length = low xs.length := by
    rw [seqs_length hn (len ▸ Nat.le_succ _)]
    generalize without m xs = r at len
    match hk : xs.length, h₂ with
    | k + 2, _ =>
      rw [hk] at len
      exact congrArg arrangements (Nat.succ.inj len)
  have H := h.onto hx hm
  rw [List.map_append, List.map_cons] at H
  obtain ⟨h₁, h₂⟩ := no_room (seqs_nodup _ hn) H (by
    rw [size, ← List.map_cons, ← List.map_append, List.length_map]; exact hl)
  exact ⟨h₁, fun v hv e => h₂ (e ▸ List.map_append ▸ List.mem_map_of_mem hv)⟩

/-- A list has no repetitions, if it has none without `m` and none without `m'`. -/
theorem nodup_of_two {m m' : α} (hm : m ≠ m') : ∀ {w : List α}, (without m w).Nodup → (without m' w).Nodup → w.Nodup
  | [], _, _ => .nil
  | x :: w, h, h' => by
    have keep : ∀ {k : α}, x ≠ k → without k (x :: w) = x :: without k w := fun e => by
      rw [without, List.filter_cons, decide_eq_false e]; rfl
    have no : ∀ {k : α}, x ≠ k → (without k (x :: w)).Nodup → x ∉ w := fun e h hx =>
      (List.nodup_cons.mp (keep e ▸ h)).1 (mem_without.mpr ⟨hx, e⟩)
    have sub : ∀ k, (without k w).Sublist (without k (x :: w)) := fun k => (List.sublist_cons_self x w).filter _
    refine List.nodup_cons.mpr ⟨?_, nodup_of_two hm (h.sublist (sub m)) (h'.sublist (sub m'))⟩
    by_cases e : x = m
    · exact no (fun e' => hm (e.symm.trans e')) h'
    · exact no e h

/-- So no tail is there twice, and each is a list without repetitions over the fields that are left. -/
theorem nodup {ws : List (List α)} {xs : List α} (hx : xs.Nodup) (h₂ : 2 ≤ xs.length) (h : Passes ws (wanted xs) xs)
    (hl : ws.length ≤ low xs.length) : ws.Nodup ∧ ∀ w ∈ ws, w.Nodup ∧ ∀ x ∈ w, x ∈ xs := by
  obtain ⟨m, m', hm, hm', ne⟩ : ∃ m m', m ∈ xs ∧ m' ∈ xs ∧ m ≠ m' := by
    match xs, h₂, hx with
    | m :: m' :: _, _, hx => exact ⟨m, m', List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self, fun e =>
        (List.nodup_cons.mp hx).1 (e ▸ List.mem_cons_self)⟩
  constructor
  · have : ∀ p q, ws = p ++ q → q.Nodup := fun p q => by
      induction q generalizing p with
      | nil => exact fun _ => .nil
      | cons w q ih =>
        intro e
        refine List.nodup_cons.mpr ⟨fun hw => ?_, ih (p ++ [w]) (by rw [e, List.append_assoc]; rfl)⟩
        exact (one_each hx h₂ (e ▸ h) (e ▸ hl) hm).2 w (List.mem_append_right _ hw) rfl
    exact this [] ws rfl
  · intro w hw
    obtain ⟨p, q, rfl⟩ := List.append_of_mem hw
    have a := (one_each hx h₂ h hl hm).1
    have b := (one_each hx h₂ h hl hm').1
    refine ⟨nodup_of_two ne (nodup_of_mem_seqs a) (nodup_of_mem_seqs b), fun x hxw => ?_⟩
    by_cases e : x = m
    · exact e ▸ hm
    · exact (mem_without.mp (of_mem_seqs a x (mem_without.mpr ⟨hxw, e⟩))).1

/-- Two lists that are the same without any one of the fields are the same, if there are fields enough. For two fields they
needn't be: `[a, b]` and `[b, a]`. -/
theorem eq_of_without {xs : List α} (three : ∀ x y, ∃ m ∈ xs, m ≠ x ∧ m ≠ y) : ∀ {w v : List α},
    (∀ m ∈ xs, without m w = without m v) → w = v := by
  have keep : ∀ {k x : α} {w : List α}, k ≠ x → without k (x :: w) = x :: without k w := fun e => by
    rw [without, List.filter_cons, decide_eq_false (Ne.symm e)]; rfl
  have skip : ∀ {x : α} {w : List α}, without x (x :: w) = without x w := by
    intro x w
    rw [without, List.filter_cons, decide_eq_true rfl]; rfl
  intro w
  induction w with
  | nil =>
    intro v h
    match v with
    | [] => rfl
    | y :: v =>
      obtain ⟨m, hm, e, _⟩ := three y y
      have := h m hm
      rw [keep e] at this
      cases this
  | cons x w ih =>
    intro v h
    match v with
    | [] =>
      obtain ⟨m, hm, e, _⟩ := three x x
      have := h m hm
      rw [keep e] at this
      cases this
    | y :: v =>
      obtain ⟨m, hm, e, e'⟩ := three x y
      have := h m hm
      rw [keep e, keep e'] at this
      cases (List.cons.inj this).1
      refine congrArg (x :: ·) (ih fun k hk => ?_)
      have := h k hk
      by_cases ek : k = x
      · subst ek
        rwa [skip, skip] at this
      · rw [keep ek, keep ek] at this
        exact (List.cons.inj this).2

/-- **No tail of a least family can be exchanged for another list**, whatever it is. -/
theorem no_exchange {p q : List (List α)} {w v : List α} {xs : List α} (hx : xs.Nodup) (h₂ : 2 ≤ xs.length)
    (three : ∀ x y, ∃ m ∈ xs, m ≠ x ∧ m ≠ y) (hl : (p ++ w :: q).length ≤ low xs.length)
    (hw : Passes (p ++ w :: q) (wanted xs) xs) (hv : Passes (p ++ v :: q) (wanted xs) xs) : w = v := by
  have hl' : (p ++ v :: q).length ≤ low xs.length := by
    rw [List.length_append, List.length_cons] at hl ⊢; exact hl
  refine eq_of_without three fun m hm => ?_
  obtain ⟨a, b⟩ := one_each hx h₂ hv hl' hm
  obtain ⟨u, hu, e⟩ := List.mem_map.mp (hw.onto hx hm _ a)
  rcases List.mem_append.mp hu with hu | hu
  · exact (b u (List.mem_append_left _ hu) e).elim
  · rcases List.mem_cons.mp hu with rfl | hu
    · exact e
    · exact (b u (List.mem_append_right _ hu) e).elim

end Tight

end Cleap.Trace.Obs.FieldsEnv
