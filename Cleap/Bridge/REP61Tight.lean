import Cleap.Bridge.REP53Quick

/-!
# Cleap.Bridge.REP61Tight: the structure of a table in which each tail does its own work (step REP61)

doc/TASK-LEAN-AFTER-811.md; doc/DESIGN.md D24, D33, Q22. A table is a list of tails over the fields that are left. Step
REP53 found that in a table of the least size each tail does its own work. Here that is the definition, and the rest
follows from it.

* **`Tight`**: the empty tail is there, and erasing any one field gives each list over the others exactly once.
  **`tight_iff`**: for two fields or more these are the tables of the least size that meet the condition of step REP46.
  `tight_quick` is a check.
* `keep`, **`Tight.keep`**: the tails over some of the fields only are a tight table for these. Whole tails are left out
  here. `Tight.erased` is about the other thing, erasing a field from every tail: with three fields or more the result
  is never tight.
* `Tight.no_single`, **`Tight.one_way`**, **`Tight.trans`**: no tail has one field only. Of the two orders of a pair
  exactly one is there. These orders have no cycle. **`Tight.three`**: three fields come in the reverse order.
* **`oneTable_meets`, `oneTable_length`**: one tight table for all fields gives the orders for every place, by leaving
  out the tails with fields that were asked for before. So it gives a family of the least size.
* `move`, `move_back`: a permutation of the fields that takes one listing of them to another, and its inverse.
  **`normalize`**: for each tight table and each listing there is one that makes all pairs run along the listing.
-/

namespace Cleap.Trace.Obs.FieldsEnv

variable {α : Type} [DecidableEq α]

/-! ## Tables -/

/-- **A tight table** for the fields `xs`. Without `m` its tails are the lists without repetitions over the other
fields, each exactly once (`each`, `once`). -/
structure Tight (ws : List (List α)) (xs : List α) : Prop where
  empty : [] ∈ ws
  distinct : ws.Nodup
  nodup : ∀ w ∈ ws, w.Nodup
  over : ∀ w ∈ ws, ∀ x ∈ w, x ∈ xs
  each : ∀ m ∈ xs, ∀ u : List α, u.Nodup → (∀ x ∈ u, x ∈ xs ∧ x ≠ m) → ∃ w ∈ ws, without m w = u
  once : ∀ m ∈ xs, ∀ w ∈ ws, ∀ v ∈ ws, without m w = without m v → w = v

/-- Only which fields there are counts, not how they are listed. -/
theorem Tight.congr {ws : List (List α)} {xs ys : List α} (h : Tight ws xs) (e : ∀ x, x ∈ xs ↔ x ∈ ys) :
    Tight ws ys where
  empty := h.empty
  distinct := h.distinct
  nodup := h.nodup
  over w hw x hx := (e x).mp (h.over w hw x hx)
  each m hm u hu hs := h.each m ((e m).mpr hm) u hu fun x hx => ⟨(e x).mpr (hs x hx).1, (hs x hx).2⟩
  once m hm := h.once m ((e m).mpr hm)

/-- Lists that differ stay different under a function that takes no two of them to one. -/
theorem nodup_map {β γ : Type} {f : β → γ} : ∀ {l : List β}, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) →
    (l.map f).Nodup
  | [], _, _ => .nil
  | x :: l, h, hf => by
    obtain ⟨hx, h⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_map h fun y hy z hz =>
      hf y (List.mem_cons_of_mem _ hy) z (List.mem_cons_of_mem _ hz)⟩
    obtain ⟨y, hy, e⟩ := List.mem_map.mp hm
    exact hx (hf y (List.mem_cons_of_mem _ hy) x List.mem_cons_self e ▸ hy)

omit [DecidableEq α] in
theorem two_of {xs : List α} (hx : xs.Nodup) (h₂ : 2 ≤ xs.length) : ∃ m m', m ∈ xs ∧ m' ∈ xs ∧ m ≠ m' :=
  match xs, h₂, hx with
  | m :: m' :: _, _, hx => ⟨m, m', List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self, fun e =>
      (List.nodup_cons.mp hx).1 (e ▸ List.mem_cons_self)⟩

/-- **The tight tables are those of the least size** that meet the condition of step REP46. With one field they aren't:
the table with the empty tail only is tight, and never tests that field. -/
theorem tight_iff {ws : List (List α)} {xs : List α} (hx : xs.Nodup) (h₂ : 2 ≤ xs.length) :
    Tight ws xs ↔ Passes ws (wanted xs) xs ∧ ws.length ≤ low xs.length := by
  have some_other : ∀ m ∈ xs, ∃ m' ∈ xs, m' ≠ m := fun m _ => by
    obtain ⟨a, b, ha, hb, ne⟩ := two_of hx h₂
    by_cases e : a = m
    · exact ⟨b, hb, fun e' => ne (e.trans e'.symm)⟩
    · exact ⟨a, ha, e⟩
  constructor
  · intro h
    refine ⟨⟨h.empty, fun m hm t ht => ⟨?_, fun _ => ?_⟩⟩, ?_⟩
    · have ht := (List.mem_filter.mp ht).1
      exact h.each m hm _ ((nodup_of_mem_seqs ht).sublist List.filter_sublist) fun x hx =>
        ⟨of_mem_seqs ht x (mem_without.mp hx).1, (mem_without.mp hx).2⟩
    · -- Some tail has the field `m`: the one that is `[m]` without another field.
      obtain ⟨m', hm', ne⟩ := some_other m hm
      obtain ⟨w, hw, e⟩ := h.each m' hm' [m] (List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩) fun x hx => by
        cases List.mem_singleton.mp hx; exact ⟨hm, ne.symm⟩
      exact ⟨w, hw, (mem_without.mp (e ▸ List.mem_cons_self : m ∈ without m' w)).1⟩
    · obtain ⟨m, _, hm, _, _⟩ := two_of hx h₂
      have hn : (without m xs).Nodup := hx.sublist List.filter_sublist
      have len := without_length hx hm
      have size : (seqs (without m xs) xs.length).length = low xs.length := by
        rw [seqs_length hn (len ▸ Nat.le_succ _)]
        generalize without m xs = r at len
        match hk : xs.length, h₂ with
        | k + 2, _ =>
          rw [hk] at len
          exact congrArg arrangements (Nat.succ.inj len)
      rw [← size, ← List.length_map (without m)]
      refine length_le_of_nodup (nodup_map h.distinct (h.once m hm)) fun u hu => ?_
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
      have hd := h.nodup w hw
      exact mem_seqs_of (hd.sublist List.filter_sublist) (fun x hx => mem_without.mpr
        ⟨h.over w hw x (mem_without.mp hx).1, (mem_without.mp hx).2⟩)
        (Nat.le_trans (List.length_filter_le ..) (length_le_of_nodup hd (h.over w hw)))
  · rintro ⟨h, hl⟩
    have hn := FieldsEnv.nodup hx h₂ h hl
    refine ⟨h.1, hn.1, fun w hw => (hn.2 w hw).1, fun w hw => (hn.2 w hw).2, fun m hm u hu hs => ?_,
      fun m hm w hw v hv e => ?_⟩
    · refine List.mem_map.mp (h.onto hx hm u (mem_seqs_of hu (fun x hx => mem_without.mpr (hs x hx)) ?_))
      exact length_le_of_nodup hu fun x hx => (hs x hx).1
    · obtain ⟨p, q, rfl⟩ := List.append_of_mem hw
      have a := (one_each hx h₂ h hl hm).2
      rcases List.mem_append.mp hv with hv | hv
      · exact (a v (List.mem_append_left _ hv) e.symm).elim
      · rcases List.mem_cons.mp hv with rfl | hv
        · rfl
        · exact (a v (List.mem_append_right _ hv) e.symm).elim

/-- **The check** for a tight table: that of step REP53, and the size. -/
theorem tight_quick {ws : List (List α)} {xs : List α} (hx : xs.Nodup) (h₂ : 2 ≤ xs.length) :
    Tight ws xs ↔ (quick ws xs && decide (ws.length ≤ low xs.length)) = true := by
  rw [Bool.and_eq_true, decide_eq_true_iff]
  refine ⟨fun h => ?_, fun h => (tight_iff hx h₂).mpr ⟨quick_passes h.1 fun t ht => (List.mem_filter.mp ht).1, h.2⟩⟩
  obtain ⟨p, hl⟩ := (tight_iff hx h₂).mp h
  refine ⟨Bool.and_eq_true_iff.mpr ⟨bare_iff.mpr h.empty, List.all_eq_true.mpr fun m hm => ?_⟩, hl⟩
  refine Bool.and_eq_true_iff.mpr ⟨?_, fills_iff.mpr (p.onto hx hm)⟩
  have hw : [m] ∈ wanted xs := List.mem_filter.mpr ⟨mem_seqs_of (List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩)
    (fun x hx => List.mem_singleton.mp hx ▸ hm) (List.length_pos_of_mem hm), rfl⟩
  obtain ⟨w, hw, h⟩ := (p.2 m hm [m] hw).2 List.mem_cons_self
  exact List.any_eq_true.mpr ⟨w, hw, List.contains_iff_mem.mpr h⟩

/-! ## Some of the fields -/

/-- The tails over `ys` only. The others are left out whole. -/
def keep (ys : List α) (ws : List (List α)) : List (List α) := ws.filter fun w => w.all fun x => decide (x ∈ ys)

theorem mem_keep {ys : List α} {ws : List (List α)} {w : List α} : w ∈ keep ys ws ↔ w ∈ ws ∧ ∀ x ∈ w, x ∈ ys := by
  unfold keep
  rw [List.mem_filter, List.all_eq_true]
  exact and_congr Iff.rfl (forall_congr' fun _ => imp_congr Iff.rfl decide_eq_true_iff)

/-- **The tails over some of the fields are a tight table for these.** The tail that gives `u` without `m` has no other
field than `m` and those of `u`. -/
theorem Tight.keep {ws : List (List α)} {xs ys : List α} (h : Tight ws xs) (hs : ∀ y ∈ ys, y ∈ xs) :
    Tight (keep ys ws) ys where
  empty := mem_keep.mpr ⟨h.empty, nofun⟩
  distinct := h.distinct.sublist List.filter_sublist
  nodup w hw := h.nodup w (mem_keep.mp hw).1
  over w hw := (mem_keep.mp hw).2
  each m hm u hu hi := by
    obtain ⟨w, hw, e⟩ := h.each m (hs m hm) u hu fun x hx => ⟨hs x (hi x hx).1, (hi x hx).2⟩
    refine ⟨w, mem_keep.mpr ⟨hw, fun x hx => ?_⟩, e⟩
    by_cases c : x = m
    · exact c ▸ hm
    · exact (hi x (e ▸ mem_without.mpr ⟨hx, c⟩)).1
  once m hm w hw v hv := h.once m (hs m hm) w (mem_keep.mp hw).1 v (mem_keep.mp hv).1

/-- So the least size carries over to fewer fields, as long as two are left. -/
theorem keep_passes {ws : List (List α)} {xs ys : List α} (hx : xs.Nodup) (h₂ : 2 ≤ xs.length)
    (h : Passes ws (wanted xs) xs) (hl : ws.length ≤ low xs.length) (hy : ys.Nodup) (h₂' : 2 ≤ ys.length)
    (hs : ∀ y ∈ ys, y ∈ xs) : Passes (keep ys ws) (wanted ys) ys ∧ (keep ys ws).length ≤ low ys.length :=
  (tight_iff hy h₂').mp (((tight_iff hx h₂).mpr ⟨h, hl⟩).keep hs)

/-- If there is no tight table for some fields, there is none for more. -/
theorem none_above {xs ys : List α} (hs : ∀ y ∈ ys, y ∈ xs) (no : ∀ ws, ¬ Tight ws ys) (ws : List (List α)) :
    ¬ Tight ws xs :=
  fun h => no _ (h.keep hs)

/-! ## Tails with one, two and three fields -/

/-- **No tail has one field only**: without that field it would be the empty tail. -/
theorem Tight.no_single {ws : List (List α)} {xs : List α} (h : Tight ws xs) (x : α) : [x] ∉ ws := fun hx => by
  have : without x [x] = [] := by rw [without, List.filter_cons, decide_eq_true rfl]; rfl
  cases h.once x (h.over _ hx x List.mem_cons_self) _ hx _ h.empty this

/-- **Erasing a field from every tail is another thing**: if two others are left, the result isn't tight. It has a tail
with one field only. -/
theorem Tight.erased {ws : List (List α)} {xs : List α} (h : Tight ws xs) {m x : α} (hm : m ∈ xs) (hx : x ∈ xs)
    (ne : x ≠ m) (ys : List α) : ¬ Tight (ws.map (without m)) ys := fun h' => by
  obtain ⟨w, hw, e⟩ := h.each m hm [x] (List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩) fun y hy => by
    cases List.mem_singleton.mp hy; exact ⟨hx, ne⟩
  exact h'.no_single x (e ▸ List.mem_map_of_mem hw)

/-- A list that is `u` without `m` is `u`, or `u` with `m` put in somewhere. -/
theorem put_in {m : α} {w u : List α} (hw : w.Nodup) (e : without m w = u) :
    w = u ∨ ∃ p q, u = p ++ q ∧ w = p ++ m :: q := by
  by_cases hm : m ∈ w
  · obtain ⟨p, q, rfl⟩ := List.append_of_mem hm
    obtain ⟨_, hq, hd⟩ := List.nodup_append.mp hw
    refine .inr ⟨p, q, ?_, rfl⟩
    rw [← e, without, List.filter_append, List.filter_cons, decide_eq_true rfl]
    exact congr (congrArg _ (without_self fun h => hd m h m List.mem_cons_self rfl))
      (without_self (List.nodup_cons.mp hq).1)
  · exact .inl ((without_self hm).symm.trans e)

theorem without_same {m : α} {w : List α} : without m (m :: w) = without m w := by
  rw [without, List.filter_cons, decide_eq_true rfl]; rfl

theorem without_other {m x : α} {w : List α} (h : x ≠ m) : without m (x :: w) = x :: without m w := by
  rw [without, List.filter_cons, decide_eq_false h]; rfl

/-- **Of the two orders of a pair exactly one is there.** -/
theorem Tight.one_way {ws : List (List α)} {xs : List α} (h : Tight ws xs) {x y : α} (hx : x ∈ xs) (hy : y ∈ xs)
    (ne : x ≠ y) : ([x, y] ∈ ws ∨ [y, x] ∈ ws) ∧ ¬ ([x, y] ∈ ws ∧ [y, x] ∈ ws) := by
  constructor
  · obtain ⟨w, hw, e⟩ := h.each y hy [x] (List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩) fun z hz => by
      cases List.mem_singleton.mp hz; exact ⟨hx, ne⟩
    rcases put_in (h.nodup w hw) e with rfl | ⟨p, q, e₂, rfl⟩
    · exact (h.no_single x hw).elim
    · match p, q, e₂ with
      | [], _, rfl => exact .inr hw
      | [_], [], rfl => exact .inl hw
      | _ :: _ :: _, _, e => cases (List.cons.inj e).2
      | [_], _ :: _, e => cases (List.cons.inj e).2
  · rintro ⟨h₁, h₂⟩
    have : without y [x, y] = without y [y, x] := by
      rw [without_other ne, without_same, without_same, without_other ne]
    cases h.once y hy _ h₁ _ h₂ this
    exact ne rfl

/-- A tail that is there leaves no room for the same tail without one of its fields. -/
theorem Tight.no_more {ws : List (List α)} {xs : List α} (h : Tight ws xs) {p q : List α} {m : α}
    (hw : p ++ m :: q ∈ ws) : p ++ q ∉ ws := fun hu => by
  have hn := h.nodup _ hw
  have hd := List.nodup_append.mp hn
  have hp : m ∉ p := fun hm => hd.2.2 m hm m List.mem_cons_self rfl
  have hq := (List.nodup_cons.mp hd.2.1).1
  have hm : m ∈ xs := h.over _ hw m (List.mem_append_right _ List.mem_cons_self)
  have e : without m (p ++ m :: q) = without m (p ++ q) := by
    unfold without
    rw [List.filter_append, List.filter_append, List.filter_cons, decide_eq_true rfl]; rfl
  have := congrArg List.length (h.once m hm _ hw _ hu e)
  rw [List.length_append, List.length_append, List.length_cons] at this
  omega

/-- **Three fields**: if `x, y` and `y, z` are there, so is `z, y, x`. -/
theorem Tight.three {ws : List (List α)} {xs : List α} (h : Tight ws xs) {x y z : α} (hxy : [x, y] ∈ ws)
    (hyz : [y, z] ∈ ws) : [z, y, x] ∈ ws := by
  have hx := h.over _ hxy x List.mem_cons_self
  have hy := h.over _ hyz y List.mem_cons_self
  have hz := h.over _ hyz z (List.mem_cons_of_mem _ List.mem_cons_self)
  have n₁ : x ≠ y := fun e => (List.nodup_cons.mp (h.nodup _ hxy)).1 (e ▸ List.mem_cons_self)
  have n₂ : y ≠ z := fun e => (List.nodup_cons.mp (h.nodup _ hyz)).1 (e ▸ List.mem_cons_self)
  have n₃ : x ≠ z := by
    rintro rfl
    exact (h.one_way hx hy n₁).2 ⟨hxy, hyz⟩
  obtain ⟨w, hw, e⟩ := h.each x hx [z, y]
    (List.nodup_cons.mpr ⟨fun hm => n₂ (List.mem_singleton.mp hm).symm, List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩⟩)
    fun v hv => by
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨hz, n₃.symm⟩
      · cases List.mem_singleton.mp hv; exact ⟨hy, n₁.symm⟩
  rcases put_in (h.nodup w hw) e with rfl | ⟨p, q, e₂, rfl⟩
  · exact ((h.one_way hy hz n₂).2 ⟨hyz, hw⟩).elim
  · match p, q, e₂ with
    | [], _, rfl => exact (h.no_more (p := [x]) (q := [y]) hw hxy).elim
    | [_], _, rfl => exact (h.no_more (p := []) (q := [x, y]) hw hxy).elim
    | [_, _], [], rfl => exact hw
    | [_, _], _ :: _, e => cases (List.cons.inj (List.cons.inj e).2).2
    | _ :: _ :: _ :: _, _, e => cases (List.cons.inj (List.cons.inj e).2).2

/-- **The orders of the pairs have no cycle.** -/
theorem Tight.trans {ws : List (List α)} {xs : List α} (h : Tight ws xs) {x y z : α} (hxy : [x, y] ∈ ws)
    (hyz : [y, z] ∈ ws) : [x, z] ∈ ws := by
  have w := h.three hxy hyz
  have ne : x ≠ z := fun e => (List.nodup_cons.mp (h.nodup _ w)).1 (e ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  exact (h.one_way (h.over _ hxy x List.mem_cons_self) (h.over _ hyz z (List.mem_cons_of_mem _ List.mem_cons_self))
    ne).1.resolve_right (h.no_more (p := [z]) (q := [x]) w)

/-! ## A permutation of the fields -/

/-- The function that takes each member of the first listing to the one at its place in the second. It leaves all
else. -/
def move : List α → List α → α → α
  | y :: ys, x :: xs, z => if z = y then x else move ys xs z
  | _, _, z => z

theorem move_out : ∀ {ys xs : List α} {z : α}, z ∉ ys → move ys xs z = z
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | y :: ys, x :: xs, z, h => by
    show (if z = y then x else move ys xs z) = z
    rw [ite_eq_right fun e : z = y => h (e ▸ List.mem_cons_self), move_out fun hz => h (List.mem_cons_of_mem _ hz)]

theorem move_in : ∀ {ys xs : List α} {z : α}, ys.length = xs.length → z ∈ ys → move ys xs z ∈ xs
  | y :: ys, x :: xs, z, hl, h => by
    show (if z = y then x else move ys xs z) ∈ _
    by_cases e : z = y
    · rw [ite_eq_left e]; exact List.mem_cons_self
    · rw [ite_eq_right e]
      exact List.mem_cons_of_mem _ (move_in (Nat.succ.inj hl) ((List.mem_cons.mp h).resolve_left e))

theorem move_back_in : ∀ {ys xs : List α} {z : α}, ys.length = xs.length → xs.Nodup → z ∈ ys →
    move xs ys (move ys xs z) = z
  | y :: ys, x :: xs, z, hl, hn, h => by
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp hn
    show (if (if z = y then x else move ys xs z) = x then y else move xs ys (if z = y then x else move ys xs z)) = z
    by_cases e : z = y
    · rw [ite_eq_left e, ite_eq_left rfl, e]
    · have hz := (List.mem_cons.mp h).resolve_left e
      rw [ite_eq_right e, ite_eq_right fun e' : move ys xs z = x => hx (e' ▸ move_in (Nat.succ.inj hl) hz),
        move_back_in (Nat.succ.inj hl) hn hz]

/-- **The function for the two listings exchanged is its inverse**, so it is a permutation, the identity on what isn't a
field. -/
theorem move_back {ys xs : List α} (hp : ys.Perm xs) (hn : xs.Nodup) (z : α) : move xs ys (move ys xs z) = z := by
  by_cases h : z ∈ ys
  · exact move_back_in hp.length_eq hn h
  · rw [move_out h, move_out fun h' => h (hp.mem_iff.mpr h')]

theorem move_inj {ys xs : List α} (hp : ys.Perm xs) (hn : xs.Nodup) (x y : α) (e : move ys xs x = move ys xs y) :
    x = y := by
  rw [← move_back hp hn x, e, move_back hp hn y]

theorem move_list : ∀ {ys xs : List α}, ys.length = xs.length → ys.Nodup → ys.map (move ys xs) = xs
  | [], [], _, _ => rfl
  | y :: ys, x :: xs, hl, hn => by
    obtain ⟨hy, hn⟩ := List.nodup_cons.mp hn
    have : ∀ z ∈ ys, move (y :: ys) (x :: xs) z = move ys xs z := fun z hz => ite_eq_right fun e : z = y => hy (e ▸ hz)
    rw [List.map_cons, List.map_congr_left this, move_list (Nat.succ.inj hl) hn]
    exact congrArg (· :: xs) (ite_eq_left rfl)

/-! ## Renaming -/

/-- **A table stays tight when its fields are renamed**, if no two get one name. -/
theorem Tight.map {β : Type} [DecidableEq β] {f : α → β} (hf : ∀ x y, f x = f y → x = y) {ws : List (List α)}
    {xs : List α} (h : Tight ws xs) : Tight (ws.map (List.map f)) (xs.map f) where
  empty := List.mem_map.mpr ⟨[], h.empty, rfl⟩
  distinct := nodup_map h.distinct fun _ _ _ _ e => List.map_inj_right (fun _ _ => hf _ _) |>.mp e
  nodup w hw := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact nodup_map (h.nodup v hv) fun x _ y _ => hf x y
  over w hw x hx := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact List.mem_map_of_mem (h.over v hv y hy)
  each _ hm₀ u hu hs := by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hm₀
    obtain ⟨v, rfl⟩ : ∃ v : List α, v.map f = u := by
      clear hu
      induction u with
      | nil => exact ⟨[], rfl⟩
      | cons x u ih =>
        obtain ⟨v, rfl⟩ := ih fun y hy => hs y (List.mem_cons_of_mem _ hy)
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp (hs x List.mem_cons_self).1
        exact ⟨y :: v, rfl⟩
    obtain ⟨w, hw, e⟩ := h.each m hm v ((List.pairwise_map.mp hu).imp fun h e => h (congrArg f e)) fun x hx => by
      obtain ⟨h₁, h₂⟩ := hs _ (List.mem_map_of_mem hx)
      obtain ⟨y, hy, e⟩ := List.mem_map.mp h₁
      exact ⟨hf _ _ e ▸ hy, fun e => h₂ (congrArg f e)⟩
    exact ⟨w.map f, List.mem_map_of_mem hw, by rw [without_map hf, e]⟩
  once _ hm₀ _ hw₀ _ hv₀ e := by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hm₀
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw₀
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv₀
    rw [without_map hf, without_map hf] at e
    exact congrArg _ (h.once m hm w hw v hv ((List.map_inj_right fun _ _ => hf _ _).mp e))

/-! ## One table for all places -/

section One

variable {c : Ty}

/-- The tails for the fields `ys`, when these are left: those of one table over `ys` only. With one field left it needs
a test of its own, since a tight table never asks for a field alone. -/
def tailsFor (ws : List (List α)) (ys : List α) : List (List α) :=
  if ys.length = 1 then ys :: keep ys ws else keep ys ws

theorem without_all {m : α} : ∀ {t : List α}, (∀ x ∈ t, x = m) → without m t = []
  | [], _ => rfl
  | x :: t, h => by
    cases h x List.mem_cons_self
    exact without_same.trans (without_all fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem few {ws : List (List α)} {xs ys : List α} (h : Tight ws xs) (hl : ys.length ≤ 1) :
    ∀ w ∈ keep ys ws, w = [] := fun w hw => by
  have hw := mem_keep.mp hw
  match w, hw with
  | [], _ => rfl
  | [x], hw => exact (h.no_single x hw.1).elim
  | x :: y :: w, hw =>
    have := length_le_of_nodup (h.nodup _ hw.1) hw.2
    rw [List.length_cons, List.length_cons] at this
    omega

theorem tailsFor_passes {ws : List (List α)} {xs ys : List α} (h : Tight ws xs) (hy : ys.Nodup)
    (hs : ∀ y ∈ ys, y ∈ xs) : Passes (tailsFor ws ys) (wanted ys) ys ∧ (tailsFor ws ys).length = low ys.length := by
  have hk := h.keep hs
  unfold tailsFor
  match ys, hy, hs, hk with
  | [], _, hs, hk =>
    refine ⟨⟨hk.empty, nofun⟩, Nat.le_antisymm (length_le_of_nodup (xs := [[]]) hk.distinct fun w hw =>
      List.mem_singleton.mpr (few h (Nat.zero_le _) w hw)) (List.length_pos_of_mem hk.empty)⟩
  | [m], _, hs, hk =>
    refine ⟨⟨List.mem_cons_of_mem _ hk.empty, fun x hx t ht => ?_⟩, congrArg (· + 1) (Nat.le_antisymm
      (length_le_of_nodup (xs := [[]]) hk.distinct fun w hw =>
        List.mem_singleton.mpr (few h (Nat.le_refl _) w hw)) (List.length_pos_of_mem hk.empty))⟩
    cases List.mem_singleton.mp hx
    refine ⟨⟨[], List.mem_cons_of_mem _ hk.empty, ?_⟩, fun _ => ⟨[m], List.mem_cons_self, List.mem_cons_self⟩⟩
    have ht := of_mem_seqs (List.mem_filter.mp ht).1
    exact (without_all fun x hx => List.mem_singleton.mp (ht x hx)).symm
  | a :: b :: l, hy, hs, hk =>
    rw [ite_eq_right fun e => by cases Nat.succ.inj e]
    have h₂' : 2 ≤ (a :: b :: l).length := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
    obtain ⟨p, hl⟩ := (tight_iff hy h₂').mp hk
    exact ⟨p, Nat.le_antisymm hl (p.length hy)⟩

/-- **The orders from one table**: any fields `g` first, then the result, then a tail of the table without
any of `g`. -/
def oneTable (ws : List (List (Leaf c))) : List (List (Leaf c) × List (Leaf c)) :=
  (parts (Leaf.all c)).flatMap fun g => (tailsFor ws (rest g)).map fun w => (g, w)

variable {ws : List (List (Leaf c))}

/-- **One tight table for all fields is enough for every place.** -/
theorem oneTable_meets (h : Tight ws (Leaf.all c)) : Meets (oneTable ws) := fun g hg =>
  Passes.mono (tailsFor_passes h (rest_nodup g) fun y _ => y.mem_all).1 fun w hw =>
    mem_tailsAt.mpr (List.mem_flatMap.mpr ⟨g, hg, List.mem_map.mpr ⟨w, hw, rfl⟩⟩)

/-- **And the family has the least size.** -/
theorem oneTable_length (h : Tight ws (Leaf.all c)) :
    (oneTable ws).length = total low (Leaf.all c).length := by
  rw [← sum_parts low, oneTable, List.length_flatMap]
  exact congrArg List.sum (List.map_congr_left fun g _ => (List.length_map _).trans
    (tailsFor_passes h (rest_nodup g) fun y _ => y.mem_all).2)

/-- A table over numbered fields, for the fields of a type. -/
theorem Tight.fields {ws : List (List (Fin (Leaf.all c).length))} (h : Tight ws (digits _)) :
    Tight (ws.map (List.map (Leaf.all c).get)) (Leaf.all c) := by
  refine (h.map (get_inj (nodup_all c))).congr fun x => ⟨fun _ => x.mem_all, fun hx => ?_⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem hx
  exact List.mem_map_of_mem (List.mem_finRange i)

end One

/-! ## The normal form -/

/-- **The pairs run along the listing `xs`.** -/
def Runs (ws : List (List α)) (xs : List α) : Prop := xs.Pairwise fun x y => [x, y] ∈ ws

instance (ws : List (List α)) (xs : List α) : Decidable (Runs ws xs) :=
  inferInstanceAs (Decidable (xs.Pairwise fun x y => [x, y] ∈ ws))

/-- Put `x` before the first field that it comes before. -/
def place (ws : List (List α)) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if [x, y] ∈ ws then x :: y :: ys else y :: place ws x ys

/-- **The fields in the order of the table.** -/
def arrange (ws : List (List α)) : List α → List α
  | [] => []
  | x :: xs => place ws x (arrange ws xs)

theorem place_perm (ws : List (List α)) (x : α) : ∀ ys : List α, (place ws x ys).Perm (x :: ys)
  | [] => .refl _
  | y :: ys => by
    unfold place
    by_cases h : [x, y] ∈ ws
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      exact ((place_perm ws x ys).cons y).trans (.swap x y ys)

theorem arrange_perm (ws : List (List α)) : ∀ xs : List α, (arrange ws xs).Perm xs
  | [] => .refl _
  | x :: xs => (place_perm ws x _).trans ((arrange_perm ws xs).cons x)

theorem Tight.place_runs {ws : List (List α)} {xs : List α} (h : Tight ws xs) {x : α} (hx : x ∈ xs) : ∀ {ys : List α},
    (∀ y ∈ ys, y ∈ xs) → x ∉ ys → Runs ws ys → Runs ws (place ws x ys)
  | [], _, _, _ => List.pairwise_cons.mpr ⟨nofun, .nil⟩
  | y :: ys, hs, hn, hr => by
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.mp hr
    unfold place
    by_cases hxy : [x, y] ∈ ws
    · rw [ite_eq_left hxy]
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, hr⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · exact h.trans hxy (h₁ z hz)
    · rw [ite_eq_right hxy]
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, h.place_runs hx (fun z hz => hs z (List.mem_cons_of_mem _ hz))
        (fun hx => hn (List.mem_cons_of_mem _ hx)) h₂⟩
      rcases List.mem_cons.mp ((place_perm ws x ys).mem_iff.mp hz) with rfl | hz
      · exact (h.one_way hx (hs y List.mem_cons_self) fun e => hn (e ▸ List.mem_cons_self)).1.resolve_left hxy
      · exact h₁ z hz

theorem Tight.arrange_runs {ws : List (List α)} {xs : List α} (h : Tight ws xs) : ∀ {ys : List α}, ys.Nodup →
    (∀ y ∈ ys, y ∈ xs) → Runs ws (arrange ws ys)
  | [], _, _ => .nil
  | y :: ys, hn, hs => by
    obtain ⟨hy, hn⟩ := List.nodup_cons.mp hn
    have p := arrange_perm ws ys
    exact h.place_runs (hs y List.mem_cons_self) (fun z hz => hs z (List.mem_cons_of_mem _ (p.mem_iff.mp hz)))
      (fun h => hy (p.mem_iff.mp h)) (h.arrange_runs hn fun z hz => hs z (List.mem_cons_of_mem _ hz))

/-- **No other listing does**: the order of the table is its own. -/
theorem Tight.runs_unique {ws : List (List α)} {xs : List α} (h : Tight ws xs) : ∀ {ys zs : List α}, ys.Perm zs →
    (∀ y ∈ ys, y ∈ xs) → Runs ws ys → Runs ws zs → ys = zs
  | [], _, p, _, _, _ => (List.nil_perm.mp p).symm
  | _ :: _, [], p, _, _, _ => (List.perm_nil.mp p)
  | y :: ys, z :: zs, p, hs, hy, hz => by
    obtain ⟨y₁, y₂⟩ := List.pairwise_cons.mp hy
    obtain ⟨z₁, z₂⟩ := List.pairwise_cons.mp hz
    have e : y = z := by
      by_cases e : y = z
      · exact e
      have a := y₁ z ((List.mem_cons.mp (p.mem_iff.mpr List.mem_cons_self)).resolve_left (Ne.symm e))
      have b := z₁ y ((List.mem_cons.mp (p.mem_iff.mp List.mem_cons_self)).resolve_left e)
      exact ((h.one_way (hs y List.mem_cons_self) (hs z (p.mem_iff.mpr List.mem_cons_self)) e).2 ⟨a, b⟩).elim
    subst e
    exact congrArg (y :: ·) (h.runs_unique (List.perm_cons y |>.mp p)
      (fun x hx => hs x (List.mem_cons_of_mem _ hx)) y₂ z₂)

/-- The new name of a field: the table's order of the fields is taken to the listing `xs`. -/
def rename (ws : List (List α)) (xs : List α) : α → α := move (arrange ws xs) xs
/-- And back. -/
def unname (ws : List (List α)) (xs : List α) : α → α := move xs (arrange ws xs)

theorem unname_rename (ws : List (List α)) {xs : List α} (hx : xs.Nodup) (z : α) : unname ws xs (rename ws xs z) = z :=
  move_back (arrange_perm ws xs) hx z

theorem rename_unname (ws : List (List α)) {xs : List α} (hx : xs.Nodup) (z : α) : rename ws xs (unname ws xs z) = z :=
  move_back (arrange_perm ws xs).symm ((arrange_perm ws xs).nodup_iff.mpr hx) z

/-- The table with its fields renamed so that its pairs run along `xs`. -/
def normal (ws : List (List α)) (xs : List α) : List (List α) := ws.map (List.map (rename ws xs))

/-- **Every tight table has a normal form**: a tight table for the same fields, whose pairs run along any listing that
one likes. The renaming back gives the table again. -/
theorem normalize {ws : List (List α)} {xs : List α} (hx : xs.Nodup) (h : Tight ws xs) :
    Tight (normal ws xs) xs ∧ Runs (normal ws xs) xs ∧ (normal ws xs).map (List.map (unname ws xs)) = ws := by
  have p := arrange_perm ws xs
  have hn := p.nodup_iff.mpr hx
  have hf : ∀ x y, rename ws xs x = rename ws xs y → x = y := move_inj p hx
  have e : (arrange ws xs).map (rename ws xs) = xs := move_list p.length_eq hn
  refine ⟨?_, ?_, ?_⟩
  · have := (h.congr fun x => p.symm.mem_iff).map hf
    rwa [e] at this
  · have := h.arrange_runs hx fun _ h => h
    have : ((arrange ws xs).map (rename ws xs)).Pairwise fun x y => [x, y] ∈ normal ws xs :=
      List.pairwise_map.mpr (this.imp fun h => List.mem_map.mpr ⟨_, h, rfl⟩)
    rwa [e] at this
  · unfold normal
    rw [List.map_map]
    refine (List.map_congr_left fun w _ => ?_).trans (List.map_id ws)
    show (w.map _).map _ = w
    rw [List.map_map]
    exact (List.map_congr_left fun z _ => unname_rename ws hx z).trans (List.map_id w)

/-- In normal form the pairs and the tails with three fields are known: `x, y` and `z, y, x` for `x`, `y`, `z` in this
order. -/
theorem Tight.runs_three {ws : List (List α)} {x y z : α} {xs : List α} (h : Tight ws xs) (hr : Runs ws xs)
    (hs : [x, y, z].Sublist xs) : [x, y] ∈ ws ∧ [x, z] ∈ ws ∧ [y, z] ∈ ws ∧ [z, y, x] ∈ ws := by
  obtain ⟨h₁, h₂⟩ := List.pairwise_cons.mp (hr.sublist hs)
  have hxy := h₁ y List.mem_cons_self
  have hyz := (List.pairwise_cons.mp h₂).1 z List.mem_cons_self
  exact ⟨hxy, h₁ z (List.mem_cons_of_mem _ List.mem_cons_self), hyz, h.three hxy hyz⟩

end Cleap.Trace.Obs.FieldsEnv
