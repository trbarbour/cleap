import Cleap.Bridge.REP61Tight

/-!
# Cleap.Bridge.REP73Absent: tables with one tail too many whose extra list isn't among the tails (step REP73)

doc/TASK-LEAN-AFTER-867.md; doc/DESIGN.md D24, D33, Q22. A table is a list of tails over the fields that are left. Here
it gives every list over the others once when a field `m` is erased, and one list once more: what is left of `w`. This
`w` itself isn't one of the tails (`Missing`). Nothing else is assumed.

* `Missing.distinct`: no tail is listed twice.
* **`Missing.face`**: the tails without a field `i` of `w` are a tight table for the other fields.
* **`Missing.three`**: `w` has three fields or more.
* `Missing.one_way`, **`Missing.cycle_only`**: of the two orders of a pair exactly one is a tail. A cycle of three
  fields is only possible if `w` has just these three, and then every other field comes before all three or after all
  three (`Missing.outside`). **`Missing.turn`**: `w` goes round in the same direction.
* `Way`, `Way.sorted`: a listing for pairs that have one order each and no cycle.
* **`Missing.shape`**: so there is a listing of all fields along which the pairs run, or one with the cycle as a block.
  **`Missing.faces`** says how the pairs run in the table without each field of `w`.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Gap

variable {α : Type} [DecidableEq α]

/-- **A table and an extra list `w` that isn't in it.** Without a field `m` the tails are the lists over the others,
each once, and `w` without `m` once more. -/
structure Missing (ws : List (List α)) (xs w : List α) : Prop where
  absent : w ∉ ws
  empty : [] ∈ ws
  nodup : ∀ v ∈ ws, v.Nodup
  over : ∀ v ∈ ws, ∀ x ∈ v, x ∈ xs
  word : w.Nodup
  fields : ∀ x ∈ w, x ∈ xs
  parts : ∀ m ∈ xs, (ws.map (without m)).Perm (without m w :: seqs (without m xs) xs.length)

/-! ## How many tails give a list -/

theorem mem_targets {xs : List α} {m : α} {u : List α} :
    u ∈ seqs (without m xs) xs.length ↔ u.Nodup ∧ ∀ x ∈ u, x ∈ xs ∧ x ≠ m :=
  ⟨fun h => ⟨nodup_of_mem_seqs h, fun x hx => mem_without.mp (of_mem_seqs h x hx)⟩, fun ⟨hn, h⟩ =>
    mem_seqs_of hn (fun x hx => mem_without.mpr (h x hx)) (length_le_of_nodup hn fun x hx => (h x hx).1)⟩

/-- The tails that are `u` without `m`. -/
def pre (ws : List (List α)) (m : α) (u : List α) : List (List α) := ws.filter fun v => without m v == u

theorem mem_pre {ws : List (List α)} {m : α} {u v : List α} : v ∈ pre ws m u ↔ v ∈ ws ∧ without m v = u := by
  unfold pre
  rw [List.mem_filter, beq_iff_eq]

variable {ws : List (List α)} {xs w : List α}

/-- **One tail gives `u`, and two if `u` is what is left of `w`.** -/
theorem Missing.pre_length (h : Missing ws xs w) (hx : xs.Nodup) {m : α} (hm : m ∈ xs) {u : List α} (hu : u.Nodup)
    (hs : ∀ x ∈ u, x ∈ xs ∧ x ≠ m) : (pre ws m u).length = 1 + if without m w = u then 1 else 0 := by
  have c : (ws.map (without m)).count u = (pre ws m u).length := by
    rw [List.count, List.countP_map, List.countP_eq_length_filter]; rfl
  have one : (seqs (without m xs) xs.length).count u = 1 := Nat.le_antisymm
    (List.nodup_iff_count.mp (seqs_nodup _ (hx.sublist List.filter_sublist)) u)
    (List.count_pos_iff.mpr (mem_targets.mpr ⟨hu, hs⟩))
  rw [← c, (h.parts m hm).count_eq, List.count_cons, one]
  by_cases e : without m w = u
  · rw [ite_eq_left e, ite_eq_left (beq_iff_eq.mpr e)]
  · rw [ite_eq_right e, ite_eq_right fun h => e (eq_of_beq h)]

theorem another {few : List α} (hx : xs.Nodup) (h : few.length < xs.length) : ∃ j ∈ xs, j ∉ few :=
  Decidable.byContradiction fun no => Nat.not_le_of_lt h (length_le_of_nodup hx fun j hj =>
    Decidable.byContradiction fun hn => no ⟨j, hj, hn⟩)

/-- **No tail is listed twice.** It would be `w`. -/
theorem Missing.distinct (h : Missing ws xs w) (hx : xs.Nodup) (h₃ : 3 ≤ xs.length) : ws.Nodup := by
  refine List.nodup_iff_count.mpr fun v => Nat.le_of_not_lt fun hv => h.absent ?_
  have hmem : v ∈ ws := List.count_pos_iff.mp (Nat.lt_of_succ_lt hv)
  refine (eq_of_without (xs := xs) (fun x y => ?_) fun m hm => ?_ : w = v) ▸ hmem
  · obtain ⟨m, hm, hf⟩ := another (few := [x, y]) hx h₃
    exact ⟨m, hm, fun e => hf (e ▸ List.mem_cons_self), fun e => hf (e ▸ List.mem_cons_of_mem _ List.mem_cons_self)⟩
  · have hl := h.pre_length hx hm ((h.nodup v hmem).sublist List.filter_sublist : (without m v).Nodup)
      fun x hx => ⟨h.over v hmem x (mem_without.mp hx).1, (mem_without.mp hx).2⟩
    refine Decidable.byContradiction fun ne => ?_
    rw [ite_eq_right ne] at hl
    -- `v` is twice among the tails that give what is left of it.
    have hc : ws.count v ≤ (pre ws m (without m v)).length := by
      unfold pre
      rw [← List.countP_eq_length_filter]
      exact List.countP_mono_left fun u _ hu => beq_iff_eq.mpr (congrArg _ (eq_of_beq hu))
    exact absurd (Nat.le_trans hv (hl ▸ hc)) (by decide)

/-- Two tails that are the same without `m` are the same, except for what is left of `w`. -/
theorem Missing.once (h : Missing ws xs w) (hx : xs.Nodup) {m : α} (hm : m ∈ xs) {u v : List α}
    (hu : u ∈ ws) (hv : v ∈ ws) (e : without m u = without m v) (ne : without m w ≠ without m v) : u = v := by
  have hl := h.pre_length hx hm ((h.nodup v hv).sublist List.filter_sublist : (without m v).Nodup)
    fun x hx => ⟨h.over v hv x (mem_without.mp hx).1, (mem_without.mp hx).2⟩
  rw [ite_eq_right ne] at hl
  have a := mem_pre.mpr ⟨hu, e⟩
  have b : v ∈ pre ws m (without m v) := mem_pre.mpr ⟨hv, rfl⟩
  match hp : pre ws m (without m v), hl with
  | [z], _ =>
    rw [hp] at a b
    exact (List.mem_singleton.mp a).trans (List.mem_singleton.mp b).symm

/-- What is left of `w` comes from two tails: if only `u` and `v` can give it, both are there. -/
theorem Missing.both (h : Missing ws xs w) (hx : xs.Nodup) (h₃ : 3 ≤ xs.length) {m : α} (hm : m ∈ xs) {u v : List α}
    (hp : ∀ z ∈ ws, without m z = without m w → z = u ∨ z = v) : u ∈ ws ∧ v ∈ ws := by
  have hl := h.pre_length hx hm (h.word.sublist List.filter_sublist : (without m w).Nodup)
    fun x hx => ⟨h.fields x (mem_without.mp hx).1, (mem_without.mp hx).2⟩
  rw [ite_eq_left rfl] at hl
  have hn : (pre ws m (without m w)).Nodup := (h.distinct hx h₃).sublist List.filter_sublist
  have key : ∀ u v, (∀ z ∈ ws, without m z = without m w → z = u ∨ z = v) → u ∈ ws := fun u v hp =>
    Decidable.byContradiction fun hu => by
      have := length_le_of_nodup (xs := [v]) hn fun z hz => by
        obtain ⟨h₁, h₂⟩ := mem_pre.mp hz
        exact List.mem_singleton.mpr ((hp z h₁ h₂).resolve_left fun e => hu (e ▸ h₁))
      rw [hl] at this
      exact Nat.not_succ_le_self 1 this
  exact ⟨key u v hp, key v u fun z hz e => (hp z hz e).symm⟩

/-- And no three tails give it. -/
theorem Missing.not_three (h : Missing ws xs w) (hx : xs.Nodup) {m : α} (hm : m ∈ xs) {l : List (List α)}
    (hl : l.Nodup) (h₃ : 3 ≤ l.length) (hs : ∀ z ∈ l, z ∈ ws ∧ without m z = without m w) : False := by
  have := length_le_of_nodup hl fun z hz => mem_pre.mpr (hs z hz)
  rw [h.pre_length hx hm (h.word.sublist List.filter_sublist : (without m w).Nodup)
    fun x hx => ⟨h.fields x (mem_without.mp hx).1, (mem_without.mp hx).2⟩, ite_eq_left rfl] at this
  exact absurd (Nat.le_trans h₃ this) (by decide)

/-! ## Without a field of `w` -/

/-- **The tails without a field `i` of `w` are a tight table** for the other fields. What is left of `w` has `i`, so it
isn't counted here. -/
theorem Missing.face (h : Missing ws xs w) (hx : xs.Nodup) (h₃ : 3 ≤ xs.length) {i : α} (hi : i ∈ w) :
    Tight (keep (without i xs) ws) (without i xs) where
  empty := mem_keep.mpr ⟨h.empty, nofun⟩
  distinct := (h.distinct hx h₃).sublist List.filter_sublist
  nodup v hv := h.nodup v (mem_keep.mp hv).1
  over v hv := (mem_keep.mp hv).2
  each m hm u hu hs := by
    obtain ⟨hm, ne⟩ := mem_without.mp hm
    have := (h.parts m hm).mem_iff.mpr (List.mem_cons_of_mem _ (mem_targets.mpr ⟨hu, fun x hx =>
      ⟨(mem_without.mp (hs x hx).1).1, (hs x hx).2⟩⟩))
    obtain ⟨v, hv, e⟩ := List.mem_map.mp this
    refine ⟨v, mem_keep.mpr ⟨hv, fun x hx => mem_without.mpr ⟨h.over v hv x hx, ?_⟩⟩, e⟩
    rintro rfl
    exact (mem_without.mp (hs x (e ▸ mem_without.mpr ⟨hx, ne.symm⟩)).1).2 rfl
  once m hm u hu v hv e := by
    obtain ⟨hm, ne⟩ := mem_without.mp hm
    obtain ⟨hv, hs⟩ := mem_keep.mp hv
    refine h.once hx hm (mem_keep.mp hu).1 hv e fun e' => ?_
    have := (mem_without.mp (e' ▸ mem_without.mpr ⟨hi, ne.symm⟩ : i ∈ without m v)).1
    exact (mem_without.mp (hs i this)).2 rfl

theorem put_one {m x : α} {v : List α} (hv : v.Nodup) (e : without m v = [x]) : v = [x] ∨ v = [m, x] ∨ v = [x, m] := by
  rcases put_in hv e with h | ⟨p, q, e, h⟩
  · exact .inl h
  · match p, q, e with
    | [], _, rfl => exact .inr (.inl h)
    | [_], [], rfl => exact .inr (.inr h)
    | _ :: _ :: _, _, e => cases (List.cons.inj e).2
    | [_], _ :: _, e => cases (List.cons.inj e).2

theorem put_two {m x y : α} {v : List α} (hv : v.Nodup) (e : without m v = [x, y]) :
    v = [x, y] ∨ v = [m, x, y] ∨ v = [x, m, y] ∨ v = [x, y, m] := by
  rcases put_in hv e with h | ⟨p, q, e, h⟩
  · exact .inl h
  · match p, q, e with
    | [], _, rfl => exact .inr (.inl h)
    | [_], _, rfl => exact .inr (.inr (.inl h))
    | [_, _], [], rfl => exact .inr (.inr (.inr h))
    | [_, _], _ :: _, e => cases (List.cons.inj (List.cons.inj e).2).2
    | _ :: _ :: _ :: _, _, e => cases (List.cons.inj (List.cons.inj e).2).2

/-- **`w` has three fields or more.** -/
theorem Missing.three (h : Missing ws xs w) (hx : xs.Nodup) (h₃ : 3 ≤ xs.length) : 3 ≤ w.length := by
  match w, h with
  | [], h => exact (h.absent h.empty).elim
  | [a], h =>
    -- Only the empty tail and `a` are empty without `a`.
    have := h.both hx h₃ (h.fields a List.mem_cons_self) (u := [a]) (v := []) fun z hz e => by
      rw [without_same] at e
      rcases put_in (h.nodup z hz) e with h | ⟨p, q, e, h⟩
      · exact .inr h
      · match p, q, e with
        | [], [], _ => exact .inl h
    exact (h.absent this.1).elim
  | [a, b], h =>
    -- Without `a` there have to be `b` and `b, a`. But `b` and the empty tail are the same without `b`.
    have hn := h.word
    have ne : a ≠ b := fun e => (List.nodup_cons.mp hn).1 (e ▸ List.mem_cons_self)
    have ha := h.fields a List.mem_cons_self
    have hb := h.fields b (List.mem_cons_of_mem _ List.mem_cons_self)
    have e₁ : without a [a, b] = [b] := by rw [without_same, without_other ne.symm]; rfl
    have hb' := (h.both hx h₃ ha (u := [b]) (v := [b, a]) fun z hz e => by
      rw [e₁] at e
      rcases put_one (h.nodup z hz) e with h' | h' | h'
      · exact .inl h'
      · exact (h.absent (h' ▸ hz)).elim
      · exact .inr h').1
    have e₂ : without b [b] = without b [] := without_same
    have := h.once hx hb hb' h.empty e₂ (by rw [without_other ne, without_same]; exact nofun)
    cases this
  | _ :: _ :: _ :: _, _ => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))

/-! ## Pairs and cycles -/

theorem Missing.other (h : Missing ws xs w) (hx : xs.Nodup) (h₃ : 3 ≤ xs.length) (x y : α) :
    ∃ i ∈ w, i ≠ x ∧ i ≠ y := by
  obtain ⟨i, hi, hf⟩ := another (few := [x, y]) h.word (h.three hx h₃)
  exact ⟨i, hi, fun e => hf (e ▸ List.mem_cons_self), fun e => hf (e ▸ List.mem_cons_of_mem _ List.mem_cons_self)⟩

/-- A pair is in the table without `i` if it is a tail and `i` is another field. -/
theorem Missing.pair (h : Missing ws xs w) {i x y : α} (hx : x ≠ i) (hy : y ≠ i) :
    [x, y] ∈ keep (without i xs) ws ↔ [x, y] ∈ ws := by
  rw [mem_keep]
  refine ⟨And.left, fun hw => ⟨hw, fun z hz => mem_without.mpr ⟨h.over _ hw z hz, ?_⟩⟩⟩
  rcases List.mem_cons.mp hz with rfl | hz
  · exact hx
  · exact List.mem_singleton.mp hz ▸ hy

/-- **Of the two orders of a pair exactly one is a tail.** -/
theorem Missing.one_way (h : Missing ws xs w) (hn : xs.Nodup) (h₃ : 3 ≤ xs.length) {x y : α} (hx : x ∈ xs) (hy : y ∈ xs)
    (ne : x ≠ y) : ([x, y] ∈ ws ∨ [y, x] ∈ ws) ∧ ¬ ([x, y] ∈ ws ∧ [y, x] ∈ ws) := by
  obtain ⟨i, hi, n₁, n₂⟩ := h.other hn h₃ x y
  have := (h.face hn h₃ hi).one_way (mem_without.mpr ⟨hx, n₁.symm⟩) (mem_without.mpr ⟨hy, n₂.symm⟩) ne
  rwa [h.pair n₁.symm n₂.symm, h.pair n₂.symm n₁.symm] at this

/-- Three pairs that go round. -/
def Cycle (ws : List (List α)) (a b c : α) : Prop := [a, b] ∈ ws ∧ [b, c] ∈ ws ∧ [c, a] ∈ ws

instance (ws : List (List α)) (a b c : α) : Decidable (Cycle ws a b c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

omit [DecidableEq α] in
theorem Cycle.next {a b c : α} (h : Cycle ws a b c) : Cycle ws b c a := ⟨h.2.1, h.2.2, h.1⟩

/-- What isn't used up by a list without repetitions. -/
theorem cover {β : Type} : ∀ {A L : List β}, A.Nodup → (∀ x ∈ A, x ∈ L) → ∃ R, L.Perm (A ++ R)
  | [], L, _, _ => ⟨L, .refl _⟩
  | a :: A, L, hn, h => by
    obtain ⟨ha, hn⟩ := List.nodup_cons.mp hn
    obtain ⟨p, q, rfl⟩ := List.append_of_mem (h a List.mem_cons_self)
    obtain ⟨R, hR⟩ := cover (L := p ++ q) hn fun x hx => by
      rcases List.mem_append.mp (h x (List.mem_cons_of_mem _ hx)) with hp | hq
      · exact List.mem_append_left _ hp
      · exact List.mem_append_right _ ((List.mem_cons.mp hq).resolve_left fun e => ha (e ▸ hx))
    exact ⟨R, List.perm_middle.trans (hR.cons a)⟩

/-- A list without repetitions that is as long as one it lies in has all its members. -/
theorem all_of {β : Type} {A L : List β} (hA : A.Nodup) (h : ∀ x ∈ A, x ∈ L) (hl : L.length ≤ A.length) : L.Perm A := by
  obtain ⟨R, hR⟩ := cover hA h
  match R, hR with
  | [], hR => rwa [List.append_nil] at hR
  | r :: R, hR =>
    rw [hR.length_eq, List.length_append, List.length_cons] at hl
    exact absurd (Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) _) hl) (Nat.not_succ_le_self _)

/-- **A cycle has all fields of `w`.** A table without another field of `w` would have the cycle. -/
theorem Missing.cycle_only (h : Missing ws xs w) (hn : xs.Nodup) (h₃ : 3 ≤ xs.length) {a b c : α}
    (hc : Cycle ws a b c) : w.Perm [a, b, c] := by
  obtain ⟨hab, hbc, hca⟩ := hc
  have hs : ∀ i ∈ w, i ∈ [a, b, c] := fun i hi => Decidable.byContradiction fun hf => by
    have na : a ≠ i := fun e => hf (e ▸ List.mem_cons_self)
    have nb : b ≠ i := fun e => hf (e ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have nc : c ≠ i := fun e => hf (e ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have t := h.face hn h₃ hi
    have hac := t.trans ((h.pair na nb).mpr hab) ((h.pair nb nc).mpr hbc)
    have ha := h.over _ hab a List.mem_cons_self
    have hc := h.over _ hca c List.mem_cons_self
    have ne : a ≠ c := fun e => (List.nodup_cons.mp (h.nodup _ hca)).1 (e ▸ List.mem_cons_self)
    exact (h.one_way hn h₃ ha hc ne).2 ⟨(h.pair na nc).mp hac, hca⟩
  exact (all_of h.word hs (h.three hn h₃)).symm

/-- **Each field outside a cycle comes before all three or after all three.** -/
theorem Missing.outside (h : Missing ws xs w) (hn : xs.Nodup) (h₃ : 3 ≤ xs.length) {a b c o : α}
    (hc : Cycle ws a b c) (ho : o ∈ xs) (hf : o ∉ w) :
    ([o, a] ∈ ws ∧ [o, b] ∈ ws ∧ [o, c] ∈ ws) ∨ ([a, o] ∈ ws ∧ [b, o] ∈ ws ∧ [c, o] ∈ ws) := by
  have hp := h.cycle_only hn h₃ hc
  have mem : ∀ {x}, x ∈ [a, b, c] → x ∈ xs ∧ o ≠ x := fun hx =>
    have hx := hp.mem_iff.mpr hx
    ⟨h.fields _ hx, fun e => hf (e ▸ hx)⟩
  have ma := mem (x := a) List.mem_cons_self
  have mb := mem (x := b) (List.mem_cons_of_mem _ List.mem_cons_self)
  have mc := mem (x := c) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have no : ∀ {x y : α}, [x, y] ∈ ws → [y, o] ∈ ws → [o, x] ∉ ws := fun h₁ h₂ h₃' =>
    hf ((h.cycle_only hn h₃ ⟨h₁, h₂, h₃'⟩).mem_iff.mpr
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have way : ∀ {x : α}, x ∈ xs ∧ o ≠ x → [o, x] ∈ ws ∨ [x, o] ∈ ws := fun mx => (h.one_way hn h₃ ho mx.1 mx.2).1
  -- If `y` is before `o`, so is the one before `y`.
  have back : ∀ {x y : α}, x ∈ xs ∧ o ≠ x → [x, y] ∈ ws → [y, o] ∈ ws → [x, o] ∈ ws := fun mx h₁ h₂ =>
    (way mx).resolve_left (no h₁ h₂)
  by_cases ha : [a, o] ∈ ws
  · have hc' := back mc hc.2.2 ha
    exact .inr ⟨ha, back mb hc.2.1 hc', hc'⟩
  · refine .inl ⟨(way ma).resolve_right ha, (way mb).resolve_right fun hb => ha (back ma hc.1 hb),
      (way mc).resolve_right fun hc' => ha (back ma hc.1 (back mb hc.2.1 hc'))⟩

/-- **`w` goes round as the cycle does.** Against it, too many tails would give the same list. -/
theorem Missing.turn (h : Missing ws xs w) (hn : xs.Nodup) (h₃ : 3 ≤ xs.length) {a b c : α} (hc : Cycle ws a b c) :
    w = [a, b, c] ∨ w = [b, c, a] ∨ w = [c, a, b] := by
  -- `x, y, z` against `x → z → y → x`.
  have key : ∀ {x y z : α}, Cycle ws x z y → w ≠ [x, y, z] := fun {x y z} hc e => by
    subst e
    obtain ⟨hxz, hzy, hyx⟩ := hc
    have hx := h.fields x List.mem_cons_self
    have hy := h.fields y (List.mem_cons_of_mem _ List.mem_cons_self)
    have hz := h.fields z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have nxy : x ≠ y := fun e => (List.nodup_cons.mp (h.nodup _ hyx)).1 (e ▸ List.mem_cons_self)
    have nxz : x ≠ z := fun e => (List.nodup_cons.mp (h.nodup _ hxz)).1 (e ▸ List.mem_cons_self)
    have nzy : z ≠ y := fun e => (List.nodup_cons.mp (h.nodup _ hzy)).1 (e ▸ List.mem_cons_self)
    have n₁ : [x, y] ∉ ws := fun h' => (h.one_way hn h₃ hx hy nxy).2 ⟨h', hyx⟩
    have n₂ : [y, z] ∉ ws := fun h' => (h.one_way hn h₃ hz hy nzy).2 ⟨hzy, h'⟩
    have ez : without z [x, y, z] = [x, y] := by rw [without_other nxz, without_other nzy.symm, without_same]; rfl
    have ex : without x [x, y, z] = [y, z] := by
      rw [without_same, without_other nxy.symm, without_other nxz.symm]; rfl
    have ey : without y [x, y, z] = [x, z] := by rw [without_other nxy, without_same, without_other nzy]; rfl
    have h₁ := (h.both hn h₃ hz (u := [x, z, y]) (v := [z, x, y]) fun v hv e => by
      rcases put_two (h.nodup v hv) (e.trans ez) with h' | h' | h' | h'
      · exact (n₁ (h' ▸ hv)).elim
      · exact .inr h'
      · exact .inl h'
      · exact (h.absent (h' ▸ hv)).elim).1
    have h₂ := (h.both hn h₃ hx (u := [y, x, z]) (v := [y, z, x]) fun v hv e => by
      rcases put_two (h.nodup v hv) (e.trans ex) with h' | h' | h' | h'
      · exact (n₂ (h' ▸ hv)).elim
      · exact (h.absent (h' ▸ hv)).elim
      · exact .inl h'
      · exact .inr h').1
    refine h.not_three hn hy (l := [[x, z], [x, z, y], [y, x, z]]) ?_ (Nat.le_refl _) fun v hv => ?_
    · refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr
        ⟨List.not_mem_nil, .nil⟩⟩⟩
      · rcases List.mem_cons.mp hm with e | hm
        · cases congrArg List.length e
        · cases congrArg List.length (List.mem_singleton.mp hm)
      · exact nxy (List.cons.inj (List.mem_singleton.mp hm)).1
    · rw [ey]
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨hxz, without_self fun hm => by
          rcases List.mem_cons.mp hm with e | hm
          · exact nxy e.symm
          · exact nzy (List.mem_singleton.mp hm).symm⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨h₁, by rw [without_other nxy, without_other nzy, without_same]; rfl⟩
        · cases List.mem_singleton.mp hv
          exact ⟨h₂, by rw [without_same, without_other nxy, without_other nzy]; rfl⟩
  have hp := h.cycle_only hn h₃ hc
  have hd := h.word
  match w, hp.length_eq with
  | [x, y, z], _ =>
    have mx := hp.mem_iff.mp (List.mem_cons_self (a := x))
    have my := hp.mem_iff.mp (List.mem_cons_of_mem x (List.mem_cons_self (a := y)))
    have mz := hp.mem_iff.mp (List.mem_cons_of_mem x (List.mem_cons_of_mem y (List.mem_cons_self (a := z))))
    have nx := (List.nodup_cons.mp hd).1
    have ny := (List.nodup_cons.mp (List.nodup_cons.mp hd).2).1
    have nxy : x ≠ y := fun e => nx (e ▸ List.mem_cons_self)
    have nxz : x ≠ z := fun e => nx (e ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have nyz : y ≠ z := fun e => ny (e ▸ List.mem_cons_self)
    have key' : ¬ Cycle ws x z y := fun hc => key hc rfl
    rw [List.mem_cons, List.mem_cons, List.mem_singleton] at mx my mz
    rcases mx with rfl | rfl | rfl <;> rcases my with rfl | rfl | rfl <;> rcases mz with rfl | rfl | rfl <;>
      first
      | exact (nxy rfl).elim
      | exact (nxz rfl).elim
      | exact (nyz rfl).elim
      | exact .inl rfl
      | exact .inr (.inl rfl)
      | exact .inr (.inr rfl)
      | exact (key' hc).elim
      | exact (key' hc.next).elim
      | exact (key' hc.next.next).elim

/-! ## A listing -/

/-- Of two of these fields one comes first, and there is no way round. -/
structure Way (ws : List (List α)) (ys : List α) : Prop where
  total : ∀ x ∈ ys, ∀ y ∈ ys, x ≠ y → [x, y] ∈ ws ∨ [y, x] ∈ ws
  trans : ∀ x ∈ ys, ∀ y ∈ ys, ∀ z ∈ ys, [x, y] ∈ ws → [y, z] ∈ ws → [x, z] ∈ ws

omit [DecidableEq α] in
theorem Way.sub {ys zs : List α} (h : Way ws ys) (hs : ∀ z ∈ zs, z ∈ ys) : Way ws zs :=
  ⟨fun x hx y hy => h.total x (hs x hx) y (hs y hy), fun x hx y hy z hz => h.trans x (hs x hx) y (hs y hy) z (hs z hz)⟩

theorem Way.place_runs {x : α} : ∀ {ys : List α}, Way ws (x :: ys) → x ∉ ys → Runs ws ys → Runs ws (place ws x ys)
  | [], _, _, _ => List.pairwise_cons.mpr ⟨nofun, .nil⟩
  | y :: ys, h, hn, hr => by
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.mp hr
    have mx := List.mem_cons_self (a := x) (l := y :: ys)
    have my := List.mem_cons_of_mem x (List.mem_cons_self (a := y) (l := ys))
    unfold place
    by_cases hxy : [x, y] ∈ ws
    · rw [ite_eq_left hxy]
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, hr⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · exact h.trans x mx y my z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)) hxy (h₁ z hz)
    · rw [ite_eq_right hxy]
      have hs : Way ws (x :: ys) := h.sub fun z hz => (List.mem_cons.mp hz).elim (· ▸ List.mem_cons_self) fun hz =>
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, hs.place_runs (fun hx => hn (List.mem_cons_of_mem _ hx)) h₂⟩
      rcases List.mem_cons.mp ((place_perm ws x ys).mem_iff.mp hz) with rfl | hz
      · exact (h.total _ mx y my fun e => hn (e ▸ List.mem_cons_self)).resolve_left hxy
      · exact h₁ z hz

/-- **Then the pairs run along a listing**, the one that `arrange` of step REP61 makes. -/
theorem Way.sorted : ∀ {ys : List α}, Way ws ys → ys.Nodup → Runs ws (arrange ws ys)
  | [], _, _ => .nil
  | y :: ys, h, hn => by
    obtain ⟨hy, hn⟩ := List.nodup_cons.mp hn
    have p := arrange_perm ws ys
    refine Way.place_runs (h.sub fun z hz => ?_) (fun h => hy (p.mem_iff.mp h))
      ((h.sub fun z => List.mem_cons_of_mem _).sorted hn)
    exact (p.cons y).mem_iff.mp hz

theorem Missing.runs_face (h : Missing ws xs w) {i : α} {l : List α} (hi : i ∉ l) (hr : Runs ws l) :
    Runs (keep (without i xs) ws) l :=
  List.Pairwise.imp_of_mem (fun {x y} hx hy hp =>
    (h.pair (fun e : x = i => hi (e ▸ hx)) fun e : y = i => hi (e ▸ hy)).mpr hp) hr

/-- **All fields in one order**, and each table without a field of `w` has the same order. -/
def Ordered (ws : List (List α)) (xs w ys : List α) : Prop :=
  ys.Perm xs ∧ Runs ws ys ∧ ∀ i ∈ w, Runs (keep (without i xs) ws) (without i ys)

/-- **All fields in one order but for the cycle** `a, b, c`, which is a block in it. The tables without `a`, `b` and `c`
have the orders given here. In the second the other two are exchanged. -/
def Block (ws : List (List α)) (xs p : List α) (a b c : α) (q : List α) : Prop :=
  (p ++ a :: b :: c :: q).Perm xs ∧ Cycle ws a b c ∧ Runs (keep (without a xs) ws) (p ++ b :: c :: q) ∧
    Runs (keep (without b xs) ws) (p ++ c :: a :: q) ∧ Runs (keep (without c xs) ws) (p ++ a :: b :: q)

/-- **The two shapes.** The listings are computed by `arrange` of step REP61. -/
theorem Missing.shape (h : Missing ws xs w) (hn : xs.Nodup) (h₃ : 3 ≤ xs.length) :
    Ordered ws xs w (arrange ws xs) ∨ ∃ a b c, w.Perm [a, b, c] ∧
      Block ws xs (arrange ws (xs.filter fun o => !decide (o ∈ w) && decide ([o, a] ∈ ws))) a b c
        (arrange ws (xs.filter fun o => !decide (o ∈ w) && !decide ([o, a] ∈ ws))) := by
  have total : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → [x, y] ∈ ws ∨ [y, x] ∈ ws := fun x hx y hy ne =>
    (h.one_way hn h₃ hx hy ne).1
  have closed : ∀ {x y z : α}, [x, y] ∈ ws → [y, z] ∈ ws → ¬ Cycle ws x y z → [x, z] ∈ ws := fun {x y z} h₁ h₂ no => by
    have hx := h.over _ h₁ x List.mem_cons_self
    have hy := h.over _ h₂ y List.mem_cons_self
    have hz := h.over _ h₂ z (List.mem_cons_of_mem _ List.mem_cons_self)
    have nxy : x ≠ y := fun e => (List.nodup_cons.mp (h.nodup _ h₁)).1 (e ▸ List.mem_cons_self)
    by_cases e : x = z
    · exact ((h.one_way hn h₃ hx hy nxy).2 ⟨h₁, e ▸ h₂⟩).elim
    · exact (total x hx z hz e).resolve_right fun h₃ => no ⟨h₁, h₂, h₃⟩
  by_cases hc : ∃ a ∈ xs, ∃ b ∈ xs, ∃ c ∈ xs, Cycle ws a b c
  · obtain ⟨a, _, b, _, c, _, hc⟩ := hc
    refine .inr ⟨a, b, c, h.cycle_only hn h₃ hc, ?_⟩
    have hp := h.cycle_only hn h₃ hc
    have ha : a ∈ w := hp.mem_iff.mpr List.mem_cons_self
    have hb : b ∈ w := hp.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self)
    have hc' : c ∈ w := hp.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    generalize hP : xs.filter (fun o => !decide (o ∈ w) && decide ([o, a] ∈ ws)) = P
    generalize hQ : xs.filter (fun o => !decide (o ∈ w) && !decide ([o, a] ∈ ws)) = Q
    have mP : ∀ {o}, o ∈ P ↔ o ∈ xs ∧ o ∉ w ∧ [o, a] ∈ ws := by
      intro o
      rw [← hP, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_iff]
    have mQ : ∀ {o}, o ∈ Q ↔ o ∈ xs ∧ o ∉ w ∧ [o, a] ∉ ws := by
      intro o
      rw [← hQ, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_false_iff_not]
    have nP : P.Nodup := hP ▸ hn.sublist List.filter_sublist
    have nQ : Q.Nodup := hQ ▸ hn.sublist List.filter_sublist
    have way : ∀ {l : List α}, (∀ o ∈ l, o ∈ xs ∧ o ∉ w) → Way ws l := fun hl =>
      ⟨fun x hx y hy => total x (hl x hx).1 y (hl y hy).1, fun x hx y _ z _ h₁ h₂ => closed h₁ h₂ fun hc =>
        (hl x hx).2 ((h.cycle_only hn h₃ hc).mem_iff.mpr List.mem_cons_self)⟩
    have pP := arrange_perm ws P
    have pQ := arrange_perm ws Q
    have rP := (way (l := P) fun o ho => ⟨(mP.mp ho).1, (mP.mp ho).2.1⟩).sorted nP
    have rQ := (way (l := Q) fun o ho => ⟨(mQ.mp ho).1, (mQ.mp ho).2.1⟩).sorted nQ
    generalize arrange ws P = p at pP rP
    generalize arrange ws Q = q at pQ rQ
    have before : ∀ o ∈ p, [o, a] ∈ ws ∧ [o, b] ∈ ws ∧ [o, c] ∈ ws := fun o ho => by
      obtain ⟨h₁, h₂, h₄⟩ := mP.mp (pP.mem_iff.mp ho)
      refine (h.outside hn h₃ hc h₁ h₂).resolve_right fun hr => ?_
      exact (h.one_way hn h₃ h₁ (h.fields a ha) fun e => h₂ (e ▸ ha)).2 ⟨h₄, hr.1⟩
    have after : ∀ o ∈ q, [a, o] ∈ ws ∧ [b, o] ∈ ws ∧ [c, o] ∈ ws := fun o ho => by
      obtain ⟨h₁, h₂, h₄⟩ := mQ.mp (pQ.mem_iff.mp ho)
      exact (h.outside hn h₃ hc h₁ h₂).resolve_left fun hr => h₄ hr.1
    have out : ∀ o, o ∈ p ∨ o ∈ q → o ∉ w := fun o ho => ho.elim (fun ho => (mP.mp (pP.mem_iff.mp ho)).2.1)
      fun ho => (mQ.mp (pQ.mem_iff.mp ho)).2.1
    -- What comes before the block comes before what comes after it.
    have across : ∀ o ∈ p, ∀ u ∈ q, [o, u] ∈ ws := fun o ho u hu =>
      closed (before o ho).1 (after u hu).1 fun hc => out o (.inl ho)
        ((h.cycle_only hn h₃ hc).mem_iff.mpr List.mem_cons_self)
    have row : ∀ {x y : α}, (∀ o ∈ p, [o, x] ∈ ws ∧ [o, y] ∈ ws) → (∀ o ∈ q, [x, o] ∈ ws ∧ [y, o] ∈ ws) →
        [x, y] ∈ ws → Runs ws (p ++ x :: y :: q) := fun hb ha hxy => by
      refine List.pairwise_append.mpr ⟨rP, List.pairwise_cons.mpr ⟨fun o ho => ?_, List.pairwise_cons.mpr
        ⟨fun o ho => (ha o ho).2, rQ⟩⟩, fun o ho u hu => ?_⟩
      · rcases List.mem_cons.mp ho with rfl | ho
        · exact hxy
        · exact (ha o ho).1
      · rcases List.mem_cons.mp hu with rfl | hu
        · exact (hb o ho).1
        · rcases List.mem_cons.mp hu with rfl | hu
          · exact (hb o ho).2
          · exact across o ho u hu
    have nab : a ≠ b := fun e => (List.nodup_cons.mp (h.nodup _ hc.1)).1 (e ▸ List.mem_cons_self)
    have nbc : b ≠ c := fun e => (List.nodup_cons.mp (h.nodup _ hc.2.1)).1 (e ▸ List.mem_cons_self)
    have nca : c ≠ a := fun e => (List.nodup_cons.mp (h.nodup _ hc.2.2)).1 (e ▸ List.mem_cons_self)
    have notin : ∀ {i x y : α}, i ∈ w → i ≠ x → i ≠ y → i ∉ p ++ x :: y :: q := fun hi n₁ n₂ hm => by
      rcases List.mem_append.mp hm with hm | hm
      · exact out _ (.inl hm) hi
      · rcases List.mem_cons.mp hm with e | hm
        · exact n₁ e
        · rcases List.mem_cons.mp hm with e | hm
          · exact n₂ e
          · exact out _ (.inr hm) hi
    refine ⟨?_, hc, ?_, ?_, ?_⟩
    · have hd : (p ++ a :: b :: c :: q).Nodup := by
        have h₁ := (row (fun o ho => (before o ho).2) (fun o ho => (after o ho).2) hc.2.1)
        have hd : (p ++ b :: c :: q).Nodup := List.Pairwise.imp (fun {x y} hxy (e : x = y) =>
          (List.nodup_cons.mp (h.nodup _ hxy)).1 (e ▸ List.mem_cons_self)) h₁
        exact List.perm_middle.nodup_iff.mpr (List.nodup_cons.mpr ⟨notin ha nab nca.symm, hd⟩)
      refine (all_of hd (fun o ho => ?_) (length_le_of_nodup hn fun o ho => ?_)).symm
      · rcases List.mem_append.mp ho with ho | ho
        · exact (mP.mp (pP.mem_iff.mp ho)).1
        · rcases List.mem_cons.mp ho with rfl | ho
          · exact h.fields _ ha
          · rcases List.mem_cons.mp ho with rfl | ho
            · exact h.fields _ hb
            · rcases List.mem_cons.mp ho with rfl | ho
              · exact h.fields _ hc'
              · exact (mQ.mp (pQ.mem_iff.mp ho)).1
      · by_cases hw : o ∈ w
        · refine List.mem_append_right _ ?_
          have := List.mem_append_left q (hp.mem_iff.mp hw)
          exact this
        · by_cases hoa : [o, a] ∈ ws
          · exact List.mem_append_left _ (pP.mem_iff.mpr (mP.mpr ⟨ho, hw, hoa⟩))
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (pQ.mem_iff.mpr (mQ.mpr ⟨ho, hw, hoa⟩)))))
    · exact h.runs_face (notin ha nab nca.symm)
        (row (fun o ho => (before o ho).2) (fun o ho => (after o ho).2) hc.2.1)
    · exact h.runs_face (notin hb nbc nab.symm)
        (row (fun o ho => ⟨(before o ho).2.2, (before o ho).1⟩) (fun o ho => ⟨(after o ho).2.2, (after o ho).1⟩) hc.2.2)
    · exact h.runs_face (notin hc' nca nbc.symm)
        (row (fun o ho => ⟨(before o ho).1, (before o ho).2.1⟩) (fun o ho => ⟨(after o ho).1, (after o ho).2.1⟩) hc.1)
  · have way : Way ws xs := ⟨total, fun x hx y hy z hz h₁ h₂ => closed h₁ h₂ fun h => hc ⟨x, hx, y, hy, z, hz, h⟩⟩
    have hr := way.sorted hn
    exact .inl ⟨arrange_perm ws xs, hr, fun i _ => h.runs_face (fun hm => (mem_without.mp hm).2 rfl)
      (List.Pairwise.sublist List.filter_sublist hr)⟩

end Cleap.Trace.Obs.FieldsEnv.Gap
