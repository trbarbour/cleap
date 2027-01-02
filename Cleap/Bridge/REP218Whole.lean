import Cleap.Bridge.REP191Pair

/-!
# Cleap.Bridge.REP218Whole: when tails with all fields complete a table (step REP218)

doc/TASK-LEAN-AFTER-1702.md (#1763), "REP218"; results in doc/reports/REPORT-REP218.md. A table for `n` fields lacks some
lists, each with at most `n - 2` fields. Its tails with fewer than `n` fields are the *proper part*. The other tails have all
fields. These serve only the demands with `n - 1` fields, since a tail loses one field there.

* **`Proper P gone xs`**: the tails of `P` are shorter than `n`, and each demand with fewer than `n - 1` fields has its exact
  number of tails. `of_faces`: this holds if each face of `P` is a table.
* **`Covers P F xs`**: each demand with `n - 1` fields has one tail. Either it is itself in `P`, or just one tail of `F`
  serves it.
* **`complete_iff`**: tails `F` with all fields complete a proper part `P` if and only if `Covers P F xs`. `parts`: each table
  is made in this way. `never_two`: `P` alone never has two tails for a demand with `n - 1` fields, so there is no surplus.
* **`refutes`**, **`refutes_sound`**: a short certificate that no table has the tails `K` and lacks the tails `B`. It doesn't
  use the rest of the proper part.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Whole

open Absent (Word)

section
variable {α : Type} [DecidableEq α] {ws P F gone : List (List α)} {xs : List α}

/-- **The proper part of a table**: tails that lack a field, with the exact number for each demand that is shorter by two. -/
structure Proper (P gone : List (List α)) (xs : List α) : Prop where
  empty : [] ∈ P
  distinct : P.Nodup
  nodup : ∀ v ∈ P, v.Nodup
  over : ∀ v ∈ P, ∀ x ∈ v, x ∈ xs
  absent : ∀ g ∈ gone, g ∉ P
  short : ∀ v ∈ P, v.length < xs.length
  quota : ∀ m ∈ xs, ∀ u : List α, u.Nodup → (∀ x ∈ u, x ∈ xs ∧ x ≠ m) → u.length + 1 < xs.length →
    serving m u P = 1 + serving m u gone

/-- **The tails `F` have all fields, and each demand that lacks just one field has one tail**: itself, or one of `F`. -/
structure Covers (P F : List (List α)) (xs : List α) : Prop where
  nodup : ∀ f ∈ F, f.Nodup
  over : ∀ f ∈ F, ∀ x ∈ f, x ∈ xs
  all : ∀ f ∈ F, f.length = xs.length
  once : ∀ m ∈ xs, ∀ u : List α, u.Nodup → (∀ x ∈ u, x ∈ xs ∧ x ≠ m) → u.length + 1 = xs.length →
    (if u ∈ P then 1 else 0) + serving m u F = 1

/-- The absent lists lack two fields or more. -/
def Low (gone : List (List α)) (xs : List α) : Prop := ∀ g ∈ gone, g.length + 1 < xs.length

/-! ## How long a tail is that serves a demand -/

/-- A tail that serves `u` is `u`, or it has one field more. -/
theorem served {m : α} {u v : List α} (hv : v.Nodup) (e : without m v = u) : v = u ∨ v.length = u.length + 1 := by
  by_cases h : m ∈ v
  · exact .inr (e ▸ (without_length hv h).symm)
  · exact .inl (e ▸ (without_self h).symm)

theorem serving_append {m : α} {u : List α} {l l' : List (List α)} : serving m u (l ++ l') = serving m u l + serving m u l' := by
  unfold serving
  rw [List.filter_append, List.length_append]

theorem serving_zero {m : α} {u : List α} {l : List (List α)} (h : ∀ v ∈ l, without m v ≠ u) : serving m u l = 0 := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    have e : serving m u (v :: l) = serving m u l := by
      unfold serving
      rw [List.filter_cons, decide_eq_false (h v (.head _))]
      rfl
    rw [e, ih fun w hw => h w (.tail _ hw)]

theorem length_without {m : α} {v : List α} : (without m v).length ≤ v.length := List.length_filter_le ..

/-- Short absent lists serve no demand that lacks just one field. -/
theorem low_zero (hg : Low gone xs) {m : α} {u : List α} (hl : u.length + 1 = xs.length) : serving m u gone = 0 :=
  serving_zero fun g h e => by
    have a := hg g h
    have b := length_without (m := m) (v := g)
    rw [e] at b
    omega

/-- **Tails that lack a field serve such a demand only if they are it.** -/
theorem self_only (hd : P.Nodup) (hn : ∀ v ∈ P, v.Nodup) (hs : ∀ v ∈ P, v.length < xs.length) {m : α} {u : List α} (hm : m ∉ u)
    (hl : u.length + 1 = xs.length) : serving m u P = if u ∈ P then 1 else 0 := by
  have e : serving m u P = P.count u := by
    unfold serving
    rw [List.count, List.countP_eq_length_filter]
    refine congrArg _ (List.filter_congr fun v hv => ?_)
    rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]
    constructor
    · intro e
      refine (served (hn v hv) e).resolve_right fun c => ?_
      have := hs v hv
      omega
    · intro e
      rw [e, without_self hm]
  rw [e, hd.count]

/-- **No surplus**: the proper part never has two tails for a demand that lacks just one field. -/
theorem never_two (h : Proper P gone xs) {m : α} {u : List α} (hm : m ∉ u) (hl : u.length + 1 = xs.length) :
    serving m u P ≤ 1 := by
  rw [self_only h.distinct h.nodup h.short hm hl]
  by_cases c : u ∈ P
  · rw [ite_eq_left c]; exact Nat.le_refl _
  · rw [ite_eq_right c]; exact Nat.zero_le _

/-- A tail with all fields serves no shorter demand. -/
theorem full_zero (hn : ∀ f ∈ F, f.Nodup) (ha : ∀ f ∈ F, f.length = xs.length) {m : α} {u : List α}
    (hl : u.length + 1 < xs.length) : serving m u F = 0 :=
  serving_zero fun f hf e => by
    have := ha f hf
    rcases served (hn f hf) e with c | c
    · rw [c] at this; omega
    · omega

/-! ## The criterion -/

/-- No tail is chosen twice, since it would serve a demand twice. -/
theorem Covers.distinct (hx : xs ≠ []) (h : Covers P F xs) : F.Nodup := by
  refine List.nodup_iff_count.mpr fun f => Nat.le_of_not_lt fun hc => ?_
  have hf : f ∈ F := List.count_pos_iff.mp (Nat.lt_of_succ_lt hc)
  cases f with
  | nil => exact hx (List.length_eq_zero_iff.mp (h.all _ hf).symm)
  | cons m v =>
    have hn := List.nodup_cons.mp (h.nodup _ hf)
    have e : without m (m :: v) = v := by rw [without_same, without_self hn.1]
    have := h.once m (h.over _ hf m (.head _)) v hn.2
      (fun x hx => ⟨h.over _ hf x (.tail _ hx), fun c => hn.1 (c ▸ hx)⟩) (h.all _ hf)
    have le : F.count (m :: v) ≤ serving m v F := by
      unfold serving
      rw [← List.countP_eq_length_filter]
      refine List.countP_mono_left fun w _ hw => ?_
      rw [beq_iff_eq.mp hw]
      exact decide_eq_true e
    have := Nat.le_trans hc le
    omega

/-- **The criterion.** Tails with all fields complete a proper part exactly if they cover each demand that lacks one field and
isn't in the proper part once, and no other such demand. -/
theorem complete_iff (hx : xs ≠ []) (hg : Low gone xs) (h : Proper P gone xs) (ha : ∀ f ∈ F, f.length = xs.length) :
    Lacks (P ++ F) gone xs ↔ Covers P F xs := by
  constructor
  · intro S
    refine ⟨fun f hf => S.nodup f (List.mem_append_right _ hf), fun f hf => S.over f (List.mem_append_right _ hf), ha,
      fun m hm u hu hs hl => ?_⟩
    have q := S.quota m hm u hu hs
    rw [serving_append, self_only h.distinct h.nodup h.short (fun c => (hs m c).2 rfl) hl, low_zero hg hl] at q
    exact q
  · intro C
    refine ⟨List.mem_append_left _ h.empty, List.nodup_append.mpr ⟨h.distinct, C.distinct hx, fun v hv f hf e => ?_⟩, fun v hv => ?_,
      fun v hv => ?_, fun g hg' hw => ?_, fun m hm u hu hs => ?_⟩
    · have a := h.short v hv
      rw [e, C.all f hf] at a
      exact Nat.lt_irrefl _ a
    · exact (List.mem_append.mp hv).elim (h.nodup v) (C.nodup v)
    · exact (List.mem_append.mp hv).elim (h.over v) (C.over v)
    · rcases List.mem_append.mp hw with c | c
      · exact h.absent g hg' c
      · have a := hg g hg'
        have b := C.all g c
        omega
    · rw [serving_append]
      have le : u.length < xs.length := by
        have a := length_le_of_nodup hu (xs := without m xs) fun x hx => mem_without.mpr (hs x hx)
        have b : (without m xs).length < xs.length := by
          unfold without
          exact List.length_filter_lt_length_iff_exists.mpr ⟨m, hm, by rw [decide_eq_true rfl]; exact Bool.false_ne_true⟩
        exact Nat.lt_of_le_of_lt a b
      by_cases c : u.length + 1 < xs.length
      · rw [h.quota m hm u hu hs c, full_zero C.nodup C.all c, Nat.add_zero]
      · have hl : u.length + 1 = xs.length := Nat.le_antisymm le (Nat.le_of_not_lt c)
        rw [self_only h.distinct h.nodup h.short (fun c => (hs m c).2 rfl) hl, low_zero hg hl]
        exact C.once m hm u hu hs hl

/-- The tails that lack a field, and those that have all. -/
def low (ws : List (List α)) (xs : List α) : List (List α) := ws.filter fun v => Nat.blt v.length xs.length
def high (ws : List (List α)) (xs : List α) : List (List α) := ws.filter fun v => !Nat.blt v.length xs.length

/-- **Each table is made in this way.** -/
theorem parts (hx : xs ≠ []) (hg : Low gone xs) (S : Lacks ws gone xs) :
    Proper (low ws xs) gone xs ∧ Covers (low ws xs) (high ws xs) xs := by
  have sub {v} (hv : v ∈ low ws xs) : v ∈ ws ∧ v.length < xs.length :=
    ⟨(List.mem_filter.mp hv).1, Nat.blt_eq.mp (List.mem_filter.mp hv).2⟩
  have top {v} (hv : v ∈ high ws xs) : v ∈ ws ∧ v.length = xs.length := by
    obtain ⟨a, b⟩ := List.mem_filter.mp hv
    refine ⟨a, Nat.le_antisymm (length_le_of_nodup (S.nodup v a) (S.over v a)) (Nat.le_of_not_lt fun c => ?_)⟩
    rw [Nat.blt_eq.mpr c] at b
    cases b
  have sum (m : α) (u : List α) : serving m u (low ws xs) + serving m u (high ws xs) = serving m u ws := by
    unfold serving low high
    generalize hk : (fun v : List α => Nat.blt v.length xs.length) = k
    have hk' : (fun v : List α => !Nat.blt v.length xs.length) = fun v => !k v := by rw [← hk]
    rw [hk']
    clear hk hk' sub top S
    induction ws with
    | nil => rfl
    | cons v l ih =>
      simp only [List.filter_cons]
      cases k v <;> cases c : decide (without m v = u) <;>
        simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true, List.filter_cons, c, List.length_cons] <;> omega
  have P : Proper (low ws xs) gone xs := by
    refine ⟨List.mem_filter.mpr ⟨S.empty, Nat.blt_eq.mpr ?_⟩, S.distinct.sublist List.filter_sublist, fun v hv => S.nodup v (sub hv).1,
      fun v hv => S.over v (sub hv).1, fun g h hw => S.absent g h (sub hw).1, fun v hv => (sub hv).2, fun m hm u hu hs hl => ?_⟩
    · exact Nat.pos_of_ne_zero fun c => hx (List.length_eq_zero_iff.mp c)
    · rw [← S.quota m hm u hu hs, ← sum, full_zero (fun f hf => S.nodup f (top hf).1) (fun f hf => (top hf).2) hl, Nat.add_zero]
  refine ⟨P, fun f hf => S.nodup f (top hf).1, fun f hf => S.over f (top hf).1, fun f hf => (top hf).2, fun m hm u hu hs hl => ?_⟩
  rw [← self_only P.distinct P.nodup P.short (fun c => (hs m c).2 rfl) hl, sum, S.quota m hm u hu hs, low_zero hg hl]

/-- **Without one of the tails**, only the demands that it serves show it: a check that leaves these out accepts the others. -/
theorem drop_one {f : List α} (h : Covers P (f :: F) xs) {m : α} (hm : m ∈ xs) {u : List α} (hu : u.Nodup)
    (hs : ∀ x ∈ u, x ∈ xs ∧ x ≠ m) (hl : u.length + 1 = xs.length) :
    (if u ∈ P then 1 else 0) + serving m u F = if without m f = u then 0 else 1 := by
  have q := h.once m hm u hu hs hl
  have e : serving m u (f :: F) = (if without m f = u then 1 else 0) + serving m u F := by
    unfold serving
    by_cases c : without m f = u
    · rw [List.filter_cons, decide_eq_true c, ite_eq_left c, ite_eq_left rfl, List.length_cons, Nat.add_comm]
    · rw [List.filter_cons, decide_eq_false c, ite_eq_right c, ite_eq_right Bool.false_ne_true, Nat.zero_add]
  rw [e] at q
  by_cases c : without m f = u
  · rw [ite_eq_left c] at q ⊢; omega
  · rw [ite_eq_right c] at q ⊢; omega

/-! ## Other names, and backwards -/

/-- **Other names for the fields.** -/
theorem Proper.map {β : Type} [DecidableEq β] {f : α → β} (hf : ∀ x y, f x = f y → x = y) (h : Proper P gone xs) :
    Proper (P.map (List.map f)) (gone.map (List.map f)) (xs.map f) := by
  have inj {a b : List α} (e : a.map f = b.map f) : a = b := List.map_inj_right (fun x y => hf x y) |>.mp e
  refine ⟨List.mem_map.mpr ⟨[], h.empty, rfl⟩, nodup_map h.distinct fun _ _ _ _ => inj, fun _ hv₀ => ?_, fun _ hv₀ x hx => ?_,
    fun _ hg₀ hw => ?_, fun _ hv₀ => ?_, fun _ hm₀ u hu hs hl => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv₀
    exact nodup_map (h.nodup v hv) fun _ _ _ _ => hf _ _
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv₀
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact List.mem_map_of_mem (h.over v hv y hy)
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg₀
    obtain ⟨v, hv, e⟩ := List.mem_map.mp hw
    exact h.absent g hg (inj e ▸ hv)
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv₀
    rw [List.length_map, List.length_map]
    exact h.short v hv
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hm₀
    obtain ⟨v, rfl⟩ : ∃ v : List α, v.map f = u := by
      clear hu hl
      induction u with
      | nil => exact ⟨[], rfl⟩
      | cons x u ih =>
        obtain ⟨v, rfl⟩ := ih fun y hy => hs y (.tail _ hy)
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp (hs x (.head _)).1
        exact ⟨y :: v, rfl⟩
    rw [List.length_map, List.length_map] at hl
    rw [Lacks.serving_map hf, Lacks.serving_map hf]
    refine h.quota m hm v ((List.pairwise_map.mp hu).imp fun h e => h (congrArg f e)) (fun x hx => ?_) hl
    obtain ⟨y, hy, e⟩ := List.mem_map.mp (hs _ (List.mem_map_of_mem hx)).1
    exact ⟨hf _ _ e ▸ hy, fun e => (hs _ (List.mem_map_of_mem hx)).2 (congrArg f e)⟩

/-- **All tails read backwards.** -/
theorem Proper.mirror (h : Proper P gone xs) : Proper (P.map List.reverse) (gone.map List.reverse) xs := by
  refine ⟨List.mem_map.mpr ⟨[], h.empty, rfl⟩, nodup_map h.distinct fun _ _ _ _ e => List.reverse_inj.mp e, fun _ hv₀ => ?_,
    fun _ hv₀ x hx => ?_, fun _ hg₀ hw => ?_, fun _ hv₀ => ?_, fun m hm u hu hs hl => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv₀
    exact Bij.nodup_back.mpr (h.nodup v hv)
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv₀
    exact h.over v hv x (List.mem_reverse.mp hx)
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg₀
    obtain ⟨v, hv, e⟩ := List.mem_map.mp hw
    exact h.absent g hg (List.reverse_inj.mp e ▸ hv)
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv₀
    rw [List.length_reverse]
    exact h.short v hv
  · rw [Lacks.serving_reverse, Lacks.serving_reverse]
    exact h.quota m hm u.reverse (Bij.nodup_back.mpr hu) (fun x hx => hs x (List.mem_reverse.mp hx)) (by rwa [List.length_reverse])

/-- Only which fields there are counts. -/
theorem Proper.congr {ys : List α} (h : Proper P gone xs) (p : xs.Perm ys) : Proper P gone ys :=
  ⟨h.empty, h.distinct, h.nodup, fun v hv x hx => p.mem_iff.mp (h.over v hv x hx), h.absent, fun v hv => p.length_eq ▸ h.short v hv,
    fun m hm u hu hs hl => h.quota m (p.mem_iff.mpr hm) u hu (fun x hx => ⟨p.mem_iff.mpr (hs x hx).1, (hs x hx).2⟩) (p.length_eq ▸ hl)⟩

/-! ## From the faces -/

/-- A short list lacks a field, also one different from a given field that it doesn't have. -/
theorem misses {m : α} {u : List α} (hx : xs.Nodup) (hl : u.length + 1 < xs.length) : ∃ x ∈ xs, x ≠ m ∧ x ∉ u := by
  refine Decidable.byContradiction fun no => ?_
  have := length_le_of_nodup hx (xs := m :: u) fun x h => Decidable.byContradiction fun c =>
    no ⟨x, h, fun e => c (e ▸ .head _), fun e => c (.tail _ e)⟩
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt this hl)

/-- Leaving out the lists with a field `x` changes nothing for a demand without `x`. -/
theorem serving_keep {m x : α} {u : List α} {l : List (List α)} (ho : ∀ v ∈ l, ∀ y ∈ v, y ∈ xs) (hm : x ≠ m) (hu : x ∉ u) :
    serving m u (keep (without x xs) l) = serving m u l := by
  unfold serving keep
  rw [List.filter_filter]
  refine congrArg _ (List.filter_congr fun v hv => ?_)
  by_cases e : without m v = u
  · rw [decide_eq_true e, Bool.true_and, List.all_eq_true]
    exact fun y hy => decide_eq_true (mem_without.mpr ⟨ho v hv y hy, fun c => hu (e ▸ mem_without.mpr ⟨c ▸ hy, c ▸ hm⟩)⟩)
  · rw [decide_eq_false e, Bool.false_and]

/-- **A union of faces.** If the tails of `P` without any one field are a table for the other fields, `P` is a proper part. So the
faces needn't be compared with each other once they come from one list `P`. -/
theorem of_faces (hx : xs.Nodup) (hl : 1 < xs.length) (hg : Low gone xs) (og : ∀ g ∈ gone, ∀ x ∈ g, x ∈ xs)
    (distinct : P.Nodup) (over : ∀ v ∈ P, ∀ x ∈ v, x ∈ xs) (short : ∀ v ∈ P, v.length < xs.length)
    (h : ∀ x ∈ xs, Lacks (keep (without x xs) P) (keep (without x xs) gone) (without x xs)) : Proper P gone xs := by
  have face {v : List α} (hv : ∀ x ∈ v, x ∈ xs) (hs : v.length < xs.length) : ∃ x ∈ xs, ∀ y ∈ v, y ∈ without x xs := by
    refine Decidable.byContradiction fun no => ?_
    have := length_le_of_nodup hx (xs := v) fun x h => Decidable.byContradiction fun c =>
      no ⟨x, h, fun y hy => mem_without.mpr ⟨hv y hy, fun e => c (e ▸ hy)⟩⟩
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt this hs)
  refine ⟨?_, distinct, fun v hv => ?_, over, fun g hg' hw => ?_, short, fun m hm u hu hs hl => ?_⟩
  · obtain ⟨x, hx', _⟩ := face (v := []) nofun (Nat.lt_of_succ_lt hl)
    exact (mem_keep.mp (h x hx').empty).1
  · obtain ⟨x, hx', e⟩ := face (over v hv) (short v hv)
    exact (h x hx').nodup v (mem_keep.mpr ⟨hv, e⟩)
  · obtain ⟨x, hx', e⟩ := face (og g hg') (Nat.lt_of_succ_lt (hg g hg'))
    exact (h x hx').absent g (mem_keep.mpr ⟨hg', e⟩) (mem_keep.mpr ⟨hw, e⟩)
  · obtain ⟨x, hx', hm', hu'⟩ := misses (m := m) hx hl
    have q := (h x hx').quota m (mem_without.mpr ⟨hm, fun e => hm' e.symm⟩) u hu fun y hy =>
      ⟨mem_without.mpr ⟨(hs y hy).1, fun e => hu' (e ▸ hy)⟩, (hs y hy).2⟩
    rwa [serving_keep over hm' hu', serving_keep og hm' hu'] at q

/-! ## Two tails for one demand -/

/-- **A demand that lacks just one field never has two tails.** -/
theorem one_each (hg : Low gone xs) (S : Lacks ws gone xs) {m : α} (hm : m ∈ xs) {v w : List α} (hv : v ∈ ws) (hw : w ∈ ws)
    (e : without m v = without m w) (hl : (without m v).length + 1 = xs.length) : v = w := by
  have q := S.quota m hm (without m v) ((S.nodup v hv).sublist List.filter_sublist) fun x hx =>
    ⟨S.over v hv x (mem_without.mp hx).1, (mem_without.mp hx).2⟩
  rw [low_zero hg hl] at q
  refine Decidable.byContradiction fun ne => ?_
  have sub : [v, w].Nodup := List.nodup_cons.mpr ⟨fun c => ne (List.mem_singleton.mp c), List.pairwise_singleton _ _⟩
  have := length_le_of_nodup sub (xs := ws.filter fun z => decide (without m z = without m v)) fun z hz => by
    rcases List.mem_cons.mp hz with rfl | hz
    · exact List.mem_filter.mpr ⟨hv, decide_eq_true rfl⟩
    · obtain rfl := List.mem_singleton.mp hz
      exact List.mem_filter.mpr ⟨hw, decide_eq_true e.symm⟩
  exact absurd (show 2 ≤ 1 from Nat.le_trans this (Nat.le_of_eq q)) (by decide)

end

/-! ## Certificates -/

/-- Whether a known tail other than `v` serves a demand of `v` that lacks just one field. -/
def blocked (xs : Word) (K : List Word) (v : Word) : Bool :=
  xs.any fun m => decide ((without m v).length + 1 = xs.length) && K.any fun k => decide (without m v = without m k) && !decide (v = k)

/-- The tails that can still serve a demand that isn't a tail itself. -/
def open_ (xs : Word) (K : List Word) (m : Nat) (u : Word) : List Word := (Reuse.inserts m u).filter fun v => !blocked xs K v

/-- **A certificate** is a list of demands that aren't tails, each with the field that it lacks. If a demand has just one tail left,
this tail is known from there on. If it has none, there is no table. -/
def refutes (xs : Word) (B : List Word) : List Word → List (Nat × Word) → Bool
  | _, [] => false
  | K, (m, u) :: c =>
    decide (m ∈ xs) && decide (u ∈ B) && decide (u.Nodup) && (u.all fun x => decide (x ∈ xs) && !decide (x = m)) &&
      match open_ xs K m u with
      | [] => true
      | [v] => refutes xs B (v :: K) c
      | _ => false

theorem not_blocked {ws gone K : List Word} {xs : Word} (hg : Low gone xs) (S : Lacks ws gone xs) (hK : ∀ k ∈ K, k ∈ ws) {v : Word}
    (hv : v ∈ ws) : blocked xs K v = false := by
  cases c : blocked xs K v with
  | false => rfl
  | true =>
    obtain ⟨m, hm, h⟩ := List.any_eq_true.mp c
    obtain ⟨hl, h⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨k, hk, h⟩ := List.any_eq_true.mp h
    obtain ⟨e, ne⟩ := Bool.and_eq_true_iff.mp h
    rw [decide_eq_true (one_each hg S hm hv (hK k hk) (of_decide_eq_true e) (of_decide_eq_true hl))] at ne
    cases ne

/-- **No table has the tails `K` and lacks the tails `B`**, if the certificate is accepted. -/
theorem refutes_sound {ws gone B : List Word} {xs : Word} (hg : Low gone xs) (S : Lacks ws gone xs) (hB : ∀ b ∈ B, b ∉ ws) :
    ∀ {c : List (Nat × Word)} {K : List Word}, (∀ k ∈ K, k ∈ ws) → refutes xs B K c = true → False
  | [], _, _, h => Bool.false_ne_true h
  | (m, u) :: c, K, hK, h => by
    unfold refutes at h
    obtain ⟨h, h₅⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h, h₄⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h, h₃⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    have q := S.quota m (of_decide_eq_true h₁) u (of_decide_eq_true h₃) fun x hx => by
      obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h₄ x hx)
      refine ⟨of_decide_eq_true a, fun e => ?_⟩
      rw [decide_eq_true e] at b
      cases b
    have pos : 0 < (ws.filter fun v => decide (without m v = u)).length := by
      show 0 < serving m u ws
      rw [q, Nat.add_comm]
      exact Nat.succ_pos _
    obtain ⟨v, hv⟩ := List.exists_mem_of_length_pos pos
    obtain ⟨hv, e⟩ := List.mem_filter.mp hv
    have e := of_decide_eq_true e
    have there : v ∈ open_ xs K m u := by
      refine List.mem_filter.mpr ⟨?_, by rw [not_blocked hg S hK hv]; rfl⟩
      rcases List.mem_cons.mp (Reuse.mem_inserts (m := m) (S.nodup v hv)) with c | c
      · rw [e] at c
        exact (hB u (of_decide_eq_true h₂) (c ▸ hv)).elim
      · exact e ▸ c
    cases c₀ : open_ xs K m u with
    | nil => rw [c₀] at there; cases there
    | cons w l =>
      cases l with
      | cons _ _ => rw [c₀] at h₅; cases h₅
      | nil =>
        rw [c₀] at h₅ there
        obtain rfl := List.mem_singleton.mp there
        exact refutes_sound hg S hB (fun k hk => (List.mem_cons.mp hk).elim (· ▸ hv) (hK k)) h₅

end Cleap.Trace.Obs.FieldsEnv.Whole
