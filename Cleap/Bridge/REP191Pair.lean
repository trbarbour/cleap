import Cleap.Bridge.REP110Reduce
import Cleap.Bridge.REP175Lists

/-!
# Cleap.Bridge.REP191Pair: the face of a field that two absent lists lack (step REP191)

doc/TASK-LEAN-AFTER-1570.md (#1635), "REP191"; results in doc/reports/REPORT-REP191.md. A table lacks some lists. Take
away a field that just two of them, `p` and `q`, don't have. What is left is a table that lacks `p` and `q`.

* **`face`**: this table. **`counts`**: how many of its tails give a list without a field: one, one more if `p` gives
  it, and one more if `q` does. `size`: how many tails it has.
* `common`, `label`: the fields in both, and `q` in the names that `p` gives. **`Only a b c qs`**: which `q` there are,
  up to these names.
* **`to_label`**: the table with these names. `cases`: the finitely many lists that `label` gives for six fields.
* **`only_of`**: so `Only` follows from finitely many refutations, and of the lists that turn into each other when all
  tails are read backwards, or when `p` and `q` change places, one is enough.
-/

namespace Cleap.Trace.Obs.FieldsEnv

open Absent (pos pos_inj pos_list Word)

/-- **Other names for the fields**, different ones for different fields of the table. -/
theorem Lacks.rename {α β : Type} [DecidableEq α] [DecidableEq β] {ws gone : List (List α)} {xs : List α} {f : α → β}
    (hf : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) (og : ∀ g ∈ gone, ∀ x ∈ g, x ∈ xs) (h : Lacks ws gone xs) :
    Lacks (ws.map (List.map f)) (gone.map (List.map f)) (xs.map f) := by
  have same {m : α} (hm : m ∈ xs) {u : List α} (hu : ∀ x ∈ u, x ∈ xs) {vs : List (List α)}
      (hv : ∀ v ∈ vs, ∀ x ∈ v, x ∈ xs) :
      serving (f m) (u.map f) (vs.map (List.map f)) = serving m u vs := by
    unfold serving
    rw [List.filter_map, List.length_map]
    refine congrArg _ (List.filter_congr fun v hv' => ?_)
    show decide (without (f m) (v.map f) = u.map f) = _
    have e : without (f m) (v.map f) = (without m v).map f := by
      unfold without
      rw [List.filter_map]
      refine congrArg _ (List.filter_congr fun x hx => ?_)
      exact decide_eq_decide.mpr (not_congr ⟨hf _ (hv v hv' x hx) _ hm, congrArg f⟩)
    rw [e]
    exact decide_eq_decide.mpr ⟨Rest.names_inj hf (fun x hx => hv v hv' x (mem_without.mp hx).1) hu, congrArg _⟩
  exact {
    empty := List.mem_map.mpr ⟨[], h.empty, rfl⟩
    distinct := List.pairwise_map.mpr (h.distinct.imp_of_mem fun ha hb ne e => ne
        (Rest.names_inj hf (h.over _ ha) (h.over _ hb) e))
    nodup := fun _ hv₀ => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv₀
      exact List.pairwise_map.mpr ((h.nodup v hv).imp_of_mem fun ha hb ne e => ne
          (hf _ (h.over v hv _ ha) _ (h.over v hv _ hb) e))
    over := fun _ hv₀ _ hx => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv₀
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact List.mem_map_of_mem (h.over v hv y hy)
    absent := fun _ hg₀ hw => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg₀
      obtain ⟨v, hv, e⟩ := List.mem_map.mp hw
      exact h.absent g hg (Rest.names_inj hf (h.over v hv) (og g hg) e ▸ hv)
    quota := fun _ hm₀ u hu hs => by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hm₀
      obtain ⟨v, hv, rfl⟩ : ∃ v : List α, (∀ x ∈ v, x ∈ xs) ∧ v.map f = u := by
        clear hu
        induction u with
        | nil => exact ⟨[], nofun, rfl⟩
        | cons x u ih =>
          obtain ⟨v, hv, rfl⟩ := ih fun y hy => hs y (.tail _ hy)
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (hs x (.head _)).1
          exact ⟨y :: v, List.forall_mem_cons.mpr ⟨hy, hv⟩, rfl⟩
      rw [same hm hv h.over, same hm hv og]
      exact h.quota m hm v ((List.pairwise_map.mp hu).imp fun h e => h (congrArg f e)) fun x hx =>
        ⟨hv x hx, fun e => (hs _ (List.mem_map_of_mem hx)).2 (congrArg f e)⟩ }

namespace Two

section
variable {α : Type} [DecidableEq α] {ws rs : List (List α)} {xs p q : List α}

/-! ## The face -/

/-- **Without a field that just two lists lack, the table lacks these two.** They may be the same. All lists are absent.
-/
theorem face (E : Rest.Lists.Extras ws xs rs) (hn : xs.Nodup) (ne : ∀ r ∈ rs, r ≠ []) {x : α}
    (h : Rest.left x rs = [p, q]) :
    Lacks (keep (without x xs) ws) [p, q] (without x xs) :=
  h ▸ Lacks.of_surplus (E.surplus.face hn (fun r hr => (E.clean r hr).2) x) (hn.sublist List.filter_sublist)
    (mem_keep.mpr ⟨E.empty, nofun⟩) (E.distinct.sublist List.filter_sublist) fun r hr hw =>
      E.absent r (Rest.mem_left.mp hr).1 (ne r (Rest.mem_left.mp hr).1) (mem_keep.mp hw).1

/-- **The exact counts.** If both lists become `u` without `m`, three tails do. -/
theorem counts (S : Lacks ws [p, q] xs) {m : α} (hm : m ∈ xs) {u : List α} (hu : u.Nodup)
    (hs : ∀ x ∈ u, x ∈ xs ∧ x ≠ m) :
    serving m u ws = 1 + (if without m p = u then 1 else 0) + if without m q = u then 1 else 0 := by
  rw [S.quota m hm u hu hs]
  unfold serving
  rw [List.filter_cons, List.filter_cons]
  by_cases a : without m p = u <;> by_cases b : without m q = u <;> simp only [a, b, decide_true, decide_false,
      ite_true, ite_false] <;> rfl

/-- **How many tails**: two more than a tight table has. For six fields these are 328. -/
theorem size (E : Rest.Lists.Extras ws xs rs) (hn : xs.Nodup) (h₃ : 3 ≤ xs.length) {x : α} (hx : x ∈ xs)
    (h : Rest.left x rs = [p, q]) :
    (keep (without x xs) ws).length = low (without x xs).length + 2 := by
  have F := E.surplus.face hn (fun r hr => (E.clean r hr).2) x
  rw [h] at F
  have := without_length hn hx
  exact F.size (hn.sublist List.filter_sublist) (by omega)

/-! ## Names -/

/-- The fields that two lists share. -/
def common (p q : List α) : Nat := (q.filter fun x => decide (x ∈ p)).length

/-- `q` in the names that `p` gives: the fields of `p` are `0, 1, …` in its order, then come those of `q` alone, in the
order of `q`. -/
def label (p q : List α) : List Nat := q.map fun x => pos x (p ++ q.filter fun y => !decide (y ∈ p))

end

/-- **Which lists fit.** If a table for six fields lacks just `p` and `q`, with `a` and `b` fields and `c` in common,
then `q` is one of `qs` in the names that `p` gives. -/
def Only (a b c : Nat) (qs : List (List Nat)) : Prop :=
  ∀ (α : Type) [DecidableEq α] (ws : List (List α)) (xs p q : List α), xs.Nodup → xs.length = 6 → p.Nodup → q.Nodup →
    (∀ x ∈ p, x ∈ xs) → (∀ x ∈ q, x ∈ xs) → Lacks ws [p, q] xs → p.length = a → q.length = b → common p q = c →
        label p q ∈ qs

section
variable {α β : Type} [DecidableEq α] [DecidableEq β] {ws : List (List α)} {xs p q : List α} {f : α → β}

theorem pos_append {x : α} : ∀ {l : List α} (r : List α), x ∈ l → pos x (l ++ r) = pos x l
  | y :: l, r, h => by
    show (if x = y then 0 else pos x (l ++ r) + 1) = if x = y then 0 else pos x l + 1
    by_cases e : x = y
    · rw [ite_eq_left e, ite_eq_left e]
    · rw [ite_eq_right e, ite_eq_right e, pos_append r ((List.mem_cons.mp h).resolve_left e)]

theorem pos_map {x : α} (hx : x ∈ xs) (hf : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) : ∀ {l : List α}, (∀ y ∈ l, y ∈ xs) →
    pos (f x) (l.map f) = pos x l
  | [], _ => rfl
  | y :: l, h => by
    show (if f x = f y then 0 else pos (f x) (l.map f) + 1) = if x = y then 0 else pos x l + 1
    rw [pos_map hx hf fun z hz => h z (.tail _ hz)]
    by_cases e : x = y
    · rw [ite_eq_left e, ite_eq_left (congrArg f e)]
    · rw [ite_eq_right e, ite_eq_right fun c => e (hf x hx y (h y (.head _)) c)]

omit [DecidableEq α] [DecidableEq β] in
theorem mem_map_on (hf : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) (op : ∀ x ∈ p, x ∈ xs) {x : α} (hx : x ∈ xs) :
    f x ∈ p.map f ↔ x ∈ p :=
  ⟨fun h => by obtain ⟨y, hy, e⟩ := List.mem_map.mp h; exact hf y (op y hy) x hx e ▸ hy, List.mem_map_of_mem⟩

/-- Other names change neither the common fields nor the labels. -/
theorem common_map (hf : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) (op : ∀ x ∈ p, x ∈ xs) (oq : ∀ x ∈ q, x ∈ xs) :
    common (p.map f) (q.map f) = common p q := by
  unfold common
  rw [List.filter_map, List.length_map]
  exact congrArg _ (List.filter_congr fun x hx => decide_eq_decide.mpr (mem_map_on hf op (oq x hx)))

theorem label_map (hf : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) (op : ∀ x ∈ p, x ∈ xs) (oq : ∀ x ∈ q, x ∈ xs) :
    label (p.map f) (q.map f) = label p q := by
  unfold label
  have e : (q.map f).filter (fun y => !decide (y ∈ p.map f)) = (q.filter fun y => !decide (y ∈ p)).map f := by
    rw [List.filter_map]
    exact congrArg _ (List.filter_congr fun x hx => congrArg _ (decide_eq_decide.mpr (mem_map_on hf op (oq x hx))))
  rw [e, ← List.map_append, List.map_map]
  refine List.map_congr_left fun x hx => pos_map (oq x hx) hf fun y hy => ?_
  exact (List.mem_append.mp hy).elim (op y) fun h => oq y (List.mem_filter.mp h).1

/-- The fields in the order of their names. -/
def order (xs p q : List α) : List α :=
  (p ++ q.filter fun y => !decide (y ∈ p)) ++ xs.filter fun y => !decide (y ∈ p ++ q.filter fun y => !decide (y ∈ p))

/-- **The table with the names that `p` and `q` give.** -/
theorem to_label (S : Lacks ws [p, q] xs) (hx : xs.Nodup) (hp : p.Nodup) (hq : q.Nodup) (op : ∀ x ∈ p, x ∈ xs)
    (oq : ∀ x ∈ q, x ∈ xs) :
    (∃ ws', Lacks ws' [List.range p.length, label p q] (List.range xs.length)) ∧ (label p q).Nodup ∧
      (∀ x ∈ label p q, x ∈ List.range xs.length) ∧ common (List.range p.length) (label p q) = common p q ∧
      label (List.range p.length) (label p q) = label p q := by
  have no {l r : List α} {x : α} (h : x ∈ r.filter fun y => !decide (y ∈ l)) : x ∈ r ∧ x ∉ l := by
    have h := List.mem_filter.mp h
    exact ⟨h.1, by have h := h.2; rwa [Bool.not_eq_true', decide_eq_false_iff_not] at h⟩
  have add {l r : List α} (hl : l.Nodup) (hr : r.Nodup) : (l ++ r.filter fun y => !decide (y ∈ l)).Nodup :=
    List.nodup_append.mpr ⟨hl, hr.sublist List.filter_sublist, fun x hx y hy e => (no hy).2 (e ▸ hx)⟩
  have hu := add hp hq
  have ou : ∀ x ∈ p ++ q.filter fun y => !decide (y ∈ p), x ∈ xs := fun x h =>
    (List.mem_append.mp h).elim (op x) fun h => oq x (no h).1
  have ho : (order xs p q).Nodup := add hu hx
  have mo : ∀ x, x ∈ order xs p q ↔ x ∈ xs := fun x => by
    refine ⟨fun h => (List.mem_append.mp h).elim (ou x) fun h => (no h).1, fun h => ?_⟩
    by_cases c : x ∈ p ++ q.filter fun y => !decide (y ∈ p)
    · exact List.mem_append_left _ c
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨h, by rw [decide_eq_false c]; rfl⟩)
  have hl : (order xs p q).length = xs.length :=
    Nat.le_antisymm (length_le_of_nodup ho fun x h => (mo x).mp h) (length_le_of_nodup hx fun x h => (mo x).mpr h)
  have hf : ∀ x ∈ xs, ∀ y ∈ xs, pos x (order xs p q) = pos y (order xs p q) → x = y := fun x hx y hy e =>
    pos_inj ((mo x).mpr hx) ((mo y).mpr hy) e
  have T := S.rename (f := fun x => pos x (order xs p q)) hf
    (List.forall_mem_cons.mpr ⟨op, List.forall_mem_singleton.mpr oq⟩)
  have list {l : List α} (h : l.Nodup) : l.map (pos · l) = List.range l.length :=
    ((List.map_congr_left fun x _ => (Nat.zero_add _).symm).trans (pos_list h)).trans List.range_eq_range'.symm
  have ep : p.map (fun x => pos x (order xs p q)) = List.range p.length :=
    (List.map_congr_left fun x hx => by
      show pos x (_ ++ _) = _
      rw [pos_append _ (List.mem_append_left _ hx), pos_append _ hx]).trans (list hp)
  have eq : q.map (fun x => pos x (order xs p q)) = label p q := List.map_congr_left fun x hx => by
    refine pos_append _ ?_
    by_cases c : x ∈ p
    · exact List.mem_append_left _ c
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hx, by rw [decide_eq_false c]; rfl⟩)
  rw [List.map_cons, List.map_cons, List.map_nil, ep, eq] at T
  have all : ∀ x, x ∈ xs.map (fun x => pos x (order xs p q)) ↔ x ∈ List.range xs.length := fun x => by
    have := list ho
    rw [hl] at this
    rw [← this, List.mem_map, List.mem_map]
    exact exists_congr fun y => and_congr_left' (mo y).symm
  refine ⟨⟨_, T.congr all⟩, ?_, ?_, ?_, ?_⟩
  · rw [← eq]
    exact List.pairwise_map.mpr (hq.imp_of_mem fun ha hb ne e => ne (hf _ (oq _ ha) _ (oq _ hb) e))
  · rw [← eq]
    exact fun x h => (all x).mp (by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h; exact List.mem_map_of_mem (oq y hy))
  · rw [← ep, ← eq]; exact common_map hf op oq
  · have := label_map hf op oq
    rwa [ep, eq] at this

end

/-! ## Finitely many lists -/

/-- The lists that `label` gives, for six fields. -/
def cases (a b c : Nat) : List Word := (seqs (List.range 6) b).filter fun r =>
  Nat.beq r.length b && (Nat.beq (common (List.range a) r) c && Absent.same (label (List.range a) r) r)

/-- No table for six fields lacks just `0, 1, …` with `a` fields, and `r`. -/
def Refuted (a : Nat) (r : Word) : Prop := ∀ ws, ¬ Lacks ws [List.range a, r] (List.range 6)

/-- A list, and what it turns into: when all tails are read backwards, when the two lists change places, and both. -/
def turns (a : Nat) (r : Word) : List Word :=
  [r, label (List.range a).reverse r.reverse] ++
    bif Nat.beq a r.length then [label r (List.range a), label r.reverse (List.range a).reverse] else []

/-- Each of these refutes the list. -/
theorem Refuted.of_turn {a : Nat} (ha : a ≤ 6) {r u : Word} (hr : r.Nodup) (or : ∀ x ∈ r, x ∈ List.range 6)
    (hu : u ∈ turns a r)
    (no : Refuted a u) : Refuted a r := fun ws S => by
  have oa : ∀ x ∈ List.range a, x ∈ List.range 6 := fun x h => List.mem_range.mpr
      (Nat.lt_of_lt_of_le (List.mem_range.mp h) ha)
  have na := Absent.range_nodup a
  have back {l : Word} (o : ∀ x ∈ l, x ∈ List.range 6) : ∀ x ∈ l.reverse, x ∈ List.range 6 := fun x h => o x
      (List.mem_reverse.mp h)
  have go {p q : Word} {vs : List Word} (T : Lacks vs [p, q] (List.range 6)) (hp : p.Nodup) (hq : q.Nodup)
      (op : ∀ x ∈ p, x ∈ List.range 6) (oq : ∀ x ∈ q, x ∈ List.range 6) (l : p.length = a)
          (e : u = label p q) : False := by
    obtain ⟨⟨_, T⟩, _⟩ := to_label T (Absent.range_nodup 6) hp hq op oq
    rw [l, ← e] at T
    exact no _ T
  rcases List.mem_append.mp hu with h | h
  · rcases List.mem_cons.mp h with rfl | h
    · exact no _ S
    · exact go S.mirror (Bij.nodup_back.mpr na) (Bij.nodup_back.mpr hr) (back oa) (back or)
        (by rw [List.length_reverse, List.length_range]) (List.mem_singleton.mp h)
  · cases l : Nat.beq a r.length with
    | false => rw [l] at h; cases h
    | true =>
      rw [l] at h
      have l := (Nat.eq_of_beq_eq_true l).symm
      rcases List.mem_cons.mp h with h | h
      · exact go S.swap hr na or oa l h
      · exact go S.swap.mirror (Bij.nodup_back.mpr hr) (Bij.nodup_back.mpr na) (back or) (back oa)
          (List.length_reverse.trans l) (List.mem_singleton.mp h)

/-- Whether each of the finitely many lists is one of `qs`, or turns into one of `us`. -/
def covered (a b c : Nat) (qs us : List Word) : Bool := (cases a b c).all fun r =>
  qs.any (Absent.same r) || (turns a r).any fun t => us.any (Absent.same t)

/-- **From finitely many refutations to tables for any six fields.** -/
theorem only_of {a b c : Nat} {qs us : List Word} (ha : a ≤ 6) (h : covered a b c qs us = true)
    (no : ∀ u ∈ us, Refuted a u) :
    Only a b c qs := fun α _ ws xs p q hx h₆ hp hq op oq S lp lq lc => by
  obtain ⟨⟨_, T⟩, n, o, com, lab⟩ := to_label S hx hp hq op oq
  rw [h₆] at T o
  rw [lp] at T com lab
  have len : (label p q).length = b := (List.length_map _).trans lq
  have m : label p q ∈ cases a b c := List.mem_filter.mpr ⟨mem_seqs_of n o (Nat.le_of_eq len), by
    rw [len, com, lc, lab, Nat.beq_refl, Nat.beq_refl, Absent.same_iff.mpr rfl]; rfl⟩
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h _ m) with h | h
  · obtain ⟨r, hr, e⟩ := List.any_eq_true.mp h
    exact Absent.same_iff.mp e ▸ hr
  · obtain ⟨t, ht, h⟩ := List.any_eq_true.mp h
    obtain ⟨u, hu, e⟩ := List.any_eq_true.mp h
    exact (((no u hu).of_turn ha n o (Absent.same_iff.mp e ▸ ht)) _ T).elim

end Two

end Cleap.Trace.Obs.FieldsEnv
