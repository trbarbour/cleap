import Cleap.Bridge.REP109Rest
import Cleap.Bridge.REP110Reduce
import Cleap.Bridge.REP111One

/-!
# Cleap.Bridge.REP141Faces: the faces of a table with three extra lists (step REP141)

doc/TASK-LEAN-AFTER-1258.md; doc/REVIEW-LEAN-AFTER-1258.md; doc/DESIGN.md D24, D33, Q22. A table has a surplus of some lists
`rs` (step REP84). Its *face* `x` are the tails without the field `x`. Here the lists are three, and that there are three is a
premise.

* **`left x rs`**: the lists that don't have `x`. **`Surplus.face`**: they are the surplus of the face `x`, each as often as in
  `rs`. `left_total`: how many there are in all faces.
* **`Face`**, **`face_cases`**: with three lists a face is tight, or has one, two or three lists too many.
* **`Absent₃`**: three lists, and none of them is a tail. `Absent₃.at_`: its faces, in the form that the searches use.
* **`With₀`**: the case that one list is empty. The other two are absent. `With₀.fam`: a face without a field of both is a
  bijective table. `With₀.lone`: a face without a field of only one.
* `union_two`, `union_three`: how long lists can be that have few fields in common.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Rest

variable {α : Type} [DecidableEq α] {ws : List (List α)} {xs : List α} {rs : List (List α)} {p q r : List α} {x : α}

/-! ## What is left of the surplus -/

/-- The lists without the field `x`. -/
def left (x : α) (rs : List (List α)) : List (List α) := rs.filter fun r => !decide (x ∈ r)

theorem mem_left : r ∈ left x rs ↔ r ∈ rs ∧ x ∉ r := by
  unfold left; rw [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]

theorem left_cons_of {r : List α} (h : x ∉ r) : left x (r :: rs) = r :: left x rs := by
  unfold left; rw [List.filter_cons, decide_eq_false h]; rfl

theorem left_cons_not {r : List α} (h : x ∈ r) : left x (r :: rs) = left x rs := by
  unfold left; rw [List.filter_cons, decide_eq_true h]; rfl

theorem keep_left (h : ∀ r ∈ rs, ∀ y ∈ r, y ∈ xs) (x : α) : keep (without x xs) rs = left x rs := by
  refine List.filter_congr fun r hr => Bool.eq_iff_iff.mpr ?_
  rw [List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  exact ⟨fun a hx => (mem_without.mp (of_decide_eq_true (a x hx))).2 rfl,
    fun no y hy => decide_eq_true (mem_without.mpr ⟨h r hr y hy, fun e => no (e ▸ hy)⟩)⟩

/-- **The lists without `x` are the surplus of the face `x`.** -/
theorem Surplus.face (S : Surplus ws xs rs) (hn : xs.Nodup) (h : ∀ r ∈ rs, ∀ y ∈ r, y ∈ xs) (x : α) :
    Surplus (FieldsEnv.keep (without x xs) ws) (without x xs) (left x rs) :=
  keep_left h x ▸ S.keep hn (hn.sublist List.filter_sublist) fun _ hy => (mem_without.mp hy).1

/-- **In all faces together**: each list is there once for each field that it doesn't have. -/
theorem left_total (hn : xs.Nodup) : ∀ {rs : List (List α)}, (∀ r ∈ rs, r.Nodup ∧ ∀ y ∈ r, y ∈ xs) →
    (xs.map fun x => (left x rs).length).sum + (rs.map List.length).sum = xs.length * rs.length
  | [], _ => by
    have : ∀ ys : List α, (ys.map fun x => (left x ([] : List (List α))).length).sum = 0 := fun ys => by
      induction ys with
      | nil => rfl
      | cons y ys ih => rw [List.map_cons, List.sum_cons, ih]; rfl
    rw [this]; rfl
  | r :: rs, h => by
    obtain ⟨hr, h⟩ := List.forall_mem_cons.mp h
    have one : ∀ ys : List α, (ys.map fun x => (left x (r :: rs)).length).sum + (ys.filter fun x => decide (x ∈ r)).length =
        (ys.map fun x => (left x rs).length).sum + ys.length := fun ys => by
      induction ys with
      | nil => rfl
      | cons y ys ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.filter_cons, List.length_cons]
        by_cases hy : y ∈ r
        · rw [left_cons_not hy, decide_eq_true hy, ite_eq_left rfl, List.length_cons]; omega
        · rw [left_cons_of hy, decide_eq_false hy, ite_eq_right Bool.false_ne_true, List.length_cons]; omega
    have same : (xs.filter fun x => decide (x ∈ r)).length = r.length :=
      Extra.same_length (hn.sublist List.filter_sublist) hr.1 fun x => by
        rw [List.mem_filter, decide_eq_true_iff]
        exact ⟨And.right, fun a => ⟨hr.2 x a, a⟩⟩
    have a := one xs
    have b := left_total hn h
    rw [same] at a
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

/-! ## Three lists -/

/-- **The face `x`** by the number of lists that are left. -/
inductive Face (ws : List (List α)) (xs p q r : List α) (x : α) : Prop
  /-- All three have `x`. -/
  | tight (all : x ∈ p ∧ x ∈ q ∧ x ∈ r) (h : Tight (keep (without x xs) ws) (without x xs))
  /-- Only `a` is left. -/
  | one (a : List α) (e : left x [p, q, r] = [a]) (h : Extra.OneMore (keep (without x xs) ws) (without x xs))
    (same : Extra.extra (keep (without x xs) ws) (without x xs) = a)
  /-- Two are left. They can be the same. -/
  | two (a b : List α) (e : left x [p, q, r] = [a, b]) (S : Surplus (keep (without x xs) ws) (without x xs) [a, b])
    (h : TwoMore (keep (without x xs) ws) (without x xs))
  /-- None has `x`. -/
  | three (none : x ∉ p ∧ x ∉ q ∧ x ∉ r) (S : Surplus (keep (without x xs) ws) (without x xs) [p, q, r])

/-- **There is no other face.** -/
theorem face_cases (S : Surplus ws xs [p, q, r]) (hn : xs.Nodup) (h₅ : 5 ≤ xs.length) (ho : [] ∈ ws)
    (h : ∀ a ∈ [p, q, r], ∀ y ∈ a, y ∈ xs) (hx : x ∈ xs) : Face ws xs p q r x := by
  have F := S.face hn h x
  have hn' : (without x xs).Nodup := hn.sublist List.filter_sublist
  have h₄ : 4 ≤ (without x xs).length := by have := without_length hn hx; omega
  have ho' : [] ∈ keep (without x xs) ws := mem_keep.mpr ⟨ho, nofun⟩
  have one {a : List α} (e : left x [p, q, r] = [a]) : Face ws xs p q r x :=
    have ⟨O, e'⟩ := Surplus.oneMore (e ▸ F) hn' h₄ ho'
    .one a e O e'
  have two {a b : List α} (e : left x [p, q, r] = [a, b]) : Face ws xs p q r x :=
    .two a b e (e ▸ F) (Surplus.twoMore (e ▸ F) hn' (Nat.le_trans (by decide) h₄) ho')
  have nil : left x ([] : List (List α)) = [] := rfl
  by_cases hp : x ∈ p <;> by_cases hq : x ∈ q <;> by_cases hr : x ∈ r
  · refine .tight ⟨hp, hq, hr⟩ ((tight_iff_none hn' (Nat.le_trans (by decide) h₄)).mpr ⟨?_, ho'⟩)
    rwa [left_cons_not hp, left_cons_not hq, left_cons_not hr] at F
  · exact one (by rw [left_cons_not hp, left_cons_not hq, left_cons_of hr, nil])
  · exact one (by rw [left_cons_not hp, left_cons_of hq, left_cons_not hr, nil])
  · exact two (by rw [left_cons_not hp, left_cons_of hq, left_cons_of hr, nil])
  · exact one (by rw [left_cons_of hp, left_cons_not hq, left_cons_not hr, nil])
  · exact two (by rw [left_cons_of hp, left_cons_not hq, left_cons_of hr, nil])
  · exact two (by rw [left_cons_of hp, left_cons_of hq, left_cons_not hr, nil])
  · refine .three ⟨hp, hq, hr⟩ ?_
    rwa [left_cons_of hp, left_cons_of hq, left_cons_of hr] at F

/-- **Three extra lists that are no tails.** They can be the same. -/
structure Absent₃ (ws : List (List α)) (xs p q r : List α) : Prop where
  surplus : Surplus ws xs [p, q, r]
  empty : [] ∈ ws
  distinct : ws.Nodup
  clean : ∀ a ∈ [p, q, r], a.Nodup ∧ ∀ x ∈ a, x ∈ xs
  absent : ∀ a ∈ [p, q, r], a ∉ ws

namespace Absent₃

/-- The order of the three doesn't matter. -/
theorem perm {p' q' r' : List α} (h : Absent₃ ws xs p q r) (e : [p, q, r].Perm [p', q', r']) : Absent₃ ws xs p' q' r' where
  surplus := ⟨h.surplus.nodup, h.surplus.over, fun m hm => (h.surplus.all m hm).trans ((e.map _).append_right _)⟩
  empty := h.empty
  distinct := h.distinct
  clean a ha := h.clean a (e.mem_iff.mpr ha)
  absent a ha := h.absent a (e.mem_iff.mpr ha)

theorem turn (h : Absent₃ ws xs p q r) : Absent₃ ws xs q r p := h.perm (List.perm_append_comm (l₁ := [p]) (l₂ := [q, r]))
theorem swap (h : Absent₃ ws xs p q r) : Absent₃ ws xs q p r := h.perm (.swap ..)

/-- **The face `x`** in the form of step REP110. -/
theorem at_ (h : Absent₃ ws xs p q r) (hn : xs.Nodup) (x : α) :
    Lacks (keep (without x xs) ws) (left x [p, q, r]) (without x xs) :=
  .of_surplus (h.surplus.face hn (fun a ha => (h.clean a ha).2) x) (hn.sublist List.filter_sublist)
    (mem_keep.mpr ⟨h.empty, nofun⟩) (h.distinct.sublist List.filter_sublist)
    fun a ha hw => h.absent a (mem_left.mp ha).1 (mem_keep.mp hw).1

/-- **Each has three fields or more** (step REP93). -/
theorem three (h : Absent₃ ws xs p q r) (hn : xs.Nodup) {a : List α} (ha : a ∈ [p, q, r]) : 3 ≤ a.length :=
  Support.Glued.long h.surplus.all hn h.distinct h.surplus.nodup h.empty (fun he => h.absent [] he h.empty) ha (h.clean a ha).1
    (h.clean a ha).2 (h.absent a ha)

end Absent₃

/-! ## One of the lists is empty -/

/-- **The case with an empty list.** The empty tail is there (step REP93), and `p` and `q` are absent. -/
structure With₀ (ws : List (List α)) (xs p q : List α) : Prop where
  surplus : Surplus ws xs [p, q, []]
  distinct : ws.Nodup
  clean : ∀ a ∈ [p, q], a.Nodup ∧ ∀ x ∈ a, x ∈ xs
  absent : p ∉ ws ∧ q ∉ ws

namespace With₀

theorem swap (h : With₀ ws xs p q) : With₀ ws xs q p :=
  ⟨⟨h.surplus.nodup, h.surplus.over, fun m hm => (h.surplus.all m hm).trans (((List.Perm.swap ..).map _).append_right _)⟩,
    h.distinct, fun a ha => h.clean a ((List.Perm.swap ..).mem_iff.mp ha), h.absent.symm⟩

theorem over (h : With₀ ws xs p q) : ∀ r ∈ [p, q, []], ∀ y ∈ r, y ∈ xs := by
  refine List.forall_mem_cons.mpr ⟨(h.clean p List.mem_cons_self).2, List.forall_mem_cons.mpr
    ⟨(h.clean q (List.mem_cons_of_mem _ List.mem_cons_self)).2, List.forall_mem_cons.mpr ⟨nofun, nofun⟩⟩⟩

theorem empty (h : With₀ ws xs p q) (hn : xs.Nodup) (h₀ : xs ≠ []) :
    [] ∈ ws ∧ p ≠ [] ∧ q ≠ [] ∧ ∀ x ∈ xs, [x] ∉ [p, q, []] := by
  obtain ⟨_, ho, one⟩ := Support.Glued.empty_once h.surplus.all hn h.distinct h.surplus.nodup h₀
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  exact ⟨ho, fun e => h.absent.1 (e ▸ ho), fun e => h.absent.2 (e ▸ ho), one⟩

/-- **Two fields or more** in the other two (step REP93). -/
theorem two (h : With₀ ws xs p q) (hn : xs.Nodup) (h₀ : xs ≠ []) : 2 ≤ p.length := by
  obtain ⟨_, np, _, one⟩ := h.empty hn h₀
  match p, h, np, one with
  | [], _, np, _ => exact absurd rfl np
  | [x], h, _, one => exact absurd List.mem_cons_self (one x ((h.clean [x] List.mem_cons_self).2 x List.mem_cons_self))
  | _ :: _ :: _, _, _, _ => exact Nat.le_add_left ..

/-- **Without a field of both**, the words are a bijective table without the empty word (step REP72). -/
theorem fam (h : With₀ ws xs p q) (hn : xs.Nodup) (hp : x ∈ p) (hq : x ∈ q) (h₀ : without x xs ≠ []) :
    Bij.Fam (without x xs) fun w => (w ∈ ws ∧ w ≠ []) ∧ x ∉ w := by
  have F := h.surplus.face hn h.over x
  rw [left_cons_not hp, left_cons_not hq, left_cons_of List.not_mem_nil, show left x ([] : List (List α)) = [] from rfl] at F
  have hn' : (without x xs).Nodup := hn.sublist List.filter_sublist
  have hd : (keep (without x xs) ws).Nodup := h.distinct.sublist List.filter_sublist
  obtain ⟨_, ho, _⟩ := Support.Glued.empty_once (rs := [[]]) F.all hn' hd F.nodup h₀ List.mem_cons_self
  have f := Bij.perm_front ho
  have n := List.nodup_cons.mp (f.nodup_iff.mp hd)
  have mem {w : List α} : w ∈ (keep (without x xs) ws).erase [] ↔ (w ∈ ws ∧ w ≠ []) ∧ x ∉ w := by
    constructor
    · intro hw
      have hw' := mem_keep.mp (f.mem_iff.mpr (List.mem_cons_of_mem _ hw))
      exact ⟨⟨hw'.1, fun e => n.1 (e ▸ hw)⟩, fun hx => (mem_without.mp (hw'.2 x hx)).2 rfl⟩
    · rintro ⟨⟨hw, ne⟩, hx⟩
      refine (List.mem_cons.mp (f.mem_iff.mp (mem_keep.mpr ⟨hw, fun y hy => mem_without.mpr
        ⟨h.surplus.over w hw y hy, fun (e : y = x) => hx (e ▸ hy)⟩⟩))).resolve_left ne
  have B : Bij.Bijective ((keep (without x xs) ws).erase []) (without x xs) := by
    refine ⟨n.2, fun w hw => h.surplus.nodup w (mem.mp hw).1.1, fun w hw y hy => mem_without.mpr
      ⟨h.surplus.over w (mem.mp hw).1.1 y hy, fun e => (mem.mp hw).2 (e ▸ hy)⟩, fun m hm u hu hs => ?_, fun m hm w hw v hv e => ?_⟩
    · have a := ((f.map _).symm.trans (F.all m hm)).cons_inv
      exact List.mem_map.mp (a.mem_iff.mpr (Extra.mem_targets.mpr ⟨hu, hs⟩))
    · have a := ((f.map _).symm.trans (F.all m hm)).cons_inv
      exact Bij.nodup_map_inj (a.nodup_iff.mpr (Extra.targets_nodup hn' m)) w hw v hv e
  have G := B.fam n.1
  exact (funext fun w => propext mem) ▸ G

/-- **Without a field of only `q`**, the words are a table of step REP111 for `p`. -/
theorem lone (h : With₀ ws xs p q) (hn : xs.Nodup) (hp : x ∉ p) (hq : x ∈ q)
    (h₀ : without x xs ≠ []) : Bij.Lone p (without x xs) (· ∈ (keep (without x xs) ws).erase []) := by
  have F := h.surplus.face hn h.over x
  rw [left_cons_of hp, left_cons_not hq, left_cons_of List.not_mem_nil, show left x ([] : List (List α)) = [] from rfl] at F
  have c := h.clean p List.mem_cons_self
  exact Bij.lone_of F (hn.sublist List.filter_sublist) h₀ (h.distinct.sublist List.filter_sublist)
    ⟨c.1, fun y hy => mem_without.mpr ⟨c.2 y hy, fun e => hp (e ▸ hy)⟩⟩ fun hw => h.absent.1 (mem_keep.mp hw).1

/-- **If `p` has three fields, `q` has no others.** Only six fields are left, and no number is assumed. -/
theorem three (h : With₀ ws xs p q) (hn : xs.Nodup) (h₂ : 2 ≤ xs.length) (h₃ : p.length = 3) : ∀ x ∈ q, x ∈ p := fun x hx =>
  Decidable.byContradiction fun no => by
    have c := h.clean p List.mem_cons_self
    have h₀ : without x xs ≠ [] := fun e => by
      have := without_length hn ((h.clean q (List.mem_cons_of_mem _ List.mem_cons_self)).2 x hx)
      rw [e, List.length_nil] at this; omega
    have L := h.lone hn no hx h₀
    match p, h₃, c, no, L with
    | [a, b, d], _, c, no, L =>
      exact L.not_three c.1 (fun y hy => mem_without.mpr ⟨c.2 y hy, fun e => no (e ▸ hy)⟩) rfl

end With₀

/-! ## Few common fields -/

/-- Two lists that share only fields of `p`. -/
theorem union_two (hq : q.Nodup) (hr : r.Nodup) (oq : ∀ x ∈ q, x ∈ xs) (or : ∀ x ∈ r, x ∈ xs)
    (h : ∀ x ∈ q, x ∈ r → x ∈ p) : q.length + r.length ≤ xs.length + p.length := by
  have a := common_room hq hr oq or
  have b : (common q r).length ≤ p.length := length_le_of_nodup (hq.sublist List.filter_sublist) fun x hx =>
    h x (mem_common.mp hx).1 (mem_common.mp hx).2
  omega

/-- A third list has few fields of two lists, if those are in both. -/
theorem union_three (hp : p.Nodup) (hq : q.Nodup) (hr : r.Nodup) (op : ∀ x ∈ p, x ∈ xs) (oq : ∀ x ∈ q, x ∈ xs)
    (or : ∀ x ∈ r, x ∈ xs) (h : ∀ x ∈ r, x ∈ p ∨ x ∈ q → x ∈ p ∧ x ∈ q) :
    r.length + p.length + q.length ≤ xs.length + 2 * (common p q).length := by
  have a := split_length (fun x => decide (x ∈ common p q)) r
  have b : (r.filter fun x => decide (x ∈ common p q)).length ≤ (common p q).length :=
    length_le_of_nodup (hr.sublist List.filter_sublist) fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have c := split_length (fun x => decide (x ∈ q)) p
  have new {x : α} (hx : x ∈ r.filter fun x => !decide (x ∈ common p q)) : x ∈ r ∧ x ∉ p ∧ x ∉ q := by
    obtain ⟨hx, n⟩ := List.mem_filter.mp hx
    rw [Bool.not_eq_true', decide_eq_false_iff_not, mem_common] at n
    exact ⟨hx, fun a => n (h x hx (.inl a)), fun a => n (h x hx (.inr a))⟩
  have d := length_le_of_nodup (xs := xs) (l := (r.filter fun x => !decide (x ∈ common p q)) ++
      ((p.filter fun x => !decide (x ∈ q)) ++ q)) ?_ ?_
  · rw [List.length_append, List.length_append] at d
    have : (common p q).length = (p.filter fun x => decide (x ∈ q)).length := rfl
    omega
  · refine List.nodup_append.mpr ⟨hr.sublist List.filter_sublist, List.nodup_append.mpr ⟨hp.sublist List.filter_sublist, hq,
      fun x hx y hy e => ?_⟩, fun x hx y hy e => ?_⟩
    · have := (List.mem_filter.mp hx).2
      rw [decide_eq_true (e ▸ hy)] at this; cases this
    · exact (List.mem_append.mp hy).elim (fun a => (new hx).2.1 (e ▸ (List.mem_filter.mp a).1)) fun a => (new hx).2.2 (e ▸ a)
  · exact fun x hx => (List.mem_append.mp hx).elim (fun a => or x (new a).1) fun a =>
      (List.mem_append.mp a).elim (fun a => op x (List.mem_filter.mp a).1) (oq x)

end Cleap.Trace.Obs.FieldsEnv.Rest
