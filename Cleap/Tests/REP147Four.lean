import Cleap.Tests.REP112Four
import Cleap.Tests.REP141Sizes

/-!
# Cleap.Tests.REP147Four: three extra lists with four common fields leave out a fifth (step REP147)

doc/TASK-LEAN-AFTER-1314.md; doc/REVIEW-LEAN-AFTER-1314.md; results in doc/reports/REPORT-REP147.md. A table for seven fields has
three tails too many, and three absent lists account for them, as in step REP141.

* **`pruned`**: step REP112's argument with a weaker premise. A template of step REP94 and its weights leave no table in which at
  most two lists of the surplus are over the fields that the weights look at. How many lists there are together doesn't matter.
* **`left_out`**: so if a surplus of at most three lists has four common fields, all of them lack one and the same other field.
  With two lists or less there is no such table.
* **`four_total`**: with four common fields three absent lists have 16 fields or less together. **`total`**: so 17 or less in
  any case.
* **`sizes`**: 20 triples of lengths are left, of the 23 of step REP141. (7, 7, 4), (7, 6, 5) and (6, 6, 6) are out.
* **`seventeen`**: if there are 17, exactly three fields are in all lists, and each other one is in two.
* Controls: `restrictions` for the count of what a restriction leaves, with equal lists, and for a wrong field. `five_four`: a table
  for five fields in which three absent lists have four common fields and don't all lack the fifth.
-/

namespace Cleap.Tests.REP147

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest
open Cleap.Trace.Obs.FieldsEnv.Absent (Word Kind Upto upto)
open Cleap.Tests.REP94 (early late words two_kinds)
open Cleap.Tests.REP112 (Good missing noFive noOne weights turned early_good late_good templates forced_only of_words)

attribute [-instance] Fin.instLinearOrderPackage

/-! ## A template in the table -/

/-- **At most two lists over the fields `ys` are too few.** This is `no_table` of step REP112, but only the lists that are left
by the restriction to `ys` are counted, each as often as it is there. -/
theorem pruned {k : Kind} (hk : k ∈ [early, late]) {ws : List Word} (hs : ∀ v ∈ words [] k, v ∈ ws)
    (ht : ∀ c ∈ missing k, Tight (keep (without c (Upto 6)) ws) (without c (Upto 6)))
    {ys : List Nat} {y : Nat → Word → Int} (g : Good k (words [] k) ys y) (hy : ys.Nodup) (hl : ys.length ≤ 6)
    (hyx : ∀ x ∈ ys, x ∈ Upto 6) {rs : List Word} (S : Surplus ws (Upto 6) rs) (h₂ : (keep ys rs).length ≤ 2)
    (hn : ∀ r ∈ rs, r.Nodup) (hr : ∀ r ∈ rs, ∀ c ∈ missing k, c ∈ r) : False := by
  have S' := S.keep (Absent.range_nodup 7) hy hyx
  have hF : (keep ys (words [] k)).Nodup := (Absent.fresh_iff (templates k hk).1).1.sublist List.filter_sublist
  obtain ⟨R, p⟩ := Extra.cover_perm (L := keep ys ws) hF fun v hv =>
    mem_keep.mpr ⟨hs v (mem_keep.mp hv).1, (mem_keep.mp hv).2⟩
  have six {v : Word} (hv : v.Nodup) (ho : ∀ x ∈ v, x ∈ ys) : v ∈ seqs ys 6 :=
    mem_seqs_of hv ho (Nat.le_trans (length_le_of_nodup hv ho) hl)
  have b := S'.prune y p (s := 2020) (fun v hv => ?_) fun r hr' => ?_
  · have h := g.heavy
    omega
  · have hvW := p.mem_iff.mpr (List.mem_append_right _ hv)
    obtain ⟨hvw, hvy⟩ := mem_keep.mp hvW
    refine (g.bound v (six (S.nodup v hvw) hvy) fun c hc => Decidable.byContradiction fun no => ?_).2
    -- otherwise it is in the template, and then twice in a tight face
    have hvF := mem_keep.mpr ⟨forced_only hk hs ht hvw (S.over v hvw) hc no, hvy⟩
    have d := (ht c hc).distinct
    have two : 2 ≤ (keep ys ws).count v := by
      rw [p.count_eq, List.count_append]
      exact Nat.add_le_add (List.count_pos_iff.mpr hvF) (List.count_pos_iff.mpr hv)
    have one := List.nodup_iff_count.mp d v
    have e₁ : (keep ys ws).count v ≤ ws.count v := List.Sublist.count_le _ List.filter_sublist
    have e₂ : (keep (without c (Upto 6)) ws).count v = ws.count v := List.count_filter <|
      List.all_eq_true.mpr fun x hx => decide_eq_true (mem_without.mpr ⟨S.over v hvw x hx, fun e => no (e ▸ hx)⟩)
    omega
  · obtain ⟨hr', ho⟩ := mem_keep.mp hr'
    exact (g.bound r (six (hn r hr') ho) (hr r hr')).1

/-- The field that the weights for a template don't look at, and those that they do. -/
def unseen : List (Kind × Nat × List Nat) := [(early, 5, noFive), (late, 1, noOne)]

/-- The template, with its weights and the field that they don't look at. -/
theorem seen {k : Kind} (hk : k ∈ [early, late]) : ∃ (c : Nat) (ys : List Nat) (y : Nat → Word → Int), c ∈ Upto 6 ∧ c ∉ ys ∧
    Good k (words [] k) ys y ∧ ys.Nodup ∧ ys.length ≤ 6 ∧ ∀ x ∈ ys, x ∈ Upto 6 := by
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨5, noFive, weights, by decide, by decide, early_good, by decide, by decide, by decide⟩
  · cases List.mem_singleton.mp hk
    exact ⟨1, noOne, turned, by decide, by decide, late_good, by decide, by decide, by decide⟩

section
variable {α : Type} [DecidableEq α]

/-! ## Seven fields -/

/-- **Three lists or less with four common fields all lack one other field**, the one that the weights for the template don't
look at. The lists may be equal, and they may be in the table. -/
theorem left_out {ws rs : List (List α)} {xs ms : List α} (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs)
    (S : Surplus ws xs rs) (ho : [] ∈ ws) (h₃ : rs.length ≤ 3) (hn : ∀ r ∈ rs, r.Nodup) (hd : ms.Nodup)
    (h₄ : ms.length = 4) (hr : ∀ r ∈ rs, ∀ m ∈ ms, m ∈ r) : ∃ x, ∀ r ∈ rs, x ∉ r := by
  have long (m : α) : 2 ≤ (without m xs).length := by
    have := without_length hx (all m); omega
  obtain ⟨g, hg, k, hk, hm, hw⟩ := two_kinds hx h₇ all hd h₄ fun m hm =>
    (face_tight S hx ho (fun _ _ x _ => all x) (long m)).mpr fun r hr' => hr r hr' m hm
  obtain ⟨c, ys, y, hc, hcy, G, hy, hl, hyx⟩ := seen hk
  refine ⟨g c, fun r₀ h₀ hc₀ => ?_⟩
  -- the names back, from the fields to `0` to `6`, as in step REP112
  have hgn : ((Upto 6).map g).Nodup := nodup_names (xs := Upto 6) (fun x hx y hy => hg x (upto.mp hx) y (upto.mp hy))
    (Absent.range_nodup 7) fun _ h => h
  generalize hL : (Upto 6).map g = L at hgn
  have list : L.map (fun x => 0 + Absent.pos x L) = Upto 6 := by
    rw [Absent.pos_list hgn, ← hL, List.length_map]; rfl
  generalize (fun x => 0 + Absent.pos x L) = f at list
  have back : ∀ x ∈ Upto 6, f (g x) = x := by
    rw [← hL, List.map_map] at list
    exact List.map_inj_left.mp (list.trans (List.map_id _).symm)
  have mem (x : α) : x ∈ L := Decidable.byContradiction fun no => by
    have := length_le_of_nodup (List.nodup_cons.mpr ⟨no, hgn⟩) fun y _ => all y
    rw [List.length_cons, ← hL, List.length_map, h₇] at this
    exact absurd this (by decide)
  have inj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y := fun x hx y hy e => by
    rw [← hL] at hx hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    rw [back i hi, back j hj] at e
    rw [e]
  have S' := (S.keep hx hgn fun x _ => all x).map hgn (fun r hr' => (mem_keep.mp hr').2) inj
  rw [list] at S'
  have hr' : ∀ r ∈ (keep L rs).map (List.map f), r.Nodup ∧ ∀ c ∈ missing k, c ∈ r := fun r₀ h₀ => by
    obtain ⟨r, h, rfl⟩ := List.mem_map.mp h₀
    obtain ⟨h, ho⟩ := mem_keep.mp h
    refine ⟨nodup_names inj (hn r h) ho, fun c hc => ?_⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
    have le : ∀ k ∈ [early, late], ∀ b ∈ k, b.1 ∈ Upto 6 := by decide
    exact List.mem_map.mpr ⟨g b.1, hr r h _ ((hm _).mpr (List.mem_map.mpr ⟨b, hb, rfl⟩)), back _ (le k hk b hb)⟩
  -- the list with the unseen field isn't counted
  have less : (keep ys ((keep L rs).map (List.map f))).length ≤ 2 := by
    have a : (keep ys ((keep L rs).map (List.map f))).length < ((keep L rs).map (List.map f)).length := by
      refine List.length_filter_lt_length_iff_exists.mpr ⟨r₀.map f,
        List.mem_map_of_mem (mem_keep.mpr ⟨h₀, fun x _ => mem x⟩), fun h => hcy ?_⟩
      exact of_decide_eq_true (List.all_eq_true.mp h c (List.mem_map.mpr ⟨g c, hc₀, back c hc⟩))
    have b : ((keep L rs).map (List.map f)).length ≤ rs.length := by
      rw [List.length_map]; exact List.length_filter_le ..
    omega
  have hs : ∀ v ∈ words [] k, v ∈ (keep L ws).map (List.map f) := fun v hv => by
    obtain ⟨b, hb, i, e⟩ := of_words hv
    have := hw b hb i
    rw [e] at this
    refine List.mem_map.mpr ⟨v.map g, mem_keep.mpr ⟨this, fun x _ => mem x⟩, ?_⟩
    rw [List.map_map]
    refine (List.map_congr_left fun x hx => ?_).trans (List.map_id v)
    exact back x (upto.mpr (Nat.le_of_ble_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp (templates k hk).2 v hv) x hx)))
  have ht : ∀ c ∈ missing k, Tight (keep (without c (Upto 6)) ((keep L ws).map (List.map f))) (without c (Upto 6)) :=
    fun c hc => (face_tight S' (Absent.range_nodup 7) (List.mem_map.mpr ⟨[], mem_keep.mpr ⟨ho, nofun⟩, rfl⟩)
      (fun r h x hx => by
        obtain ⟨r, h, rfl⟩ := List.mem_map.mp h
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
        exact list ▸ List.mem_map_of_mem (mem y))
      ((by decide : ∀ k ∈ [early, late], ∀ c ∈ missing k, 2 ≤ (without c (Upto 6)).length) k hk c hc)).mpr
        fun r h => (hr' r h).2 c hc
  exact pruned hk hs ht G hy hl hyx S' less (fun r h => (hr' r h).1) fun r h => (hr' r h).2

/-! ## The lengths of three absent lists -/

omit [DecidableEq α] in
/-- A sum over some fields, with one of them in view. -/
theorem spread {f : α → List (List α)} {y : α} : ∀ {ys : List α}, y ∈ ys →
    ys.length + (f y).length ≤ (ys.map fun x => (f x).length).sum + (ys.filter fun x => (f x).isEmpty).length + 1 := by
  have most : ∀ ys : List α, ys.length ≤ (ys.map fun x => (f x).length).sum + (ys.filter fun x => (f x).isEmpty).length := by
    intro ys
    induction ys with
    | nil => exact Nat.le_refl 0
    | cons x ys ih =>
      rw [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons]
      cases f x with
      | nil => rw [List.isEmpty_nil, ite_eq_left rfl, List.length_cons, List.length_nil]; omega
      | cons _ _ => rw [List.isEmpty_cons, ite_eq_right Bool.false_ne_true, List.length_cons]; omega
  intro ys h
  induction ys with
  | nil => cases h
  | cons x ys ih =>
    rw [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons]
    rcases List.mem_cons.mp h with rfl | h
    · have := most ys
      cases f y with
      | nil => rw [List.isEmpty_nil, ite_eq_left rfl, List.length_cons, List.length_nil]; omega
      | cons _ _ => rw [List.isEmpty_cons, ite_eq_right Bool.false_ne_true, List.length_cons]; omega
    · have := ih h
      cases f x with
      | nil => rw [List.isEmpty_nil, ite_eq_left rfl, List.length_cons, List.length_nil]; omega
      | cons _ _ => rw [List.isEmpty_cons, ite_eq_right Bool.false_ne_true, List.length_cons]; omega

variable {ws : List (List α)} {xs p q r : List α}

/-- The fields that are in all three lists. -/
def shared (xs p q r : List α) : List α := xs.filter fun x => (left x [p, q, r]).isEmpty

theorem mem_shared {x : α} : x ∈ shared xs p q r ↔ x ∈ xs ∧ x ∈ p ∧ x ∈ q ∧ x ∈ r := by
  refine List.mem_filter.trans (and_congr_right' ⟨fun h => ?_, fun ⟨a, b, c⟩ => ?_⟩)
  · have h := List.isEmpty_iff.mp h
    have no {a : List α} (ha : a ∈ [p, q, r]) : x ∈ a := Decidable.byContradiction fun n =>
      absurd (h ▸ mem_left.mpr ⟨ha, n⟩ : a ∈ ([] : List (List α))) List.not_mem_nil
    exact ⟨no (.head _), no (.tail _ (.head _)), no (.tail _ (.tail _ (.head _)))⟩
  · rw [left_cons_not a, left_cons_not b, left_cons_not c]; rfl

/-- **How long the lists are together**, by the fields in all of them and the lists that lack one field `x`. -/
theorem room (h : Absent₃ ws xs p q r) (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (x : α) :
    p.length + q.length + r.length + (left x [p, q, r]).length ≤ 15 + (shared xs p q r).length := by
  have a := left_total hx (rs := [p, q, r]) h.clean
  have b := spread (f := fun x => left x [p, q, r]) (all x)
  have e : (shared xs p q r).length = (xs.filter fun x => (left x [p, q, r]).isEmpty).length := rfl
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at a
  omega

/-- **Four common fields: all three lack a fifth one.** -/
theorem four_out (h : Absent₃ ws xs p q r) (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs)
    (h₄ : 4 ≤ (shared xs p q r).length) : ∃ x, x ∉ p ∧ x ∉ q ∧ x ∉ r := by
  have sub {m : α} (hm : m ∈ (shared xs p q r).take 4) := (mem_shared.mp (List.mem_of_mem_take hm)).2
  obtain ⟨x, no⟩ := left_out hx h₇ all h.surplus h.empty (Nat.le_refl 3) (fun a ha => (h.clean a ha).1)
    ((hx.sublist List.filter_sublist).sublist (List.take_sublist 4 _)) (List.length_take_of_le h₄)
    (List.forall_mem_cons.mpr ⟨fun m hm => (sub hm).1, List.forall_mem_cons.mpr ⟨fun m hm => (sub hm).2.1,
      List.forall_mem_cons.mpr ⟨fun m hm => (sub hm).2.2, nofun⟩⟩⟩)
  exact ⟨x, no p (.head _), no q (.tail _ (.head _)), no r (.tail _ (.tail _ (.head _)))⟩

/-- **With four common fields they have 16 fields or less.** -/
theorem four_total (h : Absent₃ ws xs p q r) (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs)
    (h₄ : 4 ≤ (shared xs p q r).length) : p.length + q.length + r.length ≤ 16 := by
  obtain ⟨x, hp, hq, hr⟩ := four_out h hx h₇ all h₄
  have a := room h hx h₇ all x
  have b : (shared xs p q r).length ≤ 4 := REP141.few h hx h₇ all
  rw [left_cons_of hp, left_cons_of hq, left_cons_of hr] at a
  have : ((p :: q :: r :: left x []).length : Nat) = 3 := rfl
  omega

/-- **Together they have 17 fields or less.** -/
theorem total (h : Absent₃ ws xs p q r) (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) :
    p.length + q.length + r.length ≤ 17 := by
  by_cases h₄ : 4 ≤ (shared xs p q r).length
  · exact Nat.le_succ_of_le (four_total h hx h₇ all h₄)
  · have a := left_total hx (rs := [p, q, r]) h.clean
    match xs, h₇ with
    | x :: xs, h₇ =>
      -- a field that isn't in all of them
      obtain ⟨y, hy, no⟩ := Extra.another (few := shared (x :: xs) p q r) hx (by omega)
      have b := room h hx h₇ all y
      have : 1 ≤ (left y [p, q, r]).length := by
        cases e : left y [p, q, r] with
        | nil => exact absurd (List.mem_filter.mpr ⟨hy, by rw [e]; rfl⟩) no
        | cons _ _ => exact Nat.le_add_left ..
      omega

/-- **If they have 17, exactly three fields are in all of them, and each other field is in two.** -/
theorem seventeen (h : Absent₃ ws xs p q r) (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs)
    (h₁₇ : p.length + q.length + r.length = 17) : (shared xs p q r).length = 3 ∧
      ∀ x, x ∉ shared xs p q r → (left x [p, q, r]).length = 1 := by
  have few : (shared xs p q r).length ≤ 3 := Nat.le_of_not_lt fun h₄ => by
    have := four_total h hx h₇ all h₄; omega
  have one {x : α} (no : x ∉ shared xs p q r) : 1 ≤ (left x [p, q, r]).length := by
    cases e : left x [p, q, r] with
    | nil => exact absurd (List.mem_filter.mpr ⟨all x, by rw [e]; rfl⟩) no
    | cons _ _ => exact Nat.le_add_left ..
  obtain ⟨y, _, no⟩ := Extra.another (few := shared xs p q r) hx (by omega)
  have a := room h hx h₇ all y
  have b := one no
  exact ⟨by omega, fun x no => by have := room h hx h₇ all x; have := one no; omega⟩

/-- The lengths that are left, the longest first. -/
def sizeList : List (Nat × Nat × Nat) := [
  (3, 3, 3), (4, 3, 3), (5, 3, 3),
  (4, 4, 3), (5, 4, 3), (6, 4, 3), (5, 5, 3),
  (4, 4, 4), (5, 4, 4), (6, 4, 4), (7, 4, 4), (5, 5, 4), (6, 5, 4), (7, 5, 4), (6, 6, 4), (7, 6, 4),
  (5, 5, 5), (6, 5, 5), (7, 5, 5), (6, 6, 5)]

/-- These are the 23 of step REP141 without three. -/
theorem sizeList_eq : sizeList = REP141.sizeList.filter fun s => ![(7, 7, 4), (7, 6, 5), (6, 6, 6)].contains s := by decide

/-- **The lengths of three absent lists**, if the longest comes first. -/
theorem sizes (h : Absent₃ ws xs p q r) (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (pq : q.length ≤ p.length)
    (qr : r.length ≤ q.length) : (p.length, q.length, r.length) ∈ sizeList := by
  have a := REP141.sizes h hx h₇ all pq qr
  have b := total h hx h₇ all
  have key : ∀ s ∈ REP141.sizeList, s.1 + s.2.1 + s.2.2 ≤ 17 → s ∈ sizeList := by decide
  exact key _ a b

end

/-! ## Controls -/

/-- **What a restriction leaves**: equal lists count as often as they are there. So three equal lists without the field `5` are too
many for `pruned`, and two of them with a third that has `5` aren't. Without the field `1` no list is left at all, but for this
restriction the weights prove nothing: they are for the tails without `5`. -/
theorem restrictions : (keep noFive [[1, 2, 3, 4], [1, 2, 3, 4], [1, 2, 3, 4]]).length = 3 ∧
    (keep noFive [[1, 2, 3, 4], [1, 2, 3, 4], [1, 2, 3, 4, 5]]).length = 2 ∧
    (keep noOne [[1, 2, 3, 4], [1, 2, 3, 4], [1, 2, 3, 4]]).length = 0 ∧
    REP112.good early (words [] early) noOne weights = false := by decide +kernel

def fiveTable : List (List (Fin 5)) := REP141.table [
  0, 12, 13, 14, 15, 23, 24, 25, 43, 45, 53, 321, 341, 342, 351, 352, 354, 421, 521, 541, 542, 1324, 1325, 1425, 1523, 1543,
  2143, 2154, 2315, 2341, 2451, 2513, 2543, 3142, 3145, 3245, 4123, 4135, 4152, 4235, 4312, 4531, 4532, 5124, 5134, 5234, 5312,
  12354, 12453, 13542, 14352, 15324, 21345, 24153, 24351, 25314, 31524, 32541, 34125, 34512, 35214, 42531, 43215, 45213, 51423,
  52431, 53421, 54132]

/-- **Five fields**: `0`, `1`, `2` and `3` are in all three lists, and `4` is in two. So `four_out` needs more fields. A SAT solver
found the table, and nothing depends on that. -/
theorem five_four : Absent₃ fiveTable (digits 5) [0, 2, 4, 1, 3] [2, 3, 0, 1] [1, 3, 4, 2, 0] ∧
    shared (digits 5) [0, 2, 4, 1, 3] [2, 3, 0, 1] [1, 3, 4, 2, 0] = [0, 1, 2, 3] ∧
    ∀ x : Fin 5, ¬ (x ∉ [0, 2, 4, 1, 3] ∧ x ∉ [2, 3, 0, 1] ∧ x ∉ [1, 3, 4, 2, 0]) :=
  ⟨REP141.shown (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel), by decide, by decide⟩

end Cleap.Tests.REP147

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP147.pruned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP147.pruned
/-- info: 'Cleap.Tests.REP147.seen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP147.seen
/-- info: 'Cleap.Tests.REP147.left_out' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP147.left_out
/-- info: 'Cleap.Tests.REP147.spread' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP147.spread
/-- info: 'Cleap.Tests.REP147.mem_shared' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP147.mem_shared
/-- info: 'Cleap.Tests.REP147.room' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP147.room
/-- info: 'Cleap.Tests.REP147.four_out' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP147.four_out
/-- info: 'Cleap.Tests.REP147.four_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP147.four_total
/-- info: 'Cleap.Tests.REP147.total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP147.total
/-- info: 'Cleap.Tests.REP147.seventeen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP147.seventeen
/-- info: 'Cleap.Tests.REP147.sizeList_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP147.sizeList_eq
/-- info: 'Cleap.Tests.REP147.sizes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP147.sizes
/-- info: 'Cleap.Tests.REP147.restrictions' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP147.restrictions
/-- info: 'Cleap.Tests.REP147.five_four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP147.five_four
