import Cleap.Tests.REP203Faces
import Cleap.Tests.REP208Group

/-!
# Cleap.Tests.REP213Corner: the patterns with a short list and few common fields (step REP213)

doc/TASK-LEAN-AFTER-1702.md (#1763), "REP213"; results in doc/reports/REPORT-REP213.md. Four lists are absent from a table for seven fields.
Which patterns have a list of three fields and at most one field in all four lists?

* **`covered`**: just the ten classes of `corners`. The kernel goes through all patterns with a list of three fields, and uses the lengths
  and the order rules. It needs no faces, no star, no order of the fields, and no list that a program wrote.
* **`split`**: so a table has two common fields or more, or only lists of four fields or more, or one of the eight classes of `eight`, which
  are the note's A to H. No premise.
* **`Is.fields`**: a class says which fields each list has, in the letters of the note.
* **`exact`**: seven fields need 6,401 orders exactly if none of the three cases occurs.
* Controls: `all_open`, `counted`, `different`, `each_used`, `two_common`, `any_order`, `old_twelve`.
-/

namespace Cleap.Tests.REP213

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv
open Cleap.Trace.Obs.Coins.Any.Chain (Order Decides)
open Rest.Lists (mask pattern Extras masks bags rows)
open Cleap.Trace.Obs.FieldsEnv.Absent (Word)
open Orders (orders fits)
open REP169 (Left)
open REP186A (Absent)
open REP195 (rules)
open REP203 (shaped)
open REP208 (turned rearranged rearranged_perm of_map)

set_option Elab.async false
set_option maxRecDepth 100000

/-! ## The classes -/

/-- The masks of the fields `0` to `6`, if the lists have these fields. -/
def masksOf (c : List Word) : List (List Bool) := (List.range 7).map fun i => c.map fun s => s.any (Nat.beq i)

/-- **The eight classes of the note**, A to H: which fields each list has. -/
def eight : List (List Word) := [
  [[1, 2, 3, 6], [4, 5, 6], [4, 5, 6], [4, 5, 6]],
  [[0, 1, 2, 3], [4, 5, 6], [4, 5, 6], [4, 5, 6]],
  [[0, 1, 2, 3, 6], [4, 5, 6], [4, 5, 6], [4, 5, 6]],
  [[0, 1, 2, 6], [3, 4, 5, 6], [4, 5, 6], [4, 5, 6]],
  [[0, 1, 4, 5, 6], [2, 3, 4, 6], [2, 3, 5, 6], [4, 5, 6]],
  [[0, 1, 4, 5, 6], [1, 2, 3, 6], [2, 3, 4, 5, 6], [4, 5, 6]],
  [[0, 1, 2, 3], [0, 1, 4, 5, 6], [2, 3, 4, 5, 6], [4, 5, 6]],
  [[0, 1, 2, 3, 6], [0, 1, 4, 5, 6], [2, 3, 4, 5, 6], [4, 5, 6]]]

/-- The class that step REP203's shape B excludes. -/
def shapeB : List Word := [[0, 1, 4, 6], [2, 3, 5, 6], [4, 5, 6], [4, 5, 6]]

/-- Step REP202's twelve patterns. -/
def twelve : List Word := [[0, 1, 2, 4, 6], [0, 1, 3, 5, 6], [2, 3, 4, 5, 6], [4, 5, 6]]

/-- **The ten classes** that the lengths and the order rules leave. -/
def corners : List (List Word) := twelve :: shapeB :: eight

/-- **The four lists have the fields of a class**, for some order of the lists and some names of the fields: `ys` gives the names. -/
def Is {α : Type} [DecidableEq α] (xs : List α) (rs : List (List α)) (c : List Word) : Prop :=
  ∃ ys rs', ys.Perm xs ∧ rs.Perm rs' ∧ pattern ys rs' = masksOf c

/-! ## The patterns with a list of three fields -/

/-- The masks of three fields that the first list has, and of four that it hasn't. -/
def lefts : List (List (List Bool)) := bags ((masks 3).map (true :: ·)) 3
def rights : List (List (List Bool)) := bags ((masks 3).map (false :: ·)) 4

/-- At most one field is in all lists. -/
def few (ms : List (List Bool)) : Bool := Nat.ble (ms.filter (·.all id)).length 1

/-- Is it a pattern of one of these classes, in any order of the lists and fields? -/
def among (cs : List (List Word)) (ms : List (List Bool)) : Bool :=
  cs.any fun c => (orders [0, 1, 2, 3]).any fun s => rearranged (masksOf c) (turned s ms)

/-- **What is known of a pattern**: the lengths, and orders that fit the rules. -/
def open_ (ms : List (List Bool)) : Bool :=
  (Rest.Lists.fits 3 4 4 4 ms && Rest.Lists.apart (rows 4 ms) ms) && fits rules ms

/-- A pattern has two common fields, or is closed, or is one of the ten classes. -/
def told (ms : List (List Bool)) : Bool := !few ms || (!open_ ms || among corners ms)

/-- All patterns whose first three fields are among `n` of `lefts`, after `k` others. -/
def part (k n : Nat) : Bool := ((lefts.drop k).take n).all fun a => rights.all fun b => told (a ++ b)

theorem part0 : part 0 2 = true := by decide +kernel
theorem part2 : part 2 2 = true := by decide +kernel
theorem part4 : part 4 2 = true := by decide +kernel
theorem part6 : part 6 2 = true := by decide +kernel
theorem part8 : part 8 2 = true := by decide +kernel
theorem part10 : part 10 5 = true := by decide +kernel
theorem part15 : part 15 5 = true := by decide +kernel
theorem part20 : part 20 5 = true := by decide +kernel
theorem part25 : part 25 5 = true := by decide +kernel
theorem part30 : part 30 10 = true := by decide +kernel
theorem part40 : part 40 10 = true := by decide +kernel
theorem part50 : part 50 10 = true := by decide +kernel
theorem part60 : part 60 20 = true := by decide +kernel
theorem part80 : part 80 20 = true := by decide +kernel
theorem part100 : part 100 20 = true := by decide +kernel

theorem cut {β : Type} : ∀ (n m : Nat) (l : List β), l.take (n + m) = l.take n ++ (l.drop n).take m
  | 0, m, l => by rw [Nat.zero_add]; rfl
  | n + 1, m, [] => by rw [List.take_nil, List.take_nil, List.drop_nil, List.take_nil]; rfl
  | n + 1, m, x :: l => by rw [Nat.succ_add]; exact congrArg (x :: ·) (cut n m l)

theorem join (k n m : Nat) (h : part k n = true) (h' : part (k + n) m = true) : part k (n + m) = true := by
  unfold part at h h' ⊢
  rw [cut, List.all_append, h, List.drop_drop, h']; rfl

theorem all_parts : part 0 120 = true := by
  have h : part 0 4 = true := join 0 2 2 part0 part2
  have h : part 0 6 = true := join 0 4 2 h part4
  have h : part 0 8 = true := join 0 6 2 h part6
  have h : part 0 10 = true := join 0 8 2 h part8
  have h : part 0 15 = true := join 0 10 5 h part10
  have h : part 0 20 = true := join 0 15 5 h part15
  have h : part 0 25 = true := join 0 20 5 h part20
  have h : part 0 30 = true := join 0 25 5 h part25
  have h : part 0 40 = true := join 0 30 10 h part30
  have h : part 0 50 = true := join 0 40 10 h part40
  have h : part 0 60 = true := join 0 50 10 h part50
  have h : part 0 80 = true := join 0 60 20 h part60
  have h : part 0 100 = true := join 0 80 20 h part80
  have h : part 0 120 = true := join 0 100 20 h part100
  exact h

/-- **The kernel's pass**: 120 times 330 patterns. -/
theorem all_told : ∀ a ∈ lefts, ∀ b ∈ rights, told (a ++ b) = true := fun a ha b hb => by
  have h := all_parts
  have l : (lefts.drop 0).take 120 = lefts := List.take_of_length_le (by decide +kernel)
  unfold part at h
  rw [l] at h
  exact List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb

/-! ## Every table is there -/

section
variable {α : Type} [DecidableEq α] {ws rs rs' : List (List α)} {xs ys : List α} {c : List Word}

/-- **Some order of the fields is in the list**, if the first list has three of seven fields. -/
theorem listed {r a b d : List α} (hx : xs.Nodup) (h₇ : xs.length = 7) (hr : r.Nodup) (o : ∀ x ∈ r, x ∈ xs) (h₃ : r.length = 3) :
    ∃ ys : List α, ys.Perm xs ∧ ∃ p ∈ lefts, ∃ q ∈ rights, pattern ys [r, a, b, d] = p ++ q := by
  let f := mask [r, a, b, d]
  have le : (xs.filter fun x => decide (x ∈ r)).length = 3 := by
    have q : (xs.filter fun x => decide (x ∈ r)).Perm r := ?_
    · exact q.length_eq.trans h₃
    refine Extra.same_perm hr (hx.sublist List.filter_sublist) fun y => ?_
    rw [List.mem_filter, decide_eq_true_iff]
    exact ⟨And.right, fun h => ⟨o y h, h⟩⟩
  have p := List.filter_append_perm (fun x => decide (x ∈ r)) xs
  have ri : (xs.filter fun x => !decide (x ∈ r)).length = 4 := by
    have := p.length_eq
    rw [List.length_append, le, h₇] at this
    omega
  have m (x : α) : mask [a, b, d] x ∈ masks 3 := Rest.Lists.mem_masks (mask [a, b, d] x)
  obtain ⟨us, pu, hu⟩ := Rest.Lists.mem_bags f ((masks 3).map (true :: ·)) (xs.filter fun x => decide (x ∈ r)) fun x h =>
    List.mem_map.mpr ⟨_, m x, by rw [← (List.mem_filter.mp h).2]; rfl⟩
  obtain ⟨vs, pv, hv⟩ := Rest.Lists.mem_bags f ((masks 3).map (false :: ·)) (xs.filter fun x => !decide (x ∈ r)) fun x h =>
    List.mem_map.mpr ⟨_, m x, by rw [← (Bool.not_eq_true' _ |>.mp (List.mem_filter.mp h).2)]; rfl⟩
  rw [le] at hu
  rw [ri] at hv
  exact ⟨us ++ vs, (pu.append pv).trans p, _, hu, _, hv, List.map_append⟩

/-- Every pattern like this one is a pattern of the lists, in some order. -/
theorem of_among {cs : List (List Word)} (h₄ : rs.length = 4) (hy : ys.Perm xs) (h : among cs (pattern ys rs) = true) :
    ∃ c ∈ cs, Is xs rs c := by
  obtain ⟨c, hc, h⟩ := List.any_eq_true.mp h
  obtain ⟨s, hs, h⟩ := List.any_eq_true.mp h
  have ps : ∀ s ∈ orders [0, 1, 2, 3], rearranged s [0, 1, 2, 3] = true := by decide +kernel
  have p : rs.Perm (s.map fun j => rs.getD j []) := by
    have q := (rearranged_perm (ps s hs)).map fun j => rs.getD j []
    have all : [0, 1, 2, 3].map (fun j => rs.getD j []) = rs := match rs, h₄ with
      | [_, _, _, _], _ => rfl
    exact all ▸ q.symm
  have e : turned s (pattern ys rs) = pattern ys (s.map fun j => rs.getD j []) := by
    unfold turned pattern
    rw [List.map_map]
    refine List.map_congr_left fun x _ => ?_
    show s.map _ = (s.map _).map _
    rw [List.map_map]
    exact List.map_congr_left fun j _ => Orders.mask_bit rs x j
  obtain ⟨zs, q, e'⟩ := of_map (e ▸ rearranged_perm h)
  exact ⟨c, hc, zs, _, q.trans hy, p, e'⟩

/-- **What is known of four absent lists**, whatever the order of the fields. -/
theorem is_open (E : Extras ws xs rs) (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (h₄ : rs.length = 4) (ne : [] ∉ rs)
    (hy : ys.Perm xs) : open_ (pattern ys rs) = true := by
  have n := hy.nodup_iff.mpr hx
  have c : ∀ a ∈ rs, a.Nodup ∧ ∀ x ∈ a, x ∈ ys := fun a ha => ⟨(E.clean a ha).1, fun x hx => hy.mem_iff.mpr ((E.clean a ha).2 x hx)⟩
  rcases REP175.faces E hx h₇ all with ⟨_, F, A⟩ | ⟨_, p, _⟩
  · have f := (Rest.Lists.fits_iff n c).mpr (F.fields hy.symm)
    have a := (Rest.Lists.apart_iff n c).mpr (A.fields hy.symm)
    rw [h₄] at f a
    have o := Orders.fits_iff.mpr (Orders.necessary REP197A.known E hx h₇ h₄ (fun r hr e => ne (e ▸ hr)) hy)
    unfold open_
    rw [f, a, o]; rfl
  · exact (ne (p.mem_iff.mpr (.head _))).elim

/-- **The ten classes cover the corner**: a list of three fields, and at most one field in all lists. No premise about a pattern. -/
theorem covered (E : Extras ws xs rs) (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (h₄ : rs.length = 4) (ne : [] ∉ rs)
    (one : (xs.filter fun x => (Rest.left x rs).isEmpty).length ≤ 1) {r : List α} (hr : r ∈ rs) (h₃ : r.length = 3) :
    ∃ c ∈ corners, Is xs rs c := by
  have p := Extra.take_out hr
  have l : (rs.erase r).length = 3 := by have := p.length_eq; rw [h₄, List.length_cons] at this; omega
  match e : rs.erase r, l with
  | [a, b, d], _ =>
  rw [e] at p
  have E' := E.perm p
  obtain ⟨ys, hy, u, hu, v, hv, k⟩ := listed (a := a) (b := b) (d := d) hx h₇ (E.clean r hr).1 (E.clean r hr).2 h₃
  have o := is_open E' hx h₇ all (p.length_eq ▸ h₄) (fun h => ne (p.mem_iff.mpr h)) hy
  have w : few (pattern ys [r, a, b, d]) = true := by
    unfold few
    refine Nat.ble_eq.mpr (Nat.le_trans (Nat.le_of_eq ?_) one)
    unfold pattern
    rw [List.filter_map, List.length_map, (hy.filter _).length_eq]
    refine congrArg _ (List.filter_congr fun x _ => ?_)
    show (mask [r, a, b, d] x).all id = _
    rw [← Rest.Lists.left_empty]
    exact Bool.eq_iff_iff.mpr (by rw [List.isEmpty_iff_length_eq_zero, List.isEmpty_iff_length_eq_zero, (Rest.Lists.left_perm x p).length_eq])
  have t := k ▸ all_told u hu v hv
  unfold told at t
  rw [o, w] at t
  obtain ⟨c, hc, zs, qs, h₁, h₂, h⟩ := of_among (xs := xs) (p.length_eq ▸ h₄) hy t
  exact ⟨c, hc, zs, qs, h₁, p.trans h₂, h⟩

/-! ## Two classes that are excluded already -/

theorem not_twelve (E : Extras ws xs rs) (hx : xs.Nodup) (h₇ : xs.length = 7) (h₄ : rs.length = 4) (ne : [] ∉ rs) : ¬ Is xs rs twelve :=
  fun ⟨_, _, hy, p, e⟩ => REP202.no_table E hx h₇ h₄ (fun _ hr e => ne (e ▸ hr)) hy p (e.trans (by decide +kernel))

theorem shape_found : shaped (masksOf shapeB) = true := by decide +kernel

theorem not_shapeB (E : Extras ws xs rs) (hx : xs.Nodup) (h₇ : xs.length = 7) (ne : [] ∉ rs) : ¬ Is xs rs shapeB :=
  fun ⟨_, _, hy, p, e⟩ => Bool.noConfusion ((REP203.not_shaped (E.perm p) hx h₇ (fun h => ne (p.mem_iff.mpr h)) hy).symm.trans
    ((congrArg shaped e).trans shape_found))

/-! ## The split -/

/-- **The three cases of a table with four absent lists**: two fields or more are in all lists, or each list has four fields or more, or
the lists are those of one of the eight classes of the note. No premise. -/
theorem split (A : Absent ws xs rs) (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) :
    2 ≤ (xs.filter fun x => (Rest.left x rs).isEmpty).length ∨ (∀ r ∈ rs, 4 ≤ r.length) ∨ ∃ c ∈ eight, Is xs rs c := by
  have E := A.extras
  have ne : [] ∉ rs := fun h => A.none _ h E.empty
  by_cases two : 2 ≤ (xs.filter fun x => (Rest.left x rs).isEmpty).length
  · exact .inl two
  by_cases four : ∀ r ∈ rs, 4 ≤ r.length
  · exact .inr (.inl four)
  have ⟨r, hr, h⟩ : ∃ r ∈ rs, ¬ 4 ≤ r.length := Decidable.byContradiction fun no =>
    four fun r hr => Decidable.byContradiction fun h => no ⟨r, hr, h⟩
  have three : 3 ≤ r.length := by
    rcases REP175.faces E hx h₇ all with ⟨_, F, _⟩ | ⟨_, p, _⟩
    · exact F.long r hr
    · exact (ne (p.mem_iff.mpr (.head _))).elim
  obtain ⟨c, hc, h⟩ := covered E hx h₇ all A.four ne (by omega) hr (by omega)
  rcases List.mem_cons.mp hc with rfl | hc
  · exact (not_twelve E hx h₇ A.four ne h).elim
  rcases List.mem_cons.mp hc with rfl | hc
  · exact (not_shapeB E hx h₇ ne h).elim
  · exact .inr (.inr ⟨c, hc, h⟩)

/-- The fields with these numbers. -/
def named (ys : List α) (s : Word) : List α := s.filterMap (ys[·]?)

/-- Each class has four lists of different numbers below seven. -/
theorem corners_good : ∀ c ∈ corners, c.length = 4 ∧ ∀ s ∈ c, s.Nodup ∧ ∀ i ∈ s, i < 7 := by decide +kernel

theorem corners_say : ∀ c ∈ corners, ∀ j < 4, ∀ i < 7, i ∈ Orders.support (masksOf c) j ↔ i ∈ c.getD j [] := by decide +kernel

/-- **What a class says**: each list has just the fields with the numbers that the class gives it, in some order. -/
theorem Is.fields (h : Is xs rs c) (hc : c ∈ corners) (E : Extras ws xs rs) (hx : xs.Nodup) (h₇ : xs.length = 7) :
    ∃ ys rs', ys.Perm xs ∧ rs.Perm rs' ∧ ∀ j < 4, (rs'.getD j []).Perm (named ys (c.getD j [])) := by
  obtain ⟨ys, rs', hy, p, e⟩ := h
  refine ⟨ys, rs', hy, p, fun j hj => ?_⟩
  have l : ys.length = 7 := hy.length_eq.trans h₇
  have hs : c.getD j [] ∈ c := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ((corners_good c hc).1 ▸ hj)]
    exact List.getElem_mem _
  have hr : rs'.getD j [] ∈ rs' := by
    have l' : rs'.length = 4 := by
      have h := congrArg List.length (congrArg (·.getD 0 []) e)
      have b : ∀ c ∈ corners, ((masksOf c).getD 0 []).length = 4 := by decide +kernel
      have h : ((pattern ys rs').getD 0 []).length = 4 := h.trans (b c hc)
      unfold pattern at h
      rw [Orders.at_place rs' (by omega)] at h
      exact (List.length_map _).symm.trans h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (l' ▸ hj)]
    exact List.getElem_mem _
  have good := (corners_good c hc).2 _ hs
  have clean := E.clean _ (p.mem_iff.mpr hr)
  refine Extra.same_perm ?_ clean.1 fun x => ?_
  · refine List.pairwise_filterMap.mpr (List.Pairwise.imp_of_mem ?_ good.1)
    intro a b ha _ ab x hx' y hy' xy
    exact ab ((List.Nodup.getElem?_inj (by rw [l]; exact good.2 a ha) (hy.nodup_iff.mpr hx)).mp (by rw [hx', hy', xy]))
  · have say {i : Nat} (hi : i < 7) : i ∈ c.getD j [] ↔ ∃ h : i < ys.length, ys[i] ∈ rs'.getD j [] :=
      (corners_say c hc j hj i hi).symm.trans (e ▸ Orders.mem_support)
    constructor
    · intro m
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hy.mem_iff.mpr (clean.2 x m))
      exact List.mem_filterMap.mpr ⟨i, (say (l ▸ hi)).mpr ⟨hi, m⟩, List.getElem?_eq_getElem hi⟩
    · intro m
      obtain ⟨i, hi, h⟩ := List.mem_filterMap.mp m
      obtain ⟨hl, k⟩ := (say (good.2 i hi)).mp hi
      cases (List.getElem?_eq_getElem hl).symm.trans h
      exact k

/-- **What is left of a table with 1,961 tails for seven fields**, in the three cases. No premise. -/
theorem remains (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (L : Left ws xs) : ∃ rs, Absent ws xs rs ∧
    (2 ≤ (xs.filter fun x => (Rest.left x rs).isEmpty).length ∨ (∀ r ∈ rs, 4 ≤ r.length) ∨ ∃ c ∈ eight, Is xs rs c) :=
  have ⟨rs, A⟩ := REP186A.remains hx h₇ all L
  ⟨rs, A, split A hx h₇ all⟩

end

/-- **Three separate questions**: seven fields need at least 6,401 orders if and only if no table has two fields in all four absent lists,
none has only lists with four fields or more, and none has lists of the eight classes. -/
theorem exact {c : Ty} (h : (Leaf.all c).length = 7) : (∀ F : List (Order c), Decides F → 6401 ≤ F.length) ↔
    (∀ ws rs, Left ws (digits 7) → Absent ws (digits 7) rs → ((digits 7).filter fun x => (Rest.left x rs).isEmpty).length ≤ 1) ∧
    (∀ ws rs, Left ws (digits 7) → Absent ws (digits 7) rs → ∃ r ∈ rs, r.length ≤ 3) ∧
    ∀ c ∈ eight, ∀ ws rs, Left ws (digits 7) → Absent ws (digits 7) rs → ¬ Is (digits 7) rs c :=
  (REP169.exact h).trans ⟨fun no => ⟨fun ws _ L => (no ws L).elim, fun ws _ L => (no ws L).elim, fun _ _ ws _ L => (no ws L).elim⟩,
    fun ⟨two, short, no⟩ ws L => by
      obtain ⟨rs, A, k⟩ := remains (List.nodup_finRange 7) List.length_finRange List.mem_finRange L
      rcases k with k | k | ⟨c, hc, k⟩
      · exact absurd k (Nat.not_le_of_gt (Nat.lt_succ_of_le (two ws rs L A)))
      · obtain ⟨r, hr, l⟩ := short ws rs L A
        have := k r hr
        omega
      · exact no c hc ws rs L A k⟩

/-! ## Controls -/

/-- **None of the ten classes can be dropped** from `covered`: each one is open, has at most one common field and a list of three. -/
theorem all_open : ∀ c ∈ corners, open_ (masksOf c) = true ∧ few (masksOf c) = true ∧ c.any (fun s => Nat.beq s.length 3) = true := by
  decide +kernel

/-- The patterns of a class, one order of the fields for each. -/
def spread (c : List Word) : List (List (List Bool)) := ((orders [0, 1, 2, 3]).map fun s => turned s (masksOf c)).foldl
  (fun done ms => bif done.any (rearranged ms) then done else ms :: done) []

/-- **The note's numbers**: 102 patterns in ten classes, 90 without the twelve, and 84 without shape B. -/
theorem counted : corners.map (fun c => (spread c).length) = [12, 6, 4, 4, 4, 12, 12, 24, 12, 12] ∧
    (corners.map fun c => (spread c).length).sum = 102 ∧ ((corners.drop 1).map fun c => (spread c).length).sum = 90 ∧
    (eight.map fun c => (spread c).length).sum = 84 := by decide +kernel

/-- **No two of the ten classes are the same.** -/
theorem different : (List.range 10).all (fun i => (List.range i).all fun j =>
    !among [corners.getD i []] (masksOf (corners.getD j []))) = true := by decide +kernel

/-- **Each test is needed.** These patterns have a list of three fields and one common field, and each fails just one test: a list has only
two fields; a field is missing only from a list with three; two lists with the same three fields are all that lack a field; the last one
only breaks an order rule. -/
theorem each_used : ([
    [[0, 1, 2], [0, 1, 2, 3, 4, 5, 6], [0, 1], [0, 3, 4, 5, 6]],
    [[0, 1, 2], [0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 5, 6], [0, 3, 4, 5, 6]],
    [[0, 1, 2], [0, 1, 2, 3, 4, 5, 6], [0, 1, 2], [0, 3, 4, 5, 6]],
    [[0, 1, 2], [0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3], [0, 4, 5, 6]]].map fun c => let ms := masksOf c
      (few ms, [Rest.Lists.long 3 (rows 4 ms), Rest.Lists.one 4 (rows 4 ms) ms, Rest.Lists.apart (rows 4 ms) ms, fits rules ms])) =
    [(true, [false, true, true, true]), (true, [true, false, true, true]), (true, [true, true, false, true]),
      (true, [true, true, true, false])] := by decide +kernel

/-- **Two common fields aren't covered**: this pattern is open and has a list of three fields, and is in none of the ten classes. -/
theorem two_common : let ms := REP197.of [3, 3, 5, 6, 13, 15, 15]
    (few ms, open_ ms, among corners ms) = (false, true, false) := by decide +kernel

/-- **Equal lists, and lists that form a ring, are in the same class**: only the fields count, not their order. So a proof for a class has
to allow both. A ring of three fields does occur (`REP202.ring_occurs`). -/
theorem any_order : Is (List.range 7) [[4, 5, 6], [0, 1, 2, 3], [4, 5, 6], [4, 5, 6]] (eight.getD 1 []) ∧
    Is (List.range 7) [[4, 5, 6], [5, 6, 4], [3, 1, 0, 2], [6, 4, 5]] (eight.getD 1 []) :=
  ⟨⟨List.range 7, [[0, 1, 2, 3], [4, 5, 6], [4, 5, 6], [4, 5, 6]], .rfl, .swap .., by decide +kernel⟩,
    ⟨List.range 7, [[3, 1, 0, 2], [4, 5, 6], [5, 6, 4], [6, 4, 5]], .rfl,
      (List.Perm.cons _ (.swap ..)).trans (.swap ..), by decide +kernel⟩⟩

/-- **The old twelve** are in the corner, and only step REP202 excludes them: shape B's test doesn't. -/
theorem old_twelve : few (masksOf twelve) = true ∧ open_ (masksOf twelve) = true ∧ shaped (masksOf twelve) = false ∧
    eight.all (fun c => !shaped (masksOf c)) = true := by decide +kernel

end Cleap.Tests.REP213

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP213.part0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP213.part0
/-- info: 'Cleap.Tests.REP213.part2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP213.part2
/-- info: 'Cleap.Tests.REP213.part4' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP213.part4
/-- info: 'Cleap.Tests.REP213.part6' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP213.part6
/-- info: 'Cleap.Tests.REP213.part8' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP213.part8
/-- info: 'Cleap.Tests.REP213.part10' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP213.part10
/-- info: 'Cleap.Tests.REP213.part15' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP213.part15
/-- info: 'Cleap.Tests.REP213.part20' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP213.part20
/-- info: 'Cleap.Tests.REP213.part25' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP213.part25
/-- info: 'Cleap.Tests.REP213.part30' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP213.part30
/-- info: 'Cleap.Tests.REP213.part40' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP213.part40
/-- info: 'Cleap.Tests.REP213.part50' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP213.part50
/-- info: 'Cleap.Tests.REP213.part60' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP213.part60
/-- info: 'Cleap.Tests.REP213.part80' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP213.part80
/-- info: 'Cleap.Tests.REP213.part100' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP213.part100
/-- info: 'Cleap.Tests.REP213.cut' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP213.cut
/-- info: 'Cleap.Tests.REP213.join' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP213.join
/-- info: 'Cleap.Tests.REP213.all_parts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP213.all_parts
/-- info: 'Cleap.Tests.REP213.all_told' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP213.all_told
/-- info: 'Cleap.Tests.REP213.listed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP213.listed
/-- info: 'Cleap.Tests.REP213.of_among' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP213.of_among
/-- info: 'Cleap.Tests.REP213.is_open' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP213.is_open
/-- info: 'Cleap.Tests.REP213.covered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP213.covered
/-- info: 'Cleap.Tests.REP213.not_twelve' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP213.not_twelve
/-- info: 'Cleap.Tests.REP213.shape_found' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP213.shape_found
/-- info: 'Cleap.Tests.REP213.not_shapeB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP213.not_shapeB
/-- info: 'Cleap.Tests.REP213.split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP213.split
/-- info: 'Cleap.Tests.REP213.corners_good' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP213.corners_good
/-- info: 'Cleap.Tests.REP213.corners_say' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP213.corners_say
/-- info: 'Cleap.Tests.REP213.Is.fields' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP213.Is.fields
/-- info: 'Cleap.Tests.REP213.remains' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP213.remains
/-- info: 'Cleap.Tests.REP213.exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP213.exact
/-- info: 'Cleap.Tests.REP213.all_open' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP213.all_open
/-- info: 'Cleap.Tests.REP213.counted' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP213.counted
/-- info: 'Cleap.Tests.REP213.different' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP213.different
/-- info: 'Cleap.Tests.REP213.each_used' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP213.each_used
/-- info: 'Cleap.Tests.REP213.two_common' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP213.two_common
/-- info: 'Cleap.Tests.REP213.any_order' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP213.any_order
/-- info: 'Cleap.Tests.REP213.old_twelve' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP213.old_twelve
