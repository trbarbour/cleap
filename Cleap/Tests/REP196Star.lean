import Cleap.Bridge.REP185AStates
import Cleap.Tests.REP186AJoin
import Cleap.Tests.REP196Data

/-!
# Cleap.Tests.REP196Star: three absent lists with two common fields (step REP196)

doc/TASK-LEAN-AFTER-1570.md (#1635), "REP196"; results in doc/reports/REPORT-REP196.md.

* **`no_star`**: no table for six fields lacks just three lists with the fields `g, h, a`, and `g, h, b`, and `g, h, c`,
  in any orders. `covered`: the 216 choices of the orders turn into the 16 kinds of `REP196Data`.
* `starry`: whether a pattern of four lists has a field that just three lists lack, and these three are such a star.
  **`not_starry`**: no table for seven fields has such a pattern. **`remains`**: so one of `patterns` is left.
* `classes`, `hard`: the 117 patterns that the note's replay leaves with at most two fields in three lists or more.
  **`five`**: those without a field that just two lists lack are five, and just these five are starry.
* Controls. `five_fields`: with five fields there is such a table. `needs_kind`: without a certificate some orders are
  left. `other_stars`: other lists aren't a star. `choices`.
-/

namespace Cleap.Tests.REP196

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest Cleap.Trace.Obs.FieldsEnv.Rest.Lists
open Open.Learn (turn turn_inj)
open Open.Several.Bare (of_perm)
open Absent (Word pos pos_inj pos_list)
open Cleap.Tests.REP169 (Left)
open Cleap.Tests.REP186A (Absent)

attribute [-instance] Fin.instLinearOrderPackage

set_option Elab.async false
set_option maxRecDepth 100000

/-! ## Six fields -/

/-- The orders of the list with the fields 0, 1 and `x`. -/
def orders (x : Nat) : List Word := (seqs [0, 1, x] 3).filter fun w => Nat.beq w.length 3

/-- Exchanges of fields that keep the two common ones: they exchange these, or the three others, or both. -/
def swaps : List (List (Nat × Nat)) :=
  [[], [(2, 3)], [(2, 4)], [(3, 4)], [(2, 3), (3, 4)], [(3, 4), (2, 3)]].flatMap fun t => [t, (0, 1) :: t]

/-- Whether the three lists turn into one of the kinds. -/
def known (ks : List (List Word)) (gone : List Word) : Bool := swaps.any fun t => ks.any fun k =>
  (gone.map (List.map (turn t))).isPerm k || ((gone.map (List.map (turn t))).map List.reverse).isPerm k

/-- Whether all choices of the orders do. -/
def covered (ks : List (List Word)) : Bool :=
  (orders 2).all fun p => (orders 3).all fun q => (orders 4).all fun r => known ks [p, q, r]

theorem all_covered : covered kinds = true := by decide +kernel

theorem swaps_only : (swaps.all fun t => ((List.range 6).map (turn t)).isPerm (List.range 6)) = true :=
    by decide +kernel

theorem known_none {gone : List Word} (h : known kinds gone = true) (ws : List Word) : ¬ Lacks ws gone
    (List.range 6) := fun S => by
  obtain ⟨t, ht, h⟩ := List.any_eq_true.mp h
  obtain ⟨k, hk, h⟩ := List.any_eq_true.mp h
  have T := (S.map (f := turn t) fun _ _ => turn_inj).congr fun _ =>
    (of_perm (List.all_eq_true.mp swaps_only t ht)).mem_iff
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact none_kind k hk _ (T.perm (of_perm h))
  · exact none_kind k hk _ (T.mirror.perm (of_perm h))

section
variable {α : Type} [DecidableEq α] {ws rs : List (List α)} {xs ys p q r : List α} {g h a b c : α}

theorem pos_front {x : α} : ∀ {l : List α} (r : List α), x ∈ l → pos x (l ++ r) = pos x l
  | y :: l, r, h => by
    show (if x = y then 0 else pos x (l ++ r) + 1) = if x = y then 0 else pos x l + 1
    by_cases e : x = y
    · rw [ite_eq_left e, ite_eq_left e]
    · rw [ite_eq_right e, ite_eq_right e, pos_front r ((List.mem_cons.mp h).resolve_left e)]

/-- **No table for six fields lacks just three lists with three fields each, two of them common to all.** The type has
finitely many fields, those of `ys`. -/
theorem no_star (S : Lacks ws [p, q, r] xs) (hx : xs.Nodup) (h₆ : xs.length = 6) (all : ∀ x, x ∈ ys)
    (hd : [g, h, a, b, c].Nodup) (hs : ∀ x ∈ [g, h, a, b, c], x ∈ xs) (hp : p.Perm [g, h, a]) (hq : q.Perm [g, h, b])
    (hr : r.Perm [g, h, c]) : False := by
  -- the six fields, in the order of their names
  let l := [g, h, a, b, c] ++ xs.filter fun x => !decide (x ∈ [g, h, a, b, c])
  have no {x : α} (m : x ∈ xs.filter fun x => !decide (x ∈ [g, h, a, b, c])) : x ∈ xs ∧ x ∉ [g, h, a, b, c] := by
    have m := List.mem_filter.mp m
    exact ⟨m.1, by have m := m.2; rwa [Bool.not_eq_true', decide_eq_false_iff_not] at m⟩
  have hl : l.Nodup := List.nodup_append.mpr ⟨hd, hx.sublist List.filter_sublist, fun x m y m' e => (no m').2 (e ▸ m)⟩
  have ml : ∀ x, x ∈ l ↔ x ∈ xs := fun x => by
    refine ⟨fun m => (List.mem_append.mp m).elim (hs x) fun m => (no m).1, fun m => ?_⟩
    by_cases i : x ∈ [g, h, a, b, c]
    · exact List.mem_append_left _ i
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨m, by rw [decide_eq_false i]; rfl⟩)
  have len : l.length = 6 := h₆ ▸
    Nat.le_antisymm (length_le_of_nodup hl fun x m => (ml x).mp m) (length_le_of_nodup hx fun x m => (ml x).mpr m)
  let f := fun x => pos x (l ++ ys)
  have hf : ∀ x y, f x = f y → x = y := fun x y =>
    pos_inj (List.mem_append_right _ (all x)) (List.mem_append_right _ (all y))
  have names : l.map f = List.range 6 := by
    have e : l.map f = l.map (pos · l) := List.map_congr_left fun x m => pos_front ys m
    rw [e, ← len]
    exact ((List.map_congr_left fun x _ => (Nat.zero_add _).symm).trans (pos_list hl)).trans List.range_eq_range'.symm
  have T := (S.map hf).congr (ys := List.range 6) fun x => by
    rw [← names, List.mem_map, List.mem_map]
    exact exists_congr fun y => and_congr_left' (ml y).symm
  injection names with n₀ names
  injection names with n₁ names
  injection names with n₂ names
  injection names with n₃ names
  injection names with n₄ names
  have order {w : List α} {x : α} (hw : [g, h, x].Nodup) (e : w.Perm [g, h, x]) : w.map f ∈ orders (f x) := by
    have e : (w.map f).Perm [0, 1, f x] := by have := e.map f; rwa [List.map_cons, List.map_cons, n₀, n₁] at this
    have n : (w.map f).Nodup := by
      rw [e.nodup_iff, ← n₀, ← n₁]
      exact nodup_map (l := [g, h, x]) hw fun x _ y _ => hf x y
    exact List.mem_filter.mpr ⟨mem_seqs_of n (fun _ m => e.mem_iff.mp m) (Nat.le_of_eq e.length_eq),
        by rw [e.length_eq]; rfl⟩
  have k := List.all_eq_true.mp all_covered _ (n₂ ▸ order (hd.sublist (.cons_cons _
      (.cons_cons _ (.cons_cons _ (.cons _ (.cons _ .slnil)))))) hp)
  have k := List.all_eq_true.mp k _ (n₃ ▸ order (hd.sublist (.cons_cons _
      (.cons_cons _ (.cons _ (.cons_cons _ (.cons _ .slnil)))))) hq)
  exact known_none (List.all_eq_true.mp k _ (n₄ ▸ order (hd.sublist (.cons_cons _
      (.cons_cons _ (.cons _ (.cons _ (.cons_cons _ .slnil)))))) hr)) _ T

/-! ## Seven fields -/

/-- **A table for seven fields has no star**: no field such that just three of the lists lack it, and these have three
fields each, two of them common to all. -/
theorem no_face (E : Extras ws xs rs) (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (ne : [] ∉ rs) {x : α}
    (hl : (Rest.left x rs).Perm [p, q, r]) (hd : [g, h, a, b, c].Nodup) (hp : p.Perm [g, h, a]) (hq : q.Perm [g, h, b])
    (hr : r.Perm [g, h, c]) : False := by
  have hn := hx.sublist (List.filter_sublist (p := fun y => !decide (y = x)))
  have F : Lacks (keep (without x xs) ws) (Rest.left x rs) (without x xs) :=
    Lacks.of_surplus (E.surplus.face hx (fun r hr => (E.clean r hr).2) x) (hx.sublist List.filter_sublist)
      (mem_keep.mpr ⟨E.empty, nofun⟩) (E.distinct.sublist List.filter_sublist) fun r hr hw =>
        E.absent r (Rest.mem_left.mp hr).1 (fun e => ne (e ▸ (Rest.mem_left.mp hr).1)) (mem_keep.mp hw).1
  have out {w : List α} (hw : w ∈ [p, q, r]) : x ∉ w := (Rest.mem_left.mp (hl.mem_iff.mpr hw)).2
  have hp' : ∀ y ∈ [g, h, a], y ≠ x := fun y m e => out (.head _) (hp.mem_iff.mpr (e ▸ m))
  have hq' : ∀ y ∈ [g, h, b], y ≠ x := fun y m e => out (.tail _ (.head _)) (hq.mem_iff.mpr (e ▸ m))
  have hr' : ∀ y ∈ [g, h, c], y ≠ x := fun y m e => out (.tail _ (.tail _ (.head _))) (hr.mem_iff.mpr (e ▸ m))
  refine no_star (F.perm hl) (hx.sublist List.filter_sublist) (Nat.succ.inj
      ((without_length hx (all x)).trans h₇)) all hd ?_ hp hq hr
  intro y m
  refine mem_without.mpr ⟨all y, ?_⟩
  rcases List.mem_cons.mp m with rfl | m
  · exact hp' _ (.head _)
  rcases List.mem_cons.mp m with rfl | m
  · exact hp' _ (.tail _ (.head _))
  rcases List.mem_cons.mp m with rfl | m
  · exact hp' _ (.tail _ (.tail _ (.head _)))
  rcases List.mem_cons.mp m with rfl | m
  · exact hq' _ (.tail _ (.tail _ (.head _)))
  · exact List.mem_singleton.mp m ▸ hr' _ (.tail _ (.tail _ (.head _)))

/-! ## Patterns -/

/-- The places of the fields that the list with the number `i` has. -/
def places (ms : List (List Bool)) (i : Nat) : List Nat := (List.range ms.length).filter fun n =>
    (ms.getD n []).getD i false

/-- The numbers of the lists that lack a field with this mask. -/
def lacking (m : List Bool) : List Nat := (List.range m.length).filter fun i => !m.getD i false

/-- Whether these are three lists of three fields, two of them common to all and the others different. -/
def star : List (List Nat) → Bool
  | [A, B, C] => match A.filter fun x => B.contains x && C.contains x with
    | [g, h] => match A.erase g |>.erase h, B.erase g |>.erase h, C.erase g |>.erase h with
      | [a], [b], [c] => decide [g, h, a, b, c].Nodup && (A.isPerm [g, h, a] &&
            (B.isPerm [g, h, b] && C.isPerm [g, h, c]))
      | _, _, _ => false
    | _ => false
  | _ => false

/-- **Whether some field has a face with a star.** -/
def starry (ms : List (List Bool)) : Bool := ms.any fun m => star ((lacking m).map (places ms))

theorem star_sound {L : List (List Nat)} (k : star L = true) : ∃ A B C g h a b c, L = [A, B, C] ∧
    [g, h, a, b, c].Nodup ∧
    A.Perm [g, h, a] ∧ B.Perm [g, h, b] ∧ C.Perm [g, h, c] := by
  unfold star at k
  split at k
  case h_2 => cases k
  split at k
  case h_2 => cases k
  split at k
  case h_2 => cases k
  obtain ⟨k₀, k⟩ := Bool.and_eq_true_iff.mp k
  obtain ⟨k₁, k⟩ := Bool.and_eq_true_iff.mp k
  obtain ⟨k₂, k₃⟩ := Bool.and_eq_true_iff.mp k
  exact ⟨_, _, _, _, _, _, _, _, rfl, of_decide_eq_true k₀, of_perm k₁, of_perm k₂, of_perm k₃⟩

/-- **No table for seven fields has a starry pattern.** -/
theorem not_starry (E : Extras ws xs rs) (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (ne : [] ∉ rs)
    (hy : ys.Perm xs) : starry (pattern ys rs) = false := by
  cases k : starry (pattern ys rs) with
  | false => rfl
  | true =>
  obtain ⟨m, hm, k⟩ := List.any_eq_true.mp k
  obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hm
  have ny : ys.Nodup := hy.nodup_iff.mpr hx
  -- the field and the list with a number
  let F := fun n => ys.getD n x
  let R := fun i => rs.getD i []
  have F_at {n : Nat} (hn : n < ys.length) : ys[n]? = some (F n) := by
    show _ = some (ys.getD n x)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]; rfl
  have R_at {i : Nat} (hi : i < rs.length) : rs[i]? = some (R i) := by
    show _ = some (rs.getD i [])
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  have all_F : (List.range ys.length).map F = ys := by
    refine List.ext_getElem? fun n => ?_
    rw [List.getElem?_map]
    by_cases hn : n < ys.length
    · rw [List.getElem?_range hn, F_at hn]; rfl
    · rw [List.getElem?_eq_none (by rw [List.length_range]; omega), List.getElem?_eq_none (by omega)]; rfl
  have all_R : (List.range rs.length).map R = rs := by
    refine List.ext_getElem? fun n => ?_
    rw [List.getElem?_map]
    by_cases hn : n < rs.length
    · rw [List.getElem?_range hn, R_at hn]; rfl
    · rw [List.getElem?_eq_none (by rw [List.length_range]; omega), List.getElem?_eq_none (by omega)]; rfl
  have says {y : α} {i : Nat} (hi : i < rs.length) : (mask rs y).getD i false = decide (y ∈ R i) := by
    unfold mask
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, R_at hi]; rfl
  have lack : Rest.left x rs = (lacking (mask rs x)).map R := by
    unfold lacking Rest.left
    rw [show (mask rs x).length = rs.length from List.length_map _]
    conv => lhs; rw [← all_R]
    rw [List.filter_map]
    refine congrArg _ (List.filter_congr fun i hi => ?_)
    rw [says (List.mem_range.mp hi)]; rfl
  have has {i : Nat} (hi : i < rs.length) : (R i).Perm ((places (pattern ys rs) i).map F) := by
    have mr : R i ∈ rs := List.mem_of_getElem? (R_at hi)
    have e : (places (pattern ys rs) i).map F = ys.filter fun y => decide (y ∈ R i) := by
      unfold places
      rw [show (pattern ys rs).length = ys.length from List.length_map _]
      conv => rhs; rw [← all_F]
      rw [List.filter_map]
      refine congrArg _ (List.filter_congr fun n hn => ?_)
      show ((pattern ys rs).getD n []).getD i false = _
      rw [show (pattern ys rs).getD n [] = mask rs (F n) by
        unfold pattern
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, F_at (List.mem_range.mp hn)]; rfl, says hi]; rfl
    rw [e]
    refine Extra.same_perm (A := ys.filter fun y => decide (y ∈ R i)) (ny.sublist List.filter_sublist)
        (E.clean _ mr).1 fun y => ?_
    rw [List.mem_filter, decide_eq_true_iff]
    exact ⟨fun h => ⟨hy.mem_iff.mpr (all y), h⟩, And.right⟩
  have inj : ∀ n < ys.length, ∀ k < ys.length, F n = F k → n = k := fun n hn k hk e =>
    (List.Nodup.getElem?_inj hn ny).mp ((F_at hn).trans (e ▸ (F_at hk).symm))
  have small : ∀ i ∈ lacking (mask rs x), i < rs.length := fun i hi => by
    have := List.mem_range.mp (List.mem_filter.mp hi).1
    rwa [show (mask rs x).length = rs.length from List.length_map _] at this
  generalize lacking (mask rs x) = L at k lack small
  obtain ⟨A, B, C, g, h, a, b, c, o, hd, k₁, k₂, k₃⟩ := star_sound k
  obtain ⟨i₀, i₁, i₂, rfl⟩ : ∃ i₀ i₁ i₂, L = [i₀, i₁, i₂] := by
    have := congrArg List.length o
    rw [List.length_map] at this
    match L, this with
    | [i₀, i₁, i₂], _ => exact ⟨i₀, i₁, i₂, rfl⟩
  injection o with o₀ o
  injection o with o₁ o
  injection o with o₂ _
  have one {i : Nat} (hi : i ∈ [i₀, i₁, i₂]) {l : List Nat} (h : (places (pattern ys rs) i).Perm l) :
      (R i).Perm (l.map F) ∧ ∀ n ∈ l, n < ys.length := by
    refine ⟨(has (small i hi)).trans (h.map F), fun n hn => ?_⟩
    have := List.mem_range.mp (List.mem_filter.mp (h.mem_iff.mpr hn)).1
    rwa [show (pattern ys rs).length = ys.length from List.length_map _] at this
  have p₁ := one (.head _) (o₀ ▸ k₁)
  have p₂ := one (.tail _ (.head _)) (o₁ ▸ k₂)
  have p₃ := one (.tail _ (.tail _ (.head _))) (o₂ ▸ k₃)
  have low : ∀ n ∈ [g, h, a, b, c], n < ys.length := by
    have l₁ := List.forall_mem_cons.mp p₁.2
    have l₂ := List.forall_mem_cons.mp l₁.2
    exact List.forall_mem_cons.mpr ⟨l₁.1, List.forall_mem_cons.mpr ⟨l₂.1, List.forall_mem_cons.mpr
      ⟨l₂.2 _ (.head _), List.forall_mem_cons.mpr ⟨p₂.2 _ (.tail _ (.tail _ (.head _))),
        List.forall_mem_singleton.mpr (p₃.2 _ (.tail _ (.tail _ (.head _))))⟩⟩⟩⟩
  have e : Rest.left x rs = [R i₀, R i₁, R i₂] := lack
  refine (no_face E hx h₇ all ne (List.Perm.of_eq e) (g := F g) (h := F h) (a := F a) (b := F b)
      (c := F c) ?_ p₁.1 p₂.1 p₃.1).elim
  exact List.pairwise_map.mpr (hd.imp_of_mem fun ha hb ne e => ne (inj _ (low _ ha) _ (low _ hb) e))

/-- **The patterns of step REP186A without the starry ones.** -/
def patterns : List (List (List Bool)) := REP186A.patterns.filter fun ms => !starry ms

/-- **What is left of a table with 1,961 tails for seven fields**: four absent lists, and their pattern is one of
`patterns`. -/
theorem remains (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (L : Left ws xs) :
    ∃ rs, Absent ws xs rs ∧ ∃ ys : List α, ys.Perm xs ∧ pattern ys rs ∈ patterns := by
  obtain ⟨rs, A⟩ := REP186A.remains hx h₇ all L
  obtain ⟨ys, e, h⟩ := A.pattern
  refine ⟨rs, A, ys, e, List.mem_filter.mpr ⟨h, ?_⟩⟩
  rw [not_starry A.extras hx h₇ all (fun h => A.none _ h A.extras.empty) e]; rfl

end

/-- **How many patterns are left**: evaluated, and not a theorem, as in step REP186A. No theorem uses the number. -/
def countLeft : Nat := patterns.length

#guard countLeft = 16389

/-! ## The 117 patterns -/

/-- **The patterns that the note's replay leaves with at most two fields in three lists or more**, one of each class:
the fields of the four lists. This is input, and nothing here says that the others are impossible. -/
def classes : List (List (List Nat)) := [
  [[1, 5, 6], [2, 5, 6], [3, 5, 6], [4, 5, 6]],
  [[1, 2, 5, 6], [1, 2, 5, 6], [3, 4, 5, 6], [3, 4, 5, 6]],
  [[0, 1, 2, 5, 6], [3, 5, 6], [4, 5, 6], [4, 5, 6]],
  [[0, 1, 2, 5, 6], [3, 4, 5, 6], [3, 5, 6], [4, 5, 6]],
  [[0, 1, 5, 6], [2, 3, 5, 6], [4, 5, 6], [4, 5, 6]],
  [[0, 1, 5, 6], [2, 5, 6], [3, 5, 6], [4, 5, 6]],
  [[0, 1, 2, 5, 6], [2, 5, 6], [3, 4, 5, 6], [3, 4, 5, 6]],
  [[0, 1, 5, 6], [2, 3, 5, 6], [2, 4, 5, 6], [3, 4, 5, 6]],
  [[0, 1, 2, 5, 6], [1, 2, 5, 6], [3, 4, 5, 6], [3, 4, 5, 6]],
  [[0, 1, 2, 6], [0, 1, 2, 6], [3, 4, 5, 6], [3, 4, 5, 6]],
  [[0, 1, 2, 5, 6], [0, 1, 2, 6], [3, 4, 5, 6], [3, 4, 5, 6]],
  [[0, 1, 2, 5, 6], [0, 1, 2, 5, 6], [3, 4, 5, 6], [3, 4, 5, 6]],
  [[0, 1, 2, 5, 6], [0, 1, 3, 5, 6], [2, 3, 4, 5, 6], [4, 5, 6]],
  [[0, 1, 2, 5, 6], [0, 1, 5, 6], [2, 3, 4, 5, 6], [3, 4, 5, 6]],
  [[0, 1, 3, 5, 6], [0, 2, 4, 5, 6], [1, 2, 5, 6], [3, 4, 5, 6]]]

/-- All orders of the four lists, each pattern once. The masks are numbers, in their order. -/
def spread (ls : List (List Nat)) : List (List Nat) :=
  let masks (o : List Nat) := (List.range 7).map fun x => o.foldr (fun i n => 2 * n + bif
      (ls.getD i []).contains x then 1 else 0) 0
  let code (o : List Nat) := (List.range 16).flatMap fun n => List.replicate ((masks o).count n) n
  (((seqs (List.range 4) 4).filter fun o => Nat.beq o.length 4).map code).eraseDups

/-- The mask with a number. -/
def bits (n : Nat) : List Bool := (List.range 4).map n.testBit

/-- **The 117 patterns.** -/
def hard : List (List (List Bool)) := classes.flatMap fun ls => (spread ls).map (List.map bits)

/-- Whether just two lists lack some field. -/
def doubled (ms : List (List Bool)) : Bool := ms.any fun m => Nat.beq (lacking m).length 2

/-- **Of the 117 patterns just five have no field that just two lists lack, and just these five are starry.** They are
the first class and the sixth. -/
theorem five : hard.length = 117 ∧ (hard.filter fun ms => !doubled ms).length = 5 ∧
    (hard.all fun ms => !doubled ms == starry ms) = true ∧
    (classes.map fun ls => ((spread ls).map (List.map bits)).all starry) =
      [true, false, false, false, false, true, false, false, false, false, false, false, false, false, false] :=
          by decide +kernel

/-! ## Controls -/

/-- **With five fields there is a star**: a table with 68 tails. So the number of fields matters. -/
theorem five_fields : ∃ ws, Lacks ws [[1, 2, 0], [0, 1, 3], [0, 1, 4]] (List.range 5) :=
  ⟨_, REP150.lacksAll_iff
      (n := 0x1400040004000000000102008000000000004200800000000000408020000000000000000000000000000020004800000000040802000000010000080010000001000002000200000000000000000000002000000000a00000084000000090000004000000005000000020001000040000000000000000000000040000000180000040002000204000000100008010200000008000200020000000000000000000000010000000060000008001000081000000400000004200000021000100025)
    (by decide +kernel)⟩

/-- **The kinds are needed**: without the first or the last one, some choice of the orders is left. -/
theorem needs_kind : covered kinds.tail = false ∧ covered kinds.dropLast = false := by decide +kernel

/-- **What isn't a star**: two of the lists have the same fields, only one field is common, a list has four fields, or
there are two lists. -/
theorem other_stars : [[[5, 6, 1], [5, 6, 2], [5, 6, 2]], [[6, 1, 2], [6, 3, 4], [6, 0, 5]],
    [[5, 6, 1], [5, 6, 2], [5, 6, 3, 4]],
    [[5, 6, 1], [5, 6, 2]]].any star = false ∧ star [[5, 1, 6], [2, 5, 6], [6, 5, 3]] = true := by decide +kernel

/-- The orders of three lists: 216 choices. -/
theorem choices : ((orders 2).length, (orders 3).length, (orders 4).length, swaps.length, kinds.length) =
    (6, 6, 6, 12, 16) := by decide +kernel

end Cleap.Tests.REP196

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP196.none_kind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP196.none_kind
/-- info: 'Cleap.Tests.REP196.all_covered' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP196.all_covered
/-- info: 'Cleap.Tests.REP196.no_star' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP196.no_star
/-- info: 'Cleap.Tests.REP196.no_face' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP196.no_face
/-- info: 'Cleap.Tests.REP196.not_starry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP196.not_starry
/-- info: 'Cleap.Tests.REP196.remains' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP196.remains
/-- info: 'Cleap.Tests.REP196.five' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP196.five
/-- info: 'Cleap.Tests.REP196.five_fields' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP196.five_fields
/-- info: 'Cleap.Tests.REP196.needs_kind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP196.needs_kind
/-- info: 'Cleap.Tests.REP196.other_stars' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP196.other_stars
/-- info: 'Cleap.Tests.REP196.choices' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP196.choices
