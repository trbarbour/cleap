import Cleap.Tests.REP197AJoin
import Cleap.Tests.REP203Kinds

/-!
# Cleap.Tests.REP203Faces: three absent lists that no table for six fields lacks (step REP203)

doc/TASK-LEAN-AFTER-1635.md (#1702), "REP203"; results in doc/reports/REPORT-REP203.md.

* **`never`**: no table for six fields lacks just three lists of one of five `shapes`, whatever their orders are.
* `shaped`: whether a pattern of absent lists has a field that just three lists lack, and these have such a shape.
  **`not_shaped`**: no table for seven fields has such a pattern. **`remains`**: so one of `patterns` is left.
* **`ledger`**: of the 15 classes of step REP196, two fall by its star, five by these shapes, and eight are left
  here. The report says what is
  known of them.
* Controls. `one_less`: without one certificate, some choice of the lists is left. `other_lists`, `lost_step`: a certificate refutes
  neither other lists nor with a step less. **`possible`**: two other shapes have a table, and both occur in the classes that are left.
-/

namespace Cleap.Tests.REP203

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest Cleap.Trace.Obs.FieldsEnv.Rest.Lists
open Absent (Word)
open Three
open REP150 (words lacksAll lacksAll_iff)
open REP169 (Left)
open REP186A (Absent)
open REP196 (places lacking starry classes spread bits)

set_option Elab.async false
set_option maxRecDepth 100000

/-! ## Six fields -/

/-- **The five shapes**: how many fields each list has, each two share, and all three share. -/
def shapes : List (List Nat) :=
  [[3, 3, 3, 3, 2, 2, 2], [4, 3, 3, 2, 2, 3, 2], [4, 3, 3, 3, 3, 2, 2], [4, 4, 3, 4, 2, 2, 2], [4, 4, 4, 3, 3, 3, 2]]

theorem coveredA : (fine 3 kindsA && covered 3 3 3 [3, 3, 3, 3, 2, 2, 2] kindsA) = true := by decide +kernel
theorem coveredB : (fine 4 kindsB && covered 4 3 3 [4, 3, 3, 2, 2, 3, 2] kindsB) = true := by decide +kernel
theorem coveredC : (fine 4 kindsC && covered 4 3 3 [4, 3, 3, 3, 3, 2, 2] kindsC) = true := by decide +kernel
theorem coveredD : (fine 4 kindsD && covered 4 4 3 [4, 4, 3, 4, 2, 2, 2] kindsD) = true := by decide +kernel
theorem coveredE : (fine 4 kindsE && covered 4 4 4 [4, 4, 4, 3, 3, 3, 2] kindsE) = true := by decide +kernel

/-- **No table for six fields lacks just three lists of one of these shapes.** -/
theorem never : ∀ sh ∈ shapes, Never sh :=
  have go {a b c : Nat} {s : List Nat} {ks : List (Word × Word)} (ha : a < 6)
      (h : (fine a ks && covered a b c (a :: b :: c :: s) ks) = true) (no : ∀ k ∈ ks, Refuted a k.1 k.2) : Never (a :: b :: c :: s) :=
    never_of ha (Bool.and_eq_true_iff.mp h).1 (Bool.and_eq_true_iff.mp h).2 no
  List.forall_mem_cons.mpr ⟨go (by decide) coveredA refutedA, List.forall_mem_cons.mpr ⟨go (by decide) coveredB refutedB,
    List.forall_mem_cons.mpr ⟨go (by decide) coveredC refutedC, List.forall_mem_cons.mpr ⟨go (by decide) coveredD refutedD,
      List.forall_mem_singleton.mpr (go (by decide) coveredE refutedE)⟩⟩⟩⟩

/-! ## Seven fields -/

/-- Three numbers in all orders. -/
def triples : List Nat → List (Nat × Nat × Nat)
  | [i, j, k] => [(i, j, k), (i, k, j), (j, i, k), (j, k, i), (k, i, j), (k, j, i)]
  | _ => []

theorem triples_perm {L : List Nat} {t : Nat × Nat × Nat} (h : t ∈ triples L) : L.Perm [t.1, t.2.1, t.2.2] := by
  unfold triples at h
  split at h
  case h_2 => cases h
  rcases List.mem_cons.mp h with rfl | h
  · exact .refl _
  rcases List.mem_cons.mp h with rfl | h
  · exact .cons _ (.swap ..)
  rcases List.mem_cons.mp h with rfl | h
  · exact .swap ..
  rcases List.mem_cons.mp h with rfl | h
  · exact (List.Perm.swap ..).trans (.cons _ (.swap ..))
  rcases List.mem_cons.mp h with rfl | h
  · exact (List.Perm.cons _ (.swap ..)).trans (.swap ..)
  · obtain rfl := List.mem_singleton.mp h
    exact ((List.Perm.swap ..).trans (.cons _ (.swap ..))).trans (.swap ..)

/-- **Whether just three lists lack some field, and have one of the five shapes.** -/
def shaped (ms : List (List Bool)) : Bool := ms.any fun m => (triples (lacking m)).any fun t =>
  shapes.contains (shape (places ms t.1) (places ms t.2.1) (places ms t.2.2))

section
variable {α : Type} [DecidableEq α] {ws rs : List (List α)} {xs ys : List α}

/-- **No table for seven fields has such a pattern.** -/
theorem not_shaped (E : Extras ws xs rs) (hx : xs.Nodup) (h₇ : xs.length = 7) (ne : [] ∉ rs) (hy : ys.Perm xs) :
    shaped (pattern ys rs) = false := by
  cases k : shaped (pattern ys rs) with
  | false => rfl
  | true =>
  obtain ⟨m, hm, k⟩ := List.any_eq_true.mp k
  obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hm
  obtain ⟨⟨i, j, l⟩, ht, k⟩ := List.any_eq_true.mp k
  have e := triples_perm ht
  have k := List.contains_iff_mem.mp k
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
      unfold REP196.places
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
    exact ⟨fun h => ⟨hy.mem_iff.mpr ((E.clean _ mr).2 y h), h⟩, And.right⟩
  have inj : ∀ n ∈ List.range ys.length, ∀ k ∈ List.range ys.length, F n = F k → n = k := fun n hn k hk e =>
    (List.Nodup.getElem?_inj (List.mem_range.mp hn) ny).mp ((F_at (List.mem_range.mp hn)).trans (e ▸ (F_at (List.mem_range.mp hk)).symm))
  have small : ∀ i ∈ lacking (mask rs x), i < rs.length := fun i hi => by
    have := List.mem_range.mp (List.mem_filter.mp hi).1
    rwa [show (mask rs x).length = rs.length from List.length_map _] at this
  have low {i : Nat} : ∀ n ∈ places (pattern ys rs) i, n ∈ List.range ys.length := fun n hn => by
    have := (List.mem_filter.mp hn).1
    rwa [show (pattern ys rs).length = ys.length from List.length_map _] at this
  have hi := small i (e.mem_iff.mpr (.head _))
  have hj := small j (e.mem_iff.mpr (.tail _ (.head _)))
  have hl := small l (e.mem_iff.mpr (.tail _ (.tail _ (.head _))))
  have sh : shape (R i) (R j) (R l) = shape (places (pattern ys rs) i) (places (pattern ys rs) j) (places (pattern ys rs) l) :=
    (shape_perm (has hi) (has hj) (has hl)).trans (shape_map inj low low low)
  have p : (Rest.left x rs).Perm [R i, R j, R l] := lack ▸ e.map R
  have hx' : x ∈ xs := hy.mem_iff.mp hx'
  have S : Lacks (keep (without x xs) ws) (Rest.left x rs) (without x xs) :=
    Lacks.of_surplus (E.surplus.face hx (fun r hr => (E.clean r hr).2) x) (hx.sublist List.filter_sublist)
      (mem_keep.mpr ⟨E.empty, nofun⟩) (E.distinct.sublist List.filter_sublist) fun r hr hw =>
        E.absent r (Rest.mem_left.mp hr).1 (fun e => ne (e ▸ (Rest.mem_left.mp hr).1)) (mem_keep.mp hw).1
  have good {i : Nat} (h : R i ∈ [R i, R j, R l] ∨ R i ∈ Rest.left x rs) (m : R i ∈ Rest.left x rs) :
      (R i).Nodup ∧ ∀ y ∈ R i, y ∈ without x xs :=
    have c := E.clean _ (Rest.mem_left.mp m).1
    ⟨c.1, fun y hy => mem_without.mpr ⟨c.2 y hy, fun e => (Rest.mem_left.mp m).2 (e ▸ hy)⟩⟩
  have gi := good (i := i) (.inl (.head _)) (p.mem_iff.mpr (.head _))
  have gj := good (i := j) (.inl (.tail _ (.head _))) (p.mem_iff.mpr (.tail _ (.head _)))
  have gl := good (i := l) (.inl (.tail _ (.tail _ (.head _)))) (p.mem_iff.mpr (.tail _ (.tail _ (.head _))))
  exact (never _ k α _ (without x xs) _ _ _ (hx.sublist List.filter_sublist)
    (Nat.succ.inj ((without_length hx hx').trans h₇)) gi.1 gj.1 gl.1
    gi.2 gj.2 gl.2 (S.perm p) sh).elim

/-- **The patterns of step REP197A without these.** -/
noncomputable def patterns : List (List (List Bool)) := REP197A.patterns.filter fun ms => !shaped ms

/-- **What is left of a table with 1,961 tails for seven fields**: four absent lists, and their pattern is one of `patterns`. No premise. -/
theorem remains (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (L : Left ws xs) :
    ∃ rs, Absent ws xs rs ∧ ∃ ys : List α, ys.Perm xs ∧ pattern ys rs ∈ patterns := by
  obtain ⟨rs, A, ys, p, h⟩ := REP197A.remains hx h₇ all L
  refine ⟨rs, A, ys, p, List.mem_filter.mpr ⟨h, ?_⟩⟩
  rw [not_shaped A.extras hx h₇ (fun h => A.none _ h A.extras.empty) p]; rfl

/-- **An example**: no table has absent lists with the fields `0156`, `2356`, `456` and `456`, in any orders and with any names. -/
theorem example_class (E : Extras ws xs rs) (hx : xs.Nodup) (h₇ : xs.length = 7) (ne : [] ∉ rs) (hy : ys.Perm xs) :
    pattern ys rs ≠ REP197.of [1, 1, 2, 2, 12, 15, 15] := fun e =>
  absurd ((not_shaped E hx h₇ ne hy).symm.trans (congrArg shaped e)) (by decide +kernel)

end

/-! ## The ledger -/

/-- What excludes all patterns of a class: a star, one of the five shapes, or nothing here. -/
inductive Reason where
  | star | shape | nothing
deriving DecidableEq

/-- All patterns of a class have the same reason. -/
def reason (ls : List (List Nat)) : Option Reason :=
  (fun ps : List (List (List Bool)) => bif ps.all starry then some .star else bif ps.all shaped then some .shape else
    bif ps.any fun ms => starry ms || shaped ms then none else some .nothing) ((spread ls).map (List.map bits))

/-- **The 15 classes of step REP196, in its order**: the number of patterns, and the reason. The tenth and eleventh
have one field in all four
lists, the others two. -/
theorem ledger : classes.map (fun ls => ((spread ls).length, reason ls)) = [
    (1, some .star), (3, some .nothing), (12, some .shape), (12, some .shape), (6, some .shape), (4, some .star),
    (12, some .shape), (4, some .shape), (12, some .nothing), (3, some .nothing), (12, some .nothing),
    (6, some .nothing), (12, some .nothing), (12, some .nothing), (6, some .nothing)] := by decide +kernel

/-! ## Controls -/

/-- **Each of these certificates is needed**: without the first or the last one of the first shape, some choice of the lists is left. -/
theorem one_less : covered 3 3 3 [3, 3, 3, 3, 2, 2, 2] (kindsA.drop 1) = false ∧
    covered 3 3 3 [3, 3, 3, 3, 2, 2, 2] kindsA.dropLast = false := by decide +kernel

/-- **A certificate doesn't refute other lists**: here the second list is read in two other orders. -/
theorem other_lists : right 3 [([1, 0, 2], [0, 1, 3], cA102_013)] = true ∧ right 3 [([0, 1, 2], [0, 1, 3], cA102_013)] = false ∧
    right 3 [([2, 1, 0], [0, 1, 3], cA102_013)] = false := by decide +kernel

/-- **It needs all its steps.** -/
theorem lost_step : right 3 [([1, 0, 2], [0, 1, 3], cA102_013.map fun n => n / 2048)] = false := by decide +kernel

/-- **Two other shapes have a table**: three of the lists `01256, 01256, 3456, 3456` have the first one, and three of
`01256, 1256, 3456, 3456`
have the second. So these classes need their tight faces. -/
theorem possible : Lacks (words 0x4000a00080288005884a000004620450c4250000023102284a50004000a00220252800200050008c52800100008440840221280000118811431094000008c408a1294001000280088094a0008001400231408400428201020000211021410081000042540254005400050016001408510000800b000a042842020210010a0804080000844085040204000a10241024202420240058005021440002002c002810a108082110050002000420022302800100021006310231000001114318811880000088a08c408c40028001508440140008001080088c0a000400084018c408c4000004450c62046200000222c402a8028005000a1)
      [[0, 1, 2, 3], [1, 0, 3, 2], [0, 1, 4, 5]] (List.range 6) ∧
    Lacks (words 0x40001000528452818004080029422940c002280214a114a051000100000003188880008000000a1122800000009408940a00240005441544050012a008a20aa2020420028000005008021001400000010a8a000000025022502290000000c420c60c004a8022882a880810800a0000014020084005000000042a28000000094089408a40000003108318252000200188418c10420028000005008021001400000010a8210081008000042b2940040000400c6294a00880002006314a50044004a00318a4200052000200009084020402000010aca50010000100318a52802200008018c52940110012800c62c4250004004400401)
      [[0, 1, 2, 3, 4], [5, 1, 0], [0, 1, 5]] (List.range 6) :=
  ⟨lacksAll_iff (by decide +kernel), lacksAll_iff (by decide +kernel)⟩

/-- So `Never` is false for these shapes. -/
theorem not_never : ¬ Never [4, 4, 4, 4, 2, 2, 2] ∧ ¬ Never [5, 3, 3, 2, 2, 3, 2] :=
  ⟨fun h => h Nat _ (List.range 6) _ _ _ (Absent.range_nodup 6) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      possible.1 rfl,
    fun h => h Nat _ (List.range 6) _ _ _ (Absent.range_nodup 6) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      possible.2 rfl⟩

end Cleap.Tests.REP203

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Full.Any.refutes_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Full.Any.refutes_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Three.never_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Three.never_of
/-- info: 'Cleap.Tests.REP203.cut_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP203.cut_sound
/-- info: 'Cleap.Tests.REP203.never' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP203.never
/-- info: 'Cleap.Tests.REP203.not_shaped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP203.not_shaped
/-- info: 'Cleap.Tests.REP203.remains' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP203.remains
/-- info: 'Cleap.Tests.REP203.example_class' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP203.example_class
/-- info: 'Cleap.Tests.REP203.ledger' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP203.ledger
/-- info: 'Cleap.Tests.REP203.one_less' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP203.one_less
/-- info: 'Cleap.Tests.REP203.possible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP203.possible
/-- info: 'Cleap.Tests.REP203.not_never' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP203.not_never
/-- info: 'Cleap.Tests.REP203.other_lists' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP203.other_lists
/-- info: 'Cleap.Tests.REP203.lost_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP203.lost_step
