import Cleap.Bridge.REP214Repeats
import Cleap.Tests.REP203Faces

/-!
# Cleap.Tests.REP214Triples: three absent lists with the same three fields (step REP214)

doc/trace/REP214.md; results in doc/reports/REPORT-REP214.md.

* `seven`: three such lists have seven order types, if the lists can change places and all can be read backwards
  (`types`).
* **`not_by`**: no table for seven fields has a pattern with a field that just three lists lack, if `Never` holds for
  their shape. This is step REP203's `not_shaped` for any list of shapes. `thrice` is the shape of this step.
* **`abc`**: the classes A, B and C of `doc/NOTE-LEAN-1702-EIGHT.md` are out, and eight more (`others`, `all_four`).
  **`remains`**: what is left for seven fields.
* Controls: `three_fields`, `once`, `twice`, `four_twice` are tables that the theorems must allow, and `no_other` is one
  they exclude.
-/

namespace Cleap.Tests.REP214

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest Cleap.Trace.Obs.FieldsEnv.Rest.Lists
open Absent (Word)
open Three (shape Never turns perms shape_perm shape_map)
open FieldsEnv.REP214 (count_le reversed triple_two never_triple)
open REP169 (Left)
open REP186A (Absent)
open REP196 (places lacking spread bits)
open REP203 (triples triples_perm)

set_option maxRecDepth 100000

/-! ## Order types -/

/-- The second and the third list, if the first one is `0, 1, 2`. -/
def seven : List (Word × Word) :=
  [([0, 1, 2], [0, 1, 2]), ([0, 1, 2], [0, 2, 1]), ([0, 1, 2], [1, 2, 0]), ([0, 1, 2], [2, 1, 0]),
      ([0, 2, 1], [1, 0, 2]), ([0, 2, 1], [1, 2, 0]), ([1, 2, 0], [2, 0, 1])]

/-- **Each choice of two more orders is a turn of just one of the seven.** -/
theorem types : ((perms [0, 1, 2]).all fun q => (perms [0, 1, 2]).all fun r =>
    Nat.beq (seven.filter fun k => (turns 3 k).contains (q, r)).length 1) = true := by decide +kernel

/-! ## Seven fields -/

/-- Whether just three lists lack some field, and have one of these shapes. -/
def by_ (shs : List (List Nat)) (ms : List (List Bool)) : Bool := ms.any fun m => (triples (lacking m)).any fun t =>
  shs.contains (shape (places ms t.1) (places ms t.2.1) (places ms t.2.2))

section
variable {α : Type} [DecidableEq α] {ws rs : List (List α)} {xs ys : List α}

/-- **No table for seven fields has such a pattern**, if no table for six fields has such a shape. -/
theorem not_by {shs : List (List Nat)} (never : ∀ sh ∈ shs, Never sh) (E : Extras ws xs rs) (hx : xs.Nodup)
    (h₇ : xs.length = 7)
    (ne : [] ∉ rs) (hy : ys.Perm xs) : by_ shs (pattern ys rs) = false := by
  cases k : by_ shs (pattern ys rs) with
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
    (List.Nodup.getElem?_inj (List.mem_range.mp hn) ny).mp ((F_at (List.mem_range.mp hn)).trans
        (e ▸ (F_at (List.mem_range.mp hk)).symm))
  have small : ∀ i ∈ lacking (mask rs x), i < rs.length := fun i hi => by
    have := List.mem_range.mp (List.mem_filter.mp hi).1
    rwa [show (mask rs x).length = rs.length from List.length_map _] at this
  have low {i : Nat} : ∀ n ∈ places (pattern ys rs) i, n ∈ List.range ys.length := fun n hn => by
    have := (List.mem_filter.mp hn).1
    rwa [show (pattern ys rs).length = ys.length from List.length_map _] at this
  have hi := small i (e.mem_iff.mpr (.head _))
  have hj := small j (e.mem_iff.mpr (.tail _ (.head _)))
  have hl := small l (e.mem_iff.mpr (.tail _ (.tail _ (.head _))))
  have sh : shape (R i) (R j) (R l) = shape (places (pattern ys rs) i) (places (pattern ys rs) j)
      (places (pattern ys rs) l) :=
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

/-- Whether some field is lacking in just three lists, and these have the same three fields. -/
def thrice : List (List Bool) → Bool := by_ [[3, 3, 3, 3, 3, 3, 3]]

/-- **No table for seven fields has such a pattern.** -/
theorem not_thrice (E : Extras ws xs rs) (hx : xs.Nodup) (h₇ : xs.length = 7) (ne : [] ∉ rs) (hy : ys.Perm xs) :
    thrice (pattern ys rs) = false :=
  not_by (List.forall_mem_singleton.mpr never_triple) E hx h₇ ne hy

/-- Whether all lists have the same three fields, and there are three lists or more. -/
def alike (ms : List (List Bool)) : Bool := ms.all (fun m => (m.all id || m.all not) && Nat.blt 2 m.length) &&
  Nat.beq (ms.filter fun m => m.all id).length 3

/-- **No table for seven fields has such a pattern either.** No field is lacking in just three lists here. -/
theorem not_alike (E : Extras ws xs rs) (hx : xs.Nodup) (h₇ : xs.length = 7) (ne : [] ∉ rs) (hy : ys.Perm xs) :
    alike (pattern ys rs) = false := by
  cases k : alike (pattern ys rs) with
  | false => rfl
  | true =>
  obtain ⟨k, three⟩ := Bool.and_eq_true_iff.mp k
  have ny : ys.Nodup := hy.nodup_iff.mpr hx
  have k := fun y hy => Bool.and_eq_true_iff.mp (List.all_eq_true.mp k (mask rs y) (List.mem_map_of_mem hy))
  let t := ys.filter fun y => (mask rs y).all id
  have lt : t.length = 3 := by
    have := Nat.eq_of_beq_eq_true three
    unfold pattern at this
    rwa [List.filter_map, List.length_map] at this
  have in_ {y : α} {r : List α} (hr : r ∈ rs) : decide (y ∈ r) ∈ mask rs y := List.mem_map.mpr ⟨r, hr, rfl⟩
  have same : ∀ r ∈ rs, r.Perm t := fun r hr => Extra.same_perm (ny.sublist List.filter_sublist)
      (E.clean r hr).1 fun y => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hy' : y ∈ ys := hy.mem_iff.mpr ((E.clean r hr).2 y h)
      refine List.mem_filter.mpr ⟨hy', (Bool.or_eq_true_iff.mp (k y hy').1).elim id fun n => ?_⟩
      have := List.all_eq_true.mp n _ (in_ hr)
      rw [decide_eq_true h] at this; cases this
    · exact of_decide_eq_true (List.all_eq_true.mp (List.mem_filter.mp h).2 _ (in_ hr))
  -- a field that isn't in `t`
  obtain ⟨y, hy', out⟩ : ∃ y ∈ xs, y ∉ t := by
    cases e : xs.any fun y => !decide (y ∈ t) with
    | true =>
      obtain ⟨y, hy, e⟩ := List.any_eq_true.mp e
      exact ⟨y, hy, by rwa [Bool.not_eq_true', decide_eq_false_iff_not] at e⟩
    | false =>
      have := length_le_of_nodup hx fun y hy => Decidable.byContradiction fun n => by
        rw [List.any_eq_true.mpr ⟨y, hy, by rw [decide_eq_false n]; rfl⟩] at e; cases e
      omega
  have S : Lacks ws rs xs := Lacks.of_surplus E.surplus hx E.empty E.distinct fun r hr => E.absent r hr fun e => ne
      (e ▸ hr)
  have two := triple_two S E.clean hy' (fun g hg h => out ((same g hg).mem_iff.mp h)) (.refl _) lt same
  have many := Nat.blt_eq.mp (k y (hy.mem_iff.mpr hy')).2
  rw [show (mask rs y).length = rs.length from List.length_map _] at many
  omega

/-- **What is left of a table with 1,961 tails for seven fields**: one of step REP203's patterns without such lists. No
premise. -/
theorem remains (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (L : Left ws xs) :
    ∃ rs, Absent ws xs rs ∧ ∃ ys : List α, ys.Perm xs ∧
        pattern ys rs ∈ REP203.patterns.filter fun ms => !thrice ms && !alike ms := by
  obtain ⟨rs, A, ys, p, h⟩ := REP203.remains hx h₇ all L
  refine ⟨rs, A, ys, p, List.mem_filter.mpr ⟨h, ?_⟩⟩
  rw [not_thrice A.extras hx h₇ (fun h => A.none _ h A.extras.empty) p, not_alike A.extras hx h₇
      (fun h => A.none _ h A.extras.empty) p]; rfl

/-- **An example**: no table has absent lists with the fields `1236`, `456`, `456` and `456`, in any orders and with any
names. -/
theorem example_class (E : Extras ws xs rs) (hx : xs.Nodup) (h₇ : xs.length = 7) (ne : [] ∉ rs) (hy : ys.Perm xs) :
    pattern ys rs ≠ REP197.of [0, 1, 1, 1, 14, 14, 15] := fun e =>
  absurd ((not_thrice E hx h₇ ne hy).symm.trans (congrArg thrice e)) (by decide +kernel)

end

/-- The number of patterns of a class, if all have three such lists. -/
def size (l : List Nat) : Option Nat :=
  (fun ps : List (List (List Bool)) => bif ps.all thrice then some ps.length else none)
    ((spread [l, [4, 5, 6], [4, 5, 6], [4, 5, 6]]).map (List.map bits))

/-- **The classes A, B and C**: `1236`, `0123` and `01236`, each with `456` three times. All their four patterns are
out. -/
theorem abc : [[1, 2, 3, 6], [0, 1, 2, 3], [0, 1, 2, 3, 6]].map size = [some 4, some 4, some 4] := by decide +kernel

/-- Seven more classes with `456` three times. -/
theorem others : [[3, 4, 5, 6], [2, 3, 5, 6], [2, 3, 4, 5, 6], [1, 2, 3, 5, 6], [1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 5, 6],
    [0, 1, 2, 3, 4, 5, 6]].map size = List.replicate 7 (some 4) := by decide +kernel

/-- And the class where all four lists have the fields `456`. -/
theorem all_four : ((spread (List.replicate 4 [4, 5, 6])).map (List.map bits)).map alike = [true] := by decide +kernel

/-! ## Controls -/

/-- The digits of a number after the first one. -/
def word (n : Nat) : Word := (Nat.toDigits 10 n).tail.map fun c => c.toNat - 48

/-- **Whether this is a table for `k` fields that lacks just these lists**, by counting. -/
def table (ws gone : List Word) (k : Nat) : Bool :=
  decide ([] ∈ ws) && decide ws.Nodup && (ws.all fun v => decide v.Nodup && v.all (Nat.blt · k)) &&
      (gone.all fun g => !decide (g ∈ ws)) &&
    (List.range k).all fun m => (seqs (List.range k) k).all fun u => decide (m ∈ u) || Nat.beq (serving m u ws)
        (1 + serving m u gone)

theorem table_sound {ws gone : List Word} {k : Nat} (h : table ws gone k = true) : Lacks ws gone (List.range k) := by
  unfold table at h
  obtain ⟨h, quota⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, absent⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, clean⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨empty, distinct⟩ := Bool.and_eq_true_iff.mp h
  have clean := fun v hv => Bool.and_eq_true_iff.mp (List.all_eq_true.mp clean v hv)
  exact {
    empty := of_decide_eq_true empty
    distinct := of_decide_eq_true distinct
    nodup := fun v hv => of_decide_eq_true (clean v hv).1
    over := fun v hv x hx => List.mem_range.mpr (Nat.blt_eq.mp (List.all_eq_true.mp (clean v hv).2 x hx))
    absent := fun g hg hw => by
      have := List.all_eq_true.mp absent g hg
      rw [decide_eq_true hw] at this; cases this
    quota := fun m hm u hu hs => by
      have mem : u ∈ seqs (List.range k) k := mem_seqs_of hu (fun x hx => (hs x hx).1) (by
        have := length_le_of_nodup hu fun x hx => (hs x hx).1
        rwa [List.length_range] at this)
      have h := List.all_eq_true.mp (List.all_eq_true.mp quota m hm) u mem
      rw [decide_eq_false fun h => (hs m h).2 rfl, Bool.false_or] at h
      exact Nat.eq_of_beq_eq_true h }

/-- **Three fields aren't enough**: here a table lacks `012` twice and `210`. So the fourth field of `triple_two` is
needed. -/
theorem three_fields : Lacks ([1, 101, 102, 112, 1021, 1102, 1120, 1201].map word)
    [[0, 1, 2], [0, 1, 2], [2, 1, 0]] (List.range 3) := table_sound (by decide +kernel)

/-- One list with three fields can be absent, here for five fields. -/
theorem once : Lacks ([1, 101, 102, 103, 104, 112, 113, 114, 123, 124, 143, 1021, 1120, 1310, 1320, 1321, 1340, 1341,
    1342, 1410, 1420, 1421, 10132, 10142, 10314, 10324, 10413, 10423, 11023, 11024, 11304, 11324, 11403, 11423, 12031,
    12041, 12130, 12140, 12304, 12314, 12403, 12413, 13012, 14012, 14301, 14302, 14312, 101234, 102143, 103412, 104321,
    112043, 113402, 114320, 121034, 123401, 124310, 130241, 131042, 131240, 132014, 134210, 140231, 141032, 141230,
    142013].map word)
    [[0, 1, 2]] (List.range 5) := table_sound (by decide +kernel)

/-- 67 words for five fields. -/
def pairTable : List Word := [1, 101, 102, 103, 104, 121, 123, 124, 131, 134, 141, 1102, 1120, 1130, 1132, 1140, 1142,
    1143, 1201, 1320, 1420, 1430, 1432, 10123, 10124, 10134, 10321, 10324, 10412, 10431, 12043, 12103, 12104, 12134,
    12310, 12340, 12410, 12431, 13012, 13042, 13104, 13124, 13401, 13421, 14021, 14023, 14103, 14123, 101432, 102314,
    104213, 110243, 110342, 112304, 113240, 114203, 120341, 121430, 124013, 130241, 131402, 132014, 134120, 140312,
    141302, 142301, 143210].map word

/-- **Two can**, a list and its reverse. -/
theorem twice : Lacks pairTable
    [[0, 1, 2], [2, 1, 0]] (List.range 5) := table_sound (by decide +kernel)

/-- **A list with four fields can be absent twice**, as `count_le` allows. -/
theorem four_twice : Lacks ([1, 110, 120, 121, 130, 131, 132, 134, 140, 141, 142, 1012, 1013, 1014, 1023, 1024, 1043,
    1123, 1124, 1143, 1243, 10132, 10213, 10421, 11023, 11034, 11230, 11420, 12031, 12034, 12104, 12134, 12401, 13012,
    13041, 13042, 13140, 13142, 13210, 13240, 13241, 14031, 14032, 14102, 14130, 14132, 14230, 14231, 101234, 101423,
    102431, 103214, 103412, 110432, 112403, 113204, 113402, 120413, 121430, 123014, 123410, 131024, 134201, 140123,
    142103, 143021, 143120].map word)
    [[0, 1, 2, 3], [0, 1, 2, 3]] (List.range 5) := table_sound (by decide +kernel)

/-- The check says no with a list more, with another list, and with a word less. -/
theorem refused : (fun ws => table ws [[0, 1, 2], [2, 1, 0], [0, 1, 2]] 5 || table ws [[0, 1, 2], [0, 2, 1]] 5 ||
    table ws.dropLast [[0, 1, 2], [2, 1, 0]] 5) pairTable = false := by decide +kernel

/-- **No table lacks `012` with a list that isn't its reverse**, here `120`, a turn in a cycle. The number of fields is
free. -/
theorem no_other {ws : List Word} {k : Nat} (h₃ : 3 ≤ k) : ¬ Lacks ws [[0, 1, 2], [1, 2, 0]] (List.range k) := fun S =>
  have o : ∀ g ∈ [[0, 1, 2], [1, 2, 0]], g.Nodup ∧ ∀ z ∈ g, z ∈ List.range k := fun g hg => by
    have := (show ∀ g ∈ [[0, 1, 2], [1, 2, 0]], g.Nodup ∧ ∀ z ∈ g, z < 3 by decide) g hg
    exact ⟨this.1, fun z hz => List.mem_range.mpr (Nat.lt_of_lt_of_le (this.2 z hz) h₃)⟩
  absurd (reversed S o (.head _) (.tail _ (.head _)) (by decide) rfl ((List.Perm.swap 1 0 [2]).trans
      (.cons 1 (.swap 2 0 [])))) (by decide)

/-- And none lacks `012` twice, with four fields or more. -/
theorem not_again {ws : List Word} {k : Nat} (h₄ : 4 ≤ k) : ¬ Lacks ws [[0, 1, 2], [0, 1, 2]] (List.range k) := fun S =>
  absurd (count_le S (y := 3) (List.mem_range.mpr h₄) (by decide) (.head _) (by decide) fun z hz => by
    have := (show ∀ z ∈ [0, 1, 2], z < 3 by decide) z hz
    exact List.mem_range.mpr (by omega)) (by decide)

end Cleap.Tests.REP214

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.REP214.count_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.REP214.count_le
/-- info: 'Cleap.Trace.Obs.FieldsEnv.REP214.crowd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.REP214.crowd
/-- info: 'Cleap.Trace.Obs.FieldsEnv.REP214.reversed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.REP214.reversed
/-- info: 'Cleap.Trace.Obs.FieldsEnv.REP214.triple_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.REP214.triple_two
/-- info: 'Cleap.Trace.Obs.FieldsEnv.REP214.never_triple' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.REP214.never_triple
/-- info: 'Cleap.Tests.REP214.types' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP214.types
/-- info: 'Cleap.Tests.REP214.not_by' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP214.not_by
/-- info: 'Cleap.Tests.REP214.not_thrice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP214.not_thrice
/-- info: 'Cleap.Tests.REP214.remains' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP214.remains
/-- info: 'Cleap.Tests.REP214.example_class' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP214.example_class
/-- info: 'Cleap.Tests.REP214.abc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP214.abc
/-- info: 'Cleap.Tests.REP214.others' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP214.others
/-- info: 'Cleap.Tests.REP214.not_alike' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP214.not_alike
/-- info: 'Cleap.Tests.REP214.all_four' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP214.all_four
/-- info: 'Cleap.Tests.REP214.table_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP214.table_sound
/-- info: 'Cleap.Tests.REP214.three_fields' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP214.three_fields
/-- info: 'Cleap.Tests.REP214.once' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP214.once
/-- info: 'Cleap.Tests.REP214.twice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP214.twice
/-- info: 'Cleap.Tests.REP214.four_twice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP214.four_twice
/-- info: 'Cleap.Tests.REP214.refused' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP214.refused
/-- info: 'Cleap.Tests.REP214.no_other' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP214.no_other
/-- info: 'Cleap.Tests.REP214.not_again' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP214.not_again
