import Cleap.Bridge.REP215Named
import Cleap.Tests.REP214Triples
import Cleap.Tests.REP215SearchA
import Cleap.Tests.REP215SearchB

/-!
# Cleap.Tests.REP215Seven: two copies of a list inside a longer one (step REP215)

doc/TASK-LEAN-AFTER-1702.md (#1763), "REP215"; results in doc/reports/REPORT-REP215.md.

* **`never_inside`**: no table for six fields lacks just three lists with the fields `0123`, `123` and `123`.
* **`never_shared`**: and none with the fields `0123`, `345` and `345`, wherever the shared field `3` stands.
* `classD`: `0126`, `3456`, `456`, `456`, with 12 patterns (`twelve`). **`by_inside`** and **`by_shared`** each exclude it.
  **`agree`**: both say so of each of the 12 patterns. `more_inside`: the first test excludes five more classes.
* **`remains`**: what is left for seven fields, by steps REP203, REP214 and both tests here.
* Controls: `equal_lists` counts the classes in which two lists are the same word, `places_` those by the place of the shared
  field. `possible`: with five fields, four of the 42 orders have a table, so six fields are needed (`not_five`). `one_less`, `other_lists` and
  `lost_step`: the checks say no.
-/

namespace Cleap.Tests.REP215

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest Cleap.Trace.Obs.FieldsEnv.Rest.Lists
open FieldsEnv.REP215 (named clean never_named)
open Absent (Word pos)
open Three (shape Never Refuted)
open REP169 (Left)
open REP186A (Absent)
open REP196 (spread bits)
open REP203 (right)
open REP214 (by_ not_by thrice alike word table table_sound)

set_option Elab.async false
set_option maxRecDepth 100000

/-! ## Six fields -/

/-- The fields `0123`, `123` and `123`. -/
def inside : List Nat := [4, 3, 3, 3, 3, 3, 3]

/-- The fields `345`, `345` and `0123`. -/
def shared : List Nat := [3, 3, 4, 3, 1, 1, 1]

theorem namedA : (clean kindsA && named 4 3 3 3 3 [3, 3] kindsA) = true := by decide +kernel

theorem namedB : (clean kindsB && named 3 3 4 3 1 [1, 1] kindsB) = true := by decide +kernel

/-- **No table for six fields lacks just `0123` and two lists with the fields `123`**, in any orders. -/
theorem never_inside : Never inside :=
  never_named (by decide) (Bool.and_eq_true_iff.mp namedA).1 (Bool.and_eq_true_iff.mp namedA).2 refutedA

/-- **And none lacks just `0123` and two lists with the fields `345`**, in any orders. -/
theorem never_shared : Never shared :=
  never_named (by decide) (Bool.and_eq_true_iff.mp namedB).1 (Bool.and_eq_true_iff.mp namedB).2 refutedB

/-! ## Seven fields -/

/-- The fields of the four lists of class D. -/
def classD : List (List Nat) := [[0, 1, 2, 6], [3, 4, 5, 6], [4, 5, 6], [4, 5, 6]]

/-- The patterns of a class: each order of the four lists once. -/
def patternsOf (ls : List (List Nat)) : List (List (List Bool)) := (spread ls).map (List.map bits)

/-- **Class D has 12 patterns, and each test excludes each of them**: the two conclusions agree. -/
theorem agree : (patternsOf classD).map (fun ms => (by_ [inside] ms, by_ [shared] ms)) = List.replicate 12 (true, true) := by
  decide +kernel

section
variable {α : Type} [DecidableEq α] {ws rs : List (List α)} {xs ys : List α}

/-- **No table for seven fields has the pattern of class D**, from the face without the field `0`. -/
theorem by_inside (E : Extras ws xs rs) (hx : xs.Nodup) (h₇ : xs.length = 7) (ne : [] ∉ rs) (hy : ys.Perm xs) :
    pattern ys rs ∉ patternsOf classD := fun h => by
  have yes := congrArg Prod.fst (List.eq_of_mem_replicate (agree ▸ List.mem_map_of_mem h))
  rw [not_by (List.forall_mem_singleton.mpr never_inside) E hx h₇ ne hy] at yes
  cases yes

/-- **The same from the face without the field `3`**, and from none of the certificates for the other one. -/
theorem by_shared (E : Extras ws xs rs) (hx : xs.Nodup) (h₇ : xs.length = 7) (ne : [] ∉ rs) (hy : ys.Perm xs) :
    pattern ys rs ∉ patternsOf classD := fun h => by
  have yes := congrArg Prod.snd (List.eq_of_mem_replicate (agree ▸ List.mem_map_of_mem h))
  rw [not_by (List.forall_mem_singleton.mpr never_shared) E hx h₇ ne hy] at yes
  cases yes

/-- **What is left of a table with 1,961 tails for seven fields**: one of step REP214's patterns to which neither test applies.
No premise. -/
theorem remains (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (L : Left ws xs) :
    ∃ rs, Absent ws xs rs ∧ ∃ ys : List α, ys.Perm xs ∧
      pattern ys rs ∈ (REP203.patterns.filter fun ms => !thrice ms && !alike ms).filter fun ms => !by_ [inside, shared] ms := by
  obtain ⟨rs, A, ys, p, h⟩ := REP214.remains hx h₇ all L
  refine ⟨rs, A, ys, p, List.mem_filter.mpr ⟨h, ?_⟩⟩
  rw [not_by (List.forall_mem_cons.mpr ⟨never_inside, List.forall_mem_singleton.mpr never_shared⟩) A.extras hx h₇
    (fun h => A.none _ h A.extras.empty) p]; rfl

/-- **An example**: no table has absent lists with the fields `0126`, `3456`, `456` and `456`, in any orders and with any
names. -/
theorem example_class (E : Extras ws xs rs) (hx : xs.Nodup) (h₇ : xs.length = 7) (ne : [] ∉ rs) (hy : ys.Perm xs) :
    pattern ys rs ≠ REP197.of [1, 1, 1, 2, 14, 14, 15] := fun e =>
  absurd ((not_by (List.forall_mem_singleton.mpr never_inside) E hx h₇ ne hy).symm.trans (congrArg (by_ [inside]) e))
    (by decide +kernel)

end

/-- **The first test excludes five more classes**, with 12 patterns or 6 each: `3456`, `456`, `456`, and one of these lists. The
second test says nothing of them. -/
theorem more_inside : [[1, 2, 5, 6], [2, 4, 5, 6], [0, 1, 2, 5, 6], [1, 2, 4, 5, 6], [0, 1, 2, 4, 5, 6]].map (fun l =>
    (fun ps : List (List (List Bool)) => (ps.length, ps.all (by_ [inside]), ps.any (by_ [shared])))
      (patternsOf [l, [3, 4, 5, 6], [4, 5, 6], [4, 5, 6]])) =
    [(12, true, false), (6, true, false), (12, true, false), (12, true, false), (12, true, false)] := by decide +kernel

/-! ## Controls -/

/-- **Classes and equal lists**: 42 classes of orders for the first test, 12 of them with the same list twice. For the second test 24, and 6. -/
theorem equal_lists : (kindsA.length, (kindsA.filter fun k => decide (k.1 = k.2)).length) = (42, 12) ∧
    (kindsB.length, (kindsB.filter fun k => decide (k.1 = [0, 1, 2])).length) = (24, 6) := by decide +kernel

/-- **The place of the shared field** in the longer list, for the 24 classes: the first, second, third or last of its four fields. -/
theorem places_ : ((List.range 4).map fun i => (kindsB.filter fun k =>
    ((List.range 4).filter fun j => Nat.blt (k.2.getD j 9) 3) == [i]).length) = [10, 10, 2, 2] := by decide +kernel

/-- 68 words for five fields. -/
def small0 : List Word :=
  [1, 101, 103, 104, 113, 114, 120, 121, 123, 124, 143, 1012, 1102, 1210, 1302, 1310, 1312, 1340, 1341,
    1342, 1402, 1410, 1412, 10132, 10213, 10214, 10231, 10234, 10421, 10431, 10432, 11034, 11203, 11204,
    11230, 11234, 11420, 11430, 11432, 12401, 12403, 12431, 13014, 13201, 13204, 13214, 14013, 14213, 14230,
    101243, 103142, 103241, 104123, 113042, 113240, 114023, 120134, 121043, 123041, 123140, 124130, 131024,
    134021, 134120, 141032, 142031, 143012, 143210].map word

/-- 68 words for five fields. -/
def small1 : List Word :=
  [1, 110, 120, 121, 130, 131, 132, 134, 140, 141, 142, 1012, 1013, 1014, 1023, 1024, 1043, 1103, 1123,
    1124, 1143, 1243, 1301, 10231, 10312, 10341, 10342, 11042, 11230, 11302, 11340, 11342, 12013, 12041,
    12140, 12340, 12341, 13104, 13204, 13210, 13214, 14021, 14031, 14120, 14130, 14203, 14213, 14302, 14312,
    101234, 102143, 104123, 104321, 110324, 112043, 114023, 114320, 120314, 121304, 124103, 124301, 130142,
    130241, 131240, 134102, 134201, 140132, 142310].map word

/-- 68 words for five fields. -/
def small2 : List Word :=
  [1, 103, 104, 110, 112, 113, 114, 120, 123, 124, 143, 1021, 1023, 1301, 1302, 1320, 1321, 1340, 1341,
    1342, 1401, 1402, 1421, 10132, 10134, 10142, 10312, 10324, 10431, 10432, 11023, 11024, 11230, 11423,
    11430, 12013, 12041, 12134, 12140, 12304, 12310, 12403, 12431, 13104, 13124, 14103, 14120, 14132, 14230,
    101243, 102314, 103421, 104123, 112034, 113042, 113240, 114032, 121043, 123401, 124130, 130241, 131420,
    132014, 134102, 140213, 142031, 143012, 143210].map word

/-- 68 words for five fields. -/
def small3 : List Word :=
  [1, 101, 102, 103, 104, 114, 121, 124, 131, 132, 134, 1012, 1120, 1123, 1130, 1210, 1230, 1410, 1412,
    1413, 1420, 1423, 1430, 10132, 10134, 10213, 10234, 10421, 10431, 10432, 11023, 11024, 11402, 11403,
    11432, 12014, 12031, 12134, 12401, 12403, 12431, 13102, 13104, 13124, 13201, 13204, 13401, 13402, 13421,
    101243, 103142, 103241, 104123, 112034, 113042, 113240, 114230, 121043, 123041, 123140, 124130, 130214,
    134120, 140231, 141032, 142013, 143012, 143210].map word


/-- **With five fields, four of the 42 orders have a table.** In each the two shorter lists are each other's reverse. -/
theorem possible : Lacks small0 [[0, 1, 2, 3], [0, 2, 1], [1, 2, 0]] (List.range 5) ∧
    Lacks small1 [[0, 1, 2, 3], [0, 3, 1], [1, 3, 0]] (List.range 5) ∧
    Lacks small2 [[0, 1, 2, 3], [0, 3, 2], [2, 3, 0]] (List.range 5) ∧
    Lacks small3 [[0, 1, 2, 3], [1, 0, 2], [2, 0, 1]] (List.range 5) :=
  ⟨table_sound (by decide +kernel), table_sound (by decide +kernel), table_sound (by decide +kernel), table_sound (by decide +kernel)⟩

/-- These four orders are among the 42, as they are or turned. -/
theorem among_ : [([0, 2, 1], [1, 2, 0]), ([0, 3, 1], [1, 3, 0]), ([0, 3, 2], [2, 3, 0]), ([1, 0, 2], [2, 0, 1])].map (fun k =>
    (kindsA.filter fun l => (Three.turns 4 l).contains k).length) = [1, 1, 1, 1] := by decide +kernel

/-- **So `never_inside` is false for five fields.** -/
theorem not_five : ¬ ∀ ws : List Word, ∀ q r : Word, shape (List.range 4) q r = inside →
    ¬ Lacks ws [List.range 4, q, r] (List.range 5) := fun h => h _ _ _ (by decide) possible.1

/-- **Each of these certificates is needed**: without the first or the last one, some choice of the lists is left. -/
theorem one_less : named 4 3 3 3 3 [3, 3] (kindsA.drop 1) = false ∧ named 4 3 3 3 3 [3, 3] kindsA.dropLast = false := by decide +kernel

theorem one_lessB : named 3 3 4 3 1 [1, 1] (kindsB.drop 1) = false ∧ named 3 3 4 3 1 [1, 1] kindsB.dropLast = false := by
  decide +kernel

/-- **A certificate doesn't refute other lists**: here the second list, and then the third, is read in another order. -/
theorem other_lists : right 3 [([0, 2, 1], [0, 3, 4, 5], cB021_0345)] = true ∧
    right 3 [([2, 1, 0], [0, 3, 4, 5], cB021_0345)] = false ∧
    right 3 [([0, 1, 2], [0, 3, 4, 5], cB021_0345)] = false := by decide +kernel

/-- **It needs all its steps.** -/
theorem lost_step : right 3 [([0, 2, 1], [0, 3, 4, 5], cB021_0345.map fun n => n / 2048)] = false := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.REP215.crowded_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.REP215.crowded_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.REP215.named_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.REP215.named_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.REP215.never_named' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.REP215.never_named
/-- info: 'Cleap.Tests.REP215.refutedA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP215.refutedA
/-- info: 'Cleap.Tests.REP215.refutedB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP215.refutedB
/-- info: 'Cleap.Tests.REP215.namedA' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP215.namedA
/-- info: 'Cleap.Tests.REP215.namedB' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP215.namedB
/-- info: 'Cleap.Tests.REP215.never_inside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP215.never_inside
/-- info: 'Cleap.Tests.REP215.never_shared' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP215.never_shared
/-- info: 'Cleap.Tests.REP215.agree' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP215.agree
/-- info: 'Cleap.Tests.REP215.by_inside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP215.by_inside
/-- info: 'Cleap.Tests.REP215.by_shared' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP215.by_shared
/-- info: 'Cleap.Tests.REP215.remains' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP215.remains
/-- info: 'Cleap.Tests.REP215.example_class' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP215.example_class
/-- info: 'Cleap.Tests.REP215.more_inside' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP215.more_inside
/-- info: 'Cleap.Tests.REP215.equal_lists' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP215.equal_lists
/-- info: 'Cleap.Tests.REP215.places_' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP215.places_
/-- info: 'Cleap.Tests.REP215.possible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP215.possible
/-- info: 'Cleap.Tests.REP215.among_' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP215.among_
/-- info: 'Cleap.Tests.REP215.not_five' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP215.not_five
/-- info: 'Cleap.Tests.REP215.one_less' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP215.one_less
/-- info: 'Cleap.Tests.REP215.one_lessB' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP215.one_lessB
/-- info: 'Cleap.Tests.REP215.other_lists' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP215.other_lists
/-- info: 'Cleap.Tests.REP215.lost_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP215.lost_step

end Cleap.Tests.REP215
