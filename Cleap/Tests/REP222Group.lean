import Cleap.Tests.REP208Group
import Cleap.Tests.REP222LessonsC

/-!
# Cleap.Tests.REP222Group: thirteen classes with long lists and few common fields (step REP222)

doc/TASK-LEAN-AFTER-1702.md (#1763), "REP222"; results in doc/reports/REPORT-REP222.md. All four absent lists have four fields or more, and at
most one field is in all of them. Step REP208 excludes five such classes, and here are thirteen others.

* **`no_table`**: no table has one of these patterns, in any order of the fields and lists. No premise.
* **`remains`**, **`exact`**: what is left of a table with 1,961 tails is one of `patterns`, which are step REP208's without these classes.
* Controls: `counted`, `apart`, `different`, `without_lessons`, `two_lists`, `real_table`, `no_plan`, `no_empty_word`.
-/

namespace Cleap.Tests.REP222

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv
open Cleap.Trace.Obs.Coins.Any.Chain (Order Decides)
open Rest.Lists (mask pattern Extras)
open Cleap.Trace.Obs.FieldsEnv.Absent (Word)
open Open.Sets.Many (Plan Each)
open Orders (orders)
open REP169 (Left)
open REP186A (Absent)
open REP192 (wordOf)
open REP195 (rules)
open REP202 (facesFirst)
open REP208 (turned rearranged rearranged_perm of_map branch faces refuted_cons)

set_option Elab.async false
set_option maxRecDepth 100000

/-! ## The classes -/

/-- **A pattern of each class.** The first five have no field in all lists, and the others have one. -/
def group : List (List (List Bool)) := [
  REP197.of [0, 1, 7, 11, 13, 14, 14], REP197.of [0, 3, 3, 13, 13, 14, 14], REP197.of [1, 6, 6, 11, 11, 13, 13], REP197.of [1, 1, 7, 11, 14, 14, 14],
  REP197.of [3, 5, 11, 11, 13, 13, 14], REP197.of [1, 1, 6, 10, 13, 14, 15], REP197.of [3, 3, 7, 12, 12, 13, 15], REP197.of [3, 5, 7, 10, 12, 14, 15],
  REP197.of [1, 1, 7, 11, 14, 14, 15], REP197.of [1, 3, 7, 13, 14, 14, 15], REP197.of [1, 3, 13, 13, 14, 14, 15], REP197.of [1, 3, 13, 14, 14, 14, 15],
  REP197.of [1, 6, 7, 11, 13, 14, 15]]

/-- The lessons for a class. -/
def lessons : Nat → List Lesson
  | 0 => lessons0
  | 1 => lessons1
  | 2 => lessons2
  | 3 => lessons3
  | 4 => lessons4
  | 5 => lessons5
  | 6 => lessons6
  | 7 => lessons7
  | 8 => lessons8
  | 9 => lessons9
  | 10 => lessons10
  | 11 => lessons11
  | _ => lessons12

/-- The part of the search in which the first field has the name `a`. -/
noncomputable def part (i a : Nat) : Bool := (fun ms => match facesFirst ms with
  | m :: bag => branch (stop rules (lessons i)) ms m bag (List.range 7) ⟨[], [], []⟩ a (faces a)
  | [] => false) (group.getD i [])

/-! Each proof takes the kernel 2 to 17 s. -/

theorem part0_0 : part 0 0 = true := by decide +kernel
theorem part0_1 : part 0 1 = true := by decide +kernel
theorem part0_2 : part 0 2 = true := by decide +kernel
theorem part0_3 : part 0 3 = true := by decide +kernel
theorem part0_4 : part 0 4 = true := by decide +kernel
theorem part0_5 : part 0 5 = true := by decide +kernel
theorem part0_6 : part 0 6 = true := by decide +kernel

theorem part9_0 : part 9 0 = true := by decide +kernel
theorem part9_1 : part 9 1 = true := by decide +kernel
theorem part9_2 : part 9 2 = true := by decide +kernel
theorem part9_3 : part 9 3 = true := by decide +kernel
theorem part9_4 : part 9 4 = true := by decide +kernel
theorem part9_5 : part 9 5 = true := by decide +kernel
theorem part9_6 : part 9 6 = true := by decide +kernel

theorem part11_0 : part 11 0 = true := by decide +kernel
theorem part11_1 : part 11 1 = true := by decide +kernel
theorem part11_2 : part 11 2 = true := by decide +kernel
theorem part11_3 : part 11 3 = true := by decide +kernel
theorem part11_4 : part 11 4 = true := by decide +kernel
theorem part11_5 : part 11 5 = true := by decide +kernel
theorem part11_6 : part 11 6 = true := by decide +kernel

theorem part12_0 : part 12 0 = true := by decide +kernel
theorem part12_1 : part 12 1 = true := by decide +kernel
theorem part12_2 : part 12 2 = true := by decide +kernel
theorem part12_3 : part 12 3 = true := by decide +kernel
theorem part12_4 : part 12 4 = true := by decide +kernel
theorem part12_5 : part 12 5 = true := by decide +kernel
theorem part12_6 : part 12 6 = true := by decide +kernel

/-- No list has three fields, and there is a first field. -/
theorem long : ∀ i < 13, ((List.range 4).all fun j => Nat.ble 4 (REP197.size (group.getD i []) j)) = true ∧
    (facesFirst (group.getD i [])).isEmpty = false := by decide +kernel

theorem of_parts {i : Nat} (hi : i < 13) (h : ∀ a < 7, part i a = true) : excludes rules (lessons i) (group.getD i []) = true := by
  refine Bool.and_eq_true_iff.mpr ⟨(long i hi).1, ?_⟩
  unfold part at h
  cases e : facesFirst (group.getD i []) with
  | nil => have := (long i hi).2; rw [e] at this; cases this
  | cons m bag =>
    have h := fun a ha => h a (List.mem_range.mp ha)
    dsimp only at h
    rw [e] at h
    exact refuted_cons h

theorem whole1 : excludes rules lessons1 (group.getD 1 []) = true := by decide +kernel
theorem whole2 : excludes rules lessons2 (group.getD 2 []) = true := by decide +kernel
theorem whole3 : excludes rules lessons3 (group.getD 3 []) = true := by decide +kernel
theorem whole4 : excludes rules lessons4 (group.getD 4 []) = true := by decide +kernel
theorem whole5 : excludes rules lessons5 (group.getD 5 []) = true := by decide +kernel
theorem whole6 : excludes rules lessons6 (group.getD 6 []) = true := by decide +kernel
theorem whole7 : excludes rules lessons7 (group.getD 7 []) = true := by decide +kernel
theorem whole8 : excludes rules lessons8 (group.getD 8 []) = true := by decide +kernel
theorem whole10 : excludes rules lessons10 (group.getD 10 []) = true := by decide +kernel

/-- **The check refuses each class.** -/
theorem excluded : ∀ i < 13, excludes rules (lessons i) (group.getD i []) = true
  | 0, h => of_parts h fun
    | 0, _ => part0_0
    | 1, _ => part0_1
    | 2, _ => part0_2
    | 3, _ => part0_3
    | 4, _ => part0_4
    | 5, _ => part0_5
    | 6, _ => part0_6
  | 1, _ => whole1
  | 2, _ => whole2
  | 3, _ => whole3
  | 4, _ => whole4
  | 5, _ => whole5
  | 6, _ => whole6
  | 7, _ => whole7
  | 8, _ => whole8
  | 9, h => of_parts h fun
    | 0, _ => part9_0
    | 1, _ => part9_1
    | 2, _ => part9_2
    | 3, _ => part9_3
    | 4, _ => part9_4
    | 5, _ => part9_5
    | 6, _ => part9_6
  | 10, _ => whole10
  | 11, h => of_parts h fun
    | 0, _ => part11_0
    | 1, _ => part11_1
    | 2, _ => part11_2
    | 3, _ => part11_3
    | 4, _ => part11_4
    | 5, _ => part11_5
    | 6, _ => part11_6
  | 12, h => of_parts h fun
    | 0, _ => part12_0
    | 1, _ => part12_1
    | 2, _ => part12_2
    | 3, _ => part12_3
    | 4, _ => part12_4
    | 5, _ => part12_5
    | 6, _ => part12_6

theorem taught : ∀ i, ∀ l ∈ lessons i, l.Holds
  | 0 => taught0
  | 1 => taught1
  | 2 => taught2
  | 3 => taught3
  | 4 => taught4
  | 5 => taught5
  | 6 => taught6
  | 7 => taught7
  | 8 => taught8
  | 9 => taught9
  | 10 => taught10
  | 11 => taught11
  | _ + 12 => taught12

/-! ## In any order -/

/-- **Is it a pattern of the group**, in any order of its fields and lists? -/
def grouped (ms : List (List Bool)) : Bool := (orders [0, 1, 2, 3]).any fun s => group.any fun c => rearranged c (turned s ms)

section
variable {α : Type} [DecidableEq α] {ws rs : List (List α)} {xs ys : List α}

/-- **No table has four absent lists with a pattern of the group**, however its fields and lists are ordered. No premise. -/
theorem no_table (E : Extras ws xs rs) (hx : xs.Nodup) (h₇ : xs.length = 7) (h₄ : rs.length = 4) (ne : ∀ r ∈ rs, r ≠ [])
    (hy : ys.Perm xs) : grouped (pattern ys rs) ≠ true := fun h => by
  obtain ⟨s, hs, h⟩ := List.any_eq_true.mp h
  obtain ⟨c, hc, h⟩ := List.any_eq_true.mp h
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
  obtain ⟨i, hi, e''⟩ := List.getElem_of_mem hc
  refine excludes_sound REP197A.known (taught i) (REP197.perm_lists E p) hx h₇ (p.length_eq ▸ h₄) (fun r hr => ne r (p.mem_iff.mpr hr))
    (q.trans hy) ?_
  rw [show pattern zs _ = group.getD i [] from e'.trans (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, e'']; rfl)]
  exact excluded i hi

/-! ## What is left -/

/-- **The patterns that are left**: step REP208's without these classes. -/
noncomputable def patterns : List (List (List Bool)) := REP208.patterns.filter fun ms => !grouped ms

/-- **What is left of a table with 1,961 tails for seven fields**: four absent lists with one of these patterns. No premise. -/
theorem remains (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (L : Left ws xs) :
    ∃ rs, Absent ws xs rs ∧ ∃ ys : List α, ys.Perm xs ∧ pattern ys rs ∈ patterns := by
  obtain ⟨rs, A, ys, p, h⟩ := REP208.remains hx h₇ all L
  refine ⟨rs, A, ys, p, List.mem_filter.mpr ⟨h, ?_⟩⟩
  have ne : ∀ r ∈ rs, r ≠ [] := fun r hr e => A.none r hr (e ▸ A.extras.empty)
  rw [Bool.eq_false_iff.mpr (no_table A.extras hx h₇ A.four ne p)]; rfl

end

/-- **Exactly what is missing.** Seven fields need at least 6,401 orders if and only if no table has four absent lists with a pattern of
`patterns`. -/
theorem exact {c : Ty} (h : (Leaf.all c).length = 7) : (∀ F : List (Order c), Decides F → 6401 ≤ F.length) ↔
    ∀ ws rs, Left ws (digits 7) → Absent ws (digits 7) rs → ∀ ys : List (Fin 7), ys.Perm (digits 7) → pattern ys rs ∉ patterns :=
  (REP169.exact h).trans ⟨fun no ws _ L => (no ws L).elim, fun no ws L =>
    have ⟨rs, A, ys, p, m⟩ := remains (List.nodup_finRange 7) List.length_finRange List.mem_finRange L
    no ws rs L A ys p m⟩

/-! ## Controls -/

/-- **The classes have 148 patterns**, if the order of the fields doesn't count: so many orders of the lists are different. -/
theorem counted : (group.map fun c => (((orders [0, 1, 2, 3]).map fun s => turned s c).foldl (fun done ms =>
    bif done.any (rearranged ms) then done else ms :: done) []).length) = [4, 6, 12, 12, 12, 12, 12, 6, 12, 24, 12, 12, 12] := by decide +kernel

/-- **All are new**: none is in step REP208's group. -/
theorem apart : group.all (fun c => !REP208.grouped c) = true := by decide +kernel

/-- **No two are the same class.** -/
theorem different : ((List.range 13).all fun i => (List.range i).all fun j =>
    !(orders [0, 1, 2, 3]).any fun s => rearranged (group.getD j []) (turned s (group.getD i []))) = true := by decide +kernel

/-- **Without the lessons** known faces that agree, and the order rules, leave the first class, the fourth and the ninth. -/
theorem without_lessons : ∀ i ∈ [0, 3, 8], excludes rules [] (group.getD i []) = false := by decide +kernel

/-- **Step REP208's check can't exclude these three**: two lists alone lack no field of them. All their lessons are about three lists or four. -/
theorem two_lists : ∀ i ∈ [0, 3, 8], ((group.getD i []).map fun m => (m.filter (!·)).length).contains 2 = false ∧
    (lessons i).all (fun l => Nat.ble 3 l.sides.length) = true := by decide +kernel

/-- **A table for six fields that lacks three lists**, as the numbers of its 329 words. A solver found it. -/
def realNumbers : List Nat := [
  0, 2, 8, 10, 12, 15, 26, 28, 31, 66, 67, 74, 76, 79, 81, 85, 94, 128, 130, 132, 139, 141, 144, 146, 155, 157, 160, 162, 193, 195, 197, 199, 204,
  206, 209, 211, 220, 222, 225, 227, 237, 241, 243, 253, 258, 260, 262, 264, 269, 271, 274, 276, 285, 287, 290, 292, 302, 306, 308, 331, 333, 339,
  346, 355, 389, 391, 393, 400, 402, 405, 407, 411, 420, 454, 456, 458, 465, 467, 470, 472, 481, 483, 486, 488, 519, 521, 523, 525, 530, 532, 535,
  537, 546, 548, 551, 553, 563, 567, 569, 579, 584, 586, 588, 590, 595, 597, 600, 602, 611, 613, 616, 618, 628, 632, 634, 656, 665, 669, 678, 680,
  683, 718, 720, 725, 727, 729, 732, 743, 745, 748, 783, 784, 791, 793, 796, 798, 807, 809, 812, 814, 845, 847, 849, 851, 856, 858, 861, 863, 872,
  874, 877, 879, 889, 893, 895, 905, 910, 912, 914, 916, 921, 923, 926, 928, 937, 939, 942, 944, 949, 958, 962, 982, 991, 995, 1004, 1006, 1009,
  1044, 1046, 1051, 1053, 1055, 1058, 1069, 1071, 1074, 1109, 1111, 1113, 1115, 1121, 1125, 1127, 1137, 1141, 1166, 1172, 1175, 1177, 1182, 1184,
  1187, 1189, 1198, 1200, 1203, 1205, 1215, 1219, 1221, 1231, 1236, 1238, 1240, 1242, 1247, 1249, 1252, 1254, 1263, 1265, 1268, 1270, 1275, 1284,
  1288, 1319, 1321, 1325, 1332, 1338, 1341, 1354, 1372, 1376, 1381, 1387, 1390, 1397, 1403, 1406, 1419, 1437, 1440, 1449, 1451, 1453, 1465, 1467,
  1471, 1484, 1502, 1505, 1514, 1516, 1518, 1530, 1532, 1534, 1542, 1546, 1548, 1566, 1568, 1572, 1573, 1574, 1578, 1586, 1589, 1590, 1594, 1604,
  1609, 1610, 1623, 1628, 1645, 1647, 1651, 1658, 1664, 1667, 1680, 1698, 1702, 1707, 1713, 1716, 1723, 1729, 1732, 1745, 1763, 1766, 1775, 1777,
  1779, 1791, 1793, 1802, 1808, 1828, 1831, 1840, 1842, 1844, 1856, 1858, 1860, 1868, 1872, 1874, 1893, 1896, 1905, 1907, 1909, 1911, 1921, 1923,
  1925, 1927, 1933, 1937, 1939, 1941, 1946, 1951]

/-- What five faces say of it, and its lists. This lesson comes up in the search for the twelfth class, and another lesson applies there. -/
def realLesson : Lesson := ⟨[
  (0, 0x3188118800880020042a08c4004400100215821500220008010ac10ac00a800400856085600560005),
  (1, 0x3188118800880020042a08c4004400100215821500220008010ac10ac00a800400856085600560005),
  (2, 0x3188118800280080042a08c40014004002158215000a0020010ac10ac00ac00000856085600540025),
  (4, 0x210a010884088400442b0094084408082215021104220404410a81088048804420854084402441085),
  (5, 0x2108810884088401042a0094084408088215021104220404410a81088048804420854084402441085)],
  [⟨[0, 1, 2, 4, 5], false⟩, ⟨[0, 1, 2, 4, 5], false⟩, ⟨[3, 2, 5, 0, 1], true⟩]⟩

/-- The three lists. -/
def realGone : List Word := [[4, 5, 2, 0, 1], [4, 5, 1, 0, 2], [3, 2, 5, 0, 1]]

theorem real_sound : REP208.sound (realNumbers.map wordOf) realGone = true := by decide +kernel

theorem real_rest : (decide ([] ∈ realNumbers.map wordOf) && (realGone.all (fun g => !decide (g ∈ realNumbers.map wordOf)) &&
    (realLesson.words.all (fun n => decide (n ∈ realNumbers)) &&
      (List.zipWith (fun g (s : REP208.Side) => decide (g ∈ s.lists)) realGone realLesson.sides).all id))) = true := by decide +kernel

/-- **This is a table**: it lacks just these three lists. -/
theorem real_table : Lacks (realNumbers.map wordOf) realGone (List.range 6) := by
  obtain ⟨n, h⟩ := Bool.and_eq_true_iff.mp real_sound
  obtain ⟨c, h⟩ := Bool.and_eq_true_iff.mp h
  have c := fun w hw => REP208.clean_iff (List.all_eq_true.mp c w hw)
  obtain ⟨e, r⟩ := Bool.and_eq_true_iff.mp real_rest
  refine Lacks.of_surplus ⟨fun w hw => (c w hw).1, fun w hw x hx => List.mem_range.mpr ((c w hw).2 x hx), fun m hm =>
    rearranged_perm (List.all_eq_true.mp h m hm)⟩ (Absent.range_nodup 6) (of_decide_eq_true e) (of_decide_eq_true n) fun g hg => ?_
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp r).1 g hg
  exact of_decide_eq_false (Bool.not_eq_true' _ |>.mp h)

/-- **No plan refutes its lesson.** -/
theorem no_plan (t : Plan) : realLesson.ends t = false := Bool.eq_false_iff.mpr fun h => by
  obtain ⟨_, r⟩ := Bool.and_eq_true_iff.mp real_rest
  obtain ⟨_, r⟩ := Bool.and_eq_true_iff.mp r
  obtain ⟨k, r⟩ := Bool.and_eq_true_iff.mp r
  obtain ⟨a, r⟩ := Bool.and_eq_true_iff.mp r
  obtain ⟨b, r⟩ := Bool.and_eq_true_iff.mp r
  obtain ⟨d, _⟩ := Bool.and_eq_true_iff.mp r
  exact (Lesson.ends_sound h).2 _ realGone (show _ ∧ _ ∧ _ ∧ True from ⟨of_decide_eq_true a, of_decide_eq_true b, of_decide_eq_true d, trivial⟩) real_table fun n hn =>
    List.mem_map_of_mem (of_decide_eq_true (List.all_eq_true.mp k n hn))

/-- **The empty word isn't needed here**: bit 0 of each number stands for it, and the plan of the first lesson does without. -/
theorem no_empty_word : (lesson0.given.all fun g => g.2.testBit 0) = true ∧
    Lesson.ends ⟨lesson0.given.map fun g => (g.1, g.2 - 1), lesson0.sides⟩ plan0 = true := by decide +kernel

end Cleap.Tests.REP222

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.tally_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.tally_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.tally_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.tally_zero
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.xor_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.xor_bit
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.reached_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.reached_bit
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.past_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.past_bit
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.Above.full' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.Above.full
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.Above.over' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.Above.over
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.Below.less' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.Below.less
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.free' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.free
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.not_past' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.not_past
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.step_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.step_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.walk_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.walk_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.From.cut' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.From.cut
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.load_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.load_le
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.le_load' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.le_load
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.sure_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.sure_bit
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.ends_state' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.ends_state
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.sets_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.sets_eq
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.Each.from' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.Each.from
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.Each.mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.Each.mem
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.starts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.starts
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.refutes_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many.refutes_sound
/-- info: 'Cleap.Tests.REP222.Lesson.ends_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.Lesson.ends_sound
/-- info: 'Cleap.Tests.REP222.match_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.match_sound
/-- info: 'Cleap.Tests.REP222.hopeless_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.hopeless_sound
/-- info: 'Cleap.Tests.REP222.excludes_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.excludes_sound
/-- info: 'Cleap.Tests.REP222.part0_0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.part0_0
/-- info: 'Cleap.Tests.REP222.part0_1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.part0_1
/-- info: 'Cleap.Tests.REP222.part0_2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.part0_2
/-- info: 'Cleap.Tests.REP222.part0_3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.part0_3
/-- info: 'Cleap.Tests.REP222.part0_4' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.part0_4
/-- info: 'Cleap.Tests.REP222.part0_5' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.part0_5
/-- info: 'Cleap.Tests.REP222.part0_6' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.part0_6
/-- info: 'Cleap.Tests.REP222.part9_0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.part9_0
/-- info: 'Cleap.Tests.REP222.part9_1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.part9_1
/-- info: 'Cleap.Tests.REP222.part9_2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.part9_2
/-- info: 'Cleap.Tests.REP222.part9_3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.part9_3
/-- info: 'Cleap.Tests.REP222.part9_4' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.part9_4
/-- info: 'Cleap.Tests.REP222.part9_5' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.part9_5
/-- info: 'Cleap.Tests.REP222.part9_6' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.part9_6
/-- info: 'Cleap.Tests.REP222.part11_0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.part11_0
/-- info: 'Cleap.Tests.REP222.part11_1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.part11_1
/-- info: 'Cleap.Tests.REP222.part11_2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.part11_2
/-- info: 'Cleap.Tests.REP222.part11_3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.part11_3
/-- info: 'Cleap.Tests.REP222.part11_4' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.part11_4
/-- info: 'Cleap.Tests.REP222.part11_5' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.part11_5
/-- info: 'Cleap.Tests.REP222.part11_6' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.part11_6
/-- info: 'Cleap.Tests.REP222.part12_0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.part12_0
/-- info: 'Cleap.Tests.REP222.part12_1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.part12_1
/-- info: 'Cleap.Tests.REP222.part12_2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.part12_2
/-- info: 'Cleap.Tests.REP222.part12_3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.part12_3
/-- info: 'Cleap.Tests.REP222.part12_4' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.part12_4
/-- info: 'Cleap.Tests.REP222.part12_5' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.part12_5
/-- info: 'Cleap.Tests.REP222.part12_6' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.part12_6
/-- info: 'Cleap.Tests.REP222.long' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.long
/-- info: 'Cleap.Tests.REP222.of_parts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.of_parts
/-- info: 'Cleap.Tests.REP222.whole1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.whole1
/-- info: 'Cleap.Tests.REP222.whole2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.whole2
/-- info: 'Cleap.Tests.REP222.whole3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.whole3
/-- info: 'Cleap.Tests.REP222.whole4' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.whole4
/-- info: 'Cleap.Tests.REP222.whole5' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.whole5
/-- info: 'Cleap.Tests.REP222.whole6' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.whole6
/-- info: 'Cleap.Tests.REP222.whole7' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.whole7
/-- info: 'Cleap.Tests.REP222.whole8' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.whole8
/-- info: 'Cleap.Tests.REP222.whole10' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.whole10
/-- info: 'Cleap.Tests.REP222.excluded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.excluded
/-- info: 'Cleap.Tests.REP222.taught' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.taught
/-- info: 'Cleap.Tests.REP222.no_table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.no_table
/-- info: 'Cleap.Tests.REP222.remains' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.remains
/-- info: 'Cleap.Tests.REP222.exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.exact
/-- info: 'Cleap.Tests.REP222.counted' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.counted
/-- info: 'Cleap.Tests.REP222.apart' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.apart
/-- info: 'Cleap.Tests.REP222.different' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.different
/-- info: 'Cleap.Tests.REP222.without_lessons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.without_lessons
/-- info: 'Cleap.Tests.REP222.two_lists' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.two_lists
/-- info: 'Cleap.Tests.REP222.real_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.real_sound
/-- info: 'Cleap.Tests.REP222.real_rest' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.real_rest
/-- info: 'Cleap.Tests.REP222.real_table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.real_table
/-- info: 'Cleap.Tests.REP222.no_plan' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.no_plan
/-- info: 'Cleap.Tests.REP222.no_empty_word' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.no_empty_word
/-- info: 'Cleap.Tests.REP222.holds0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds0
/-- info: 'Cleap.Tests.REP222.holds1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds1
/-- info: 'Cleap.Tests.REP222.taught0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.taught0
/-- info: 'Cleap.Tests.REP222.holds2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds2
/-- info: 'Cleap.Tests.REP222.holds3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds3
/-- info: 'Cleap.Tests.REP222.taught1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.taught1
/-- info: 'Cleap.Tests.REP222.holds4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds4
/-- info: 'Cleap.Tests.REP222.holds5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds5
/-- info: 'Cleap.Tests.REP222.taught2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.taught2
/-- info: 'Cleap.Tests.REP222.holds6' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds6
/-- info: 'Cleap.Tests.REP222.holds7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds7
/-- info: 'Cleap.Tests.REP222.holds8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds8
/-- info: 'Cleap.Tests.REP222.holds9' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds9
/-- info: 'Cleap.Tests.REP222.taught3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.taught3
/-- info: 'Cleap.Tests.REP222.holds10' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds10
/-- info: 'Cleap.Tests.REP222.taught4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.taught4
/-- info: 'Cleap.Tests.REP222.holds11' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds11
/-- info: 'Cleap.Tests.REP222.holds12' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds12
/-- info: 'Cleap.Tests.REP222.taught5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.taught5
/-- info: 'Cleap.Tests.REP222.holds13' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds13
/-- info: 'Cleap.Tests.REP222.taught6' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.taught6
/-- info: 'Cleap.Tests.REP222.holds14' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds14
/-- info: 'Cleap.Tests.REP222.holds15' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds15
/-- info: 'Cleap.Tests.REP222.taught7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.taught7
/-- info: 'Cleap.Tests.REP222.holds16' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds16
/-- info: 'Cleap.Tests.REP222.holds17' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds17
/-- info: 'Cleap.Tests.REP222.holds18' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds18
/-- info: 'Cleap.Tests.REP222.holds19' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds19
/-- info: 'Cleap.Tests.REP222.taught8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.taught8
/-- info: 'Cleap.Tests.REP222.holds20' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds20
/-- info: 'Cleap.Tests.REP222.holds21' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds21
/-- info: 'Cleap.Tests.REP222.holds22' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds22
/-- info: 'Cleap.Tests.REP222.holds23' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds23
/-- info: 'Cleap.Tests.REP222.holds24' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds24
/-- info: 'Cleap.Tests.REP222.holds25' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds25
/-- info: 'Cleap.Tests.REP222.holds26' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds26
/-- info: 'Cleap.Tests.REP222.taught9' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.taught9
/-- info: 'Cleap.Tests.REP222.holds27' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds27
/-- info: 'Cleap.Tests.REP222.holds28' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds28
/-- info: 'Cleap.Tests.REP222.holds29' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds29
/-- info: 'Cleap.Tests.REP222.holds30' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds30
/-- info: 'Cleap.Tests.REP222.holds31' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds31
/-- info: 'Cleap.Tests.REP222.holds32' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds32
/-- info: 'Cleap.Tests.REP222.taught10' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.taught10
/-- info: 'Cleap.Tests.REP222.holds33' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds33
/-- info: 'Cleap.Tests.REP222.holds34' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds34
/-- info: 'Cleap.Tests.REP222.holds35' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds35
/-- info: 'Cleap.Tests.REP222.holds36' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds36
/-- info: 'Cleap.Tests.REP222.holds37' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds37
/-- info: 'Cleap.Tests.REP222.holds38' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds38
/-- info: 'Cleap.Tests.REP222.holds39' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds39
/-- info: 'Cleap.Tests.REP222.holds40' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds40
/-- info: 'Cleap.Tests.REP222.holds41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds41
/-- info: 'Cleap.Tests.REP222.taught11' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.taught11
/-- info: 'Cleap.Tests.REP222.holds42' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds42
/-- info: 'Cleap.Tests.REP222.holds43' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds43
/-- info: 'Cleap.Tests.REP222.holds44' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds44
/-- info: 'Cleap.Tests.REP222.holds45' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds45
/-- info: 'Cleap.Tests.REP222.holds46' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.holds46
/-- info: 'Cleap.Tests.REP222.taught12' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP222.taught12
