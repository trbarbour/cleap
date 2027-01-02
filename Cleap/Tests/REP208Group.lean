import Cleap.Tests.REP202Twelve
import Cleap.Tests.REP208Fields
import Cleap.Tests.REP208LessonsA
import Cleap.Tests.REP208LessonsB
import Cleap.Tests.REP208LessonsC

/-!
# Cleap.Tests.REP208Group: the largest group with one common field (step REP208)

doc/TASK-LEAN-AFTER-1635.md (#1702), "REP208"; results in doc/reports/REPORT-REP208.md. Among the patterns with at most one field in all
four lists, the largest group by lengths and faces has lists with 4, 5, 5 and 6 fields, one common field, and five fields with a face. It
has five classes, `group`, with 108 patterns.

* **`no_table`**: no table has one of these patterns, in any order of the fields and lists. No premise.
* **`remains`**, **`exact`**: what is left of a table with 1,961 tails is one of `patterns`, which are step REP202's without this group.
* Controls: `without_lessons`, `each_needed`, `counted`, `real_table`, `no_plan`.
-/

namespace Cleap.Tests.REP208

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv
open Cleap.Trace.Obs.Coins.Any.Chain (Order Decides)
open Rest.Lists (mask pattern Extras)
open Cleap.Trace.Obs.FieldsEnv.Absent (Word)
open Orders (Rule orders mem_orders)
open REP169 (Left)
open REP186A (Absent)
open REP192 (wordOf)
open REP195 (rules)
open REP202 (facesFirst)

set_option Elab.async false
set_option maxRecDepth 100000

/-! ## The five classes -/

/-- A pattern of each class. -/
def group : List (List (List Bool)) := [
  REP197.of [3, 3, 7, 13, 13, 14, 15], REP197.of [3, 3, 13, 13, 13, 14, 15], REP197.of [3, 5, 7, 11, 14, 14, 15],
  REP197.of [3, 5, 11, 11, 14, 14, 15], REP197.of [3, 5, 11, 14, 14, 14, 15]]

/-- The lessons for a class. -/
def lessons : Nat → List Lesson
  | 0 => lessons0
  | 1 => lessons1
  | 2 => lessons2
  | 3 => lessons3
  | _ => lessons4

/-- The part of the search in which the field in all lists has the name `a`. -/
noncomputable def part (i a : Nat) : Bool := (fun ms => branch (stop rules (lessons i)) ms [true, true, true, true] (facesFirst ms).tail
  (List.range 7) ⟨[], [], []⟩ a (faces a)) (group.getD i [])

/-! Each proof takes the kernel 1 to 8 s. -/

theorem part0_0 : part 0 0 = true := by decide +kernel
theorem part0_1 : part 0 1 = true := by decide +kernel
theorem part0_2 : part 0 2 = true := by decide +kernel
theorem part0_3 : part 0 3 = true := by decide +kernel
theorem part0_4 : part 0 4 = true := by decide +kernel
theorem part0_5 : part 0 5 = true := by decide +kernel
theorem part0_6 : part 0 6 = true := by decide +kernel

theorem part2_0 : part 2 0 = true := by decide +kernel
theorem part2_1 : part 2 1 = true := by decide +kernel
theorem part2_2 : part 2 2 = true := by decide +kernel
theorem part2_3 : part 2 3 = true := by decide +kernel
theorem part2_4 : part 2 4 = true := by decide +kernel
theorem part2_5 : part 2 5 = true := by decide +kernel
theorem part2_6 : part 2 6 = true := by decide +kernel

theorem part4_0 : part 4 0 = true := by decide +kernel
theorem part4_1 : part 4 1 = true := by decide +kernel
theorem part4_2 : part 4 2 = true := by decide +kernel
theorem part4_3 : part 4 3 = true := by decide +kernel
theorem part4_4 : part 4 4 = true := by decide +kernel
theorem part4_5 : part 4 5 = true := by decide +kernel
theorem part4_6 : part 4 6 = true := by decide +kernel

/-- The field in all lists comes first, and no list has three fields. -/
theorem first_field : ∀ i < 5, (group.getD i []).length = 7 ∧ facesFirst (group.getD i []) = [true, true, true, true] :: (facesFirst (group.getD i [])).tail ∧
    ((List.range 4).all fun j => Nat.ble 4 (REP197.size (group.getD i []) j)) = true := by decide +kernel

theorem of_parts {i : Nat} (hi : i < 5) (h : ∀ a < 7, part i a = true) : excludes rules (lessons i) (group.getD i []) = true := by
  refine Bool.and_eq_true_iff.mpr ⟨(first_field i hi).2.2, ?_⟩
  rw [(first_field i hi).2.1]
  exact refuted_cons fun a ha => h a (List.mem_range.mp ha)

theorem second : excludes rules (lessons 1) (group.getD 1 []) = true := by decide +kernel
theorem fourth : excludes rules (lessons 3) (group.getD 3 []) = true := by decide +kernel

/-- **The check refuses each class.** -/
theorem excluded : ∀ i < 5, excludes rules (lessons i) (group.getD i []) = true
  | 0, h => of_parts h fun
    | 0, _ => part0_0
    | 1, _ => part0_1
    | 2, _ => part0_2
    | 3, _ => part0_3
    | 4, _ => part0_4
    | 5, _ => part0_5
    | 6, _ => part0_6
  | 1, _ => second
  | 2, h => of_parts h fun
    | 0, _ => part2_0
    | 1, _ => part2_1
    | 2, _ => part2_2
    | 3, _ => part2_3
    | 4, _ => part2_4
    | 5, _ => part2_5
    | 6, _ => part2_6
  | 3, _ => fourth
  | 4, h => of_parts h fun
    | 0, _ => part4_0
    | 1, _ => part4_1
    | 2, _ => part4_2
    | 3, _ => part4_3
    | 4, _ => part4_4
    | 5, _ => part4_5
    | 6, _ => part4_6

theorem taught : ∀ i, ∀ l ∈ lessons i, l.Holds
  | 0 => taught0
  | 1 => taught1
  | 2 => taught2
  | 3 => taught3
  | _ + 4 => taught4

/-! ## In any order -/

/-- The pattern with the lists in another order. -/
def turned (s : List Nat) (ms : List (List Bool)) : List (List Bool) := ms.map fun m => s.map fun j => m.getD j false

/-- Whether the second list is the first one in some order. -/
def rearranged {β : Type} [DecidableEq β] : List β → List β → Bool
  | [], l => l.isEmpty
  | x :: xs, l => decide (x ∈ l) && rearranged xs (l.erase x)

theorem rearranged_perm {β : Type} [DecidableEq β] : ∀ {xs l : List β}, rearranged xs l = true → xs.Perm l
  | [], _, h => List.isEmpty_iff.mp h ▸ .nil
  | x :: _, _, h =>
    have ⟨m, h⟩ := Bool.and_eq_true_iff.mp h
    ((rearranged_perm h).cons x).trans (Extra.take_out (of_decide_eq_true m)).symm

/-- **Is it a pattern of the group**, in any order of its fields and lists? -/
def grouped (ms : List (List Bool)) : Bool := (orders [0, 1, 2, 3]).any fun s => group.any fun c => rearranged c (turned s ms)

/-- The fields can be put in any order of their images. -/
theorem of_map {β γ : Type} [DecidableEq β] [DecidableEq γ] {f : β → γ} : ∀ {l : List γ} {xs : List β}, l.Perm (xs.map f) →
    ∃ ys : List β, ys.Perm xs ∧ ys.map f = l
  | [], xs, p => ⟨[], by rw [List.map_eq_nil_iff.mp p.symm.eq_nil], rfl⟩
  | b :: l, xs, p => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (p.mem_iff.mp (.head _))
    have q := Extra.take_out hx
    obtain ⟨ys, p', e⟩ := of_map (p.trans (q.map f)).cons_inv
    exact ⟨x :: ys, (p'.cons x).trans q.symm, by rw [List.map_cons, e]⟩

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

/-- **The patterns that are left**: step REP202's without the group. -/
noncomputable def patterns : List (List (List Bool)) := REP202.patterns.filter fun ms => !grouped ms

/-- **What is left of a table with 1,961 tails for seven fields**: four absent lists with one of these patterns. No premise. -/
theorem remains (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (L : Left ws xs) :
    ∃ rs, Absent ws xs rs ∧ ∃ ys : List α, ys.Perm xs ∧ pattern ys rs ∈ patterns := by
  obtain ⟨rs, A, ys, p, h⟩ := REP202.remains hx h₇ all L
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

/-- **The group has 108 patterns**, if the order of the fields doesn't count: so many orders of the lists are different. -/
theorem counted : (group.map fun c => (((orders [0, 1, 2, 3]).map fun s => turned s c).foldl (fun done ms =>
    bif done.any (rearranged ms) then done else ms :: done) []).length) = [24, 12, 24, 24, 24] := by decide +kernel

/-- **The same classes without the lessons**: known faces that agree, and the order rules, leave each of them. -/
theorem without_lessons : ∀ i < 5, excludes rules [] (group.getD i []) = false := by decide +kernel

/-- **Without any one of its four lessons** the check doesn't refuse the fourth class. -/
theorem each_needed : ∀ i < 4, excludes rules (lessons3.eraseIdx i) (group.getD 3 []) = false := by decide +kernel

/-- **A table for six fields that lacks two lists**, as the numbers of its 328 words. A solver found it. -/
def realNumbers : List Nat := [
  0, 2, 10, 12, 15, 26, 31, 33, 49, 63, 67, 69, 71, 74, 79, 83, 91, 96, 98, 115, 128, 132, 134, 139, 141, 144, 146, 155, 157, 160, 162, 180, 193,
  197, 199, 204, 206, 209, 211, 220, 222, 225, 227, 241, 243, 260, 262, 264, 269, 271, 274, 276, 285, 287, 290, 292, 306, 308, 326, 337, 342, 354,
  360, 368, 373, 384, 391, 393, 395, 399, 400, 404, 405, 417, 419, 422, 441, 454, 456, 458, 460, 465, 467, 470, 472, 481, 483, 486, 488, 506, 519,
  523, 525, 530, 532, 535, 537, 546, 548, 551, 553, 567, 569, 586, 588, 590, 595, 597, 600, 602, 611, 613, 616, 618, 632, 634, 652, 663, 668, 680,
  694, 699, 710, 717, 720, 722, 724, 734, 750, 759, 764, 766, 775, 784, 786, 791, 793, 796, 798, 807, 809, 812, 814, 832, 846, 849, 851, 856, 858,
  861, 863, 872, 874, 877, 879, 894, 896, 909, 914, 916, 921, 923, 926, 928, 937, 939, 942, 944, 959, 961, 978, 986, 991, 1006, 1020, 1025, 1036,
  1043, 1046, 1048, 1050, 1060, 1071, 1085, 1090, 1101, 1108, 1111, 1113, 1115, 1126, 1127, 1130, 1142, 1150, 1156, 1166, 1170, 1175, 1177, 1182,
  1184, 1187, 1189, 1198, 1200, 1203, 1205, 1220, 1222, 1235, 1240, 1242, 1247, 1249, 1252, 1254, 1263, 1265, 1268, 1270, 1285, 1287, 1304, 1310,
  1322, 1337, 1346, 1353, 1362, 1367, 1372, 1374, 1376, 1381, 1402, 1411, 1418, 1427, 1432, 1437, 1439, 1441, 1447, 1453, 1458, 1463, 1476, 1480,
  1492, 1498, 1502, 1504, 1506, 1512, 1518, 1523, 1528, 1534, 1538, 1543, 1557, 1563, 1566, 1568, 1573, 1575, 1578, 1580, 1589, 1591, 1594, 1596,
  1611, 1613, 1630, 1636, 1648, 1663, 1672, 1679, 1688, 1693, 1698, 1700, 1702, 1707, 1728, 1737, 1744, 1753, 1758, 1763, 1765, 1767, 1773, 1779,
  1784, 1789, 1802, 1806, 1818, 1824, 1828, 1830, 1832, 1838, 1844, 1849, 1854, 1860, 1864, 1869, 1883, 1889, 1893, 1895, 1897, 1903, 1909, 1914,
  1919, 1925, 1929, 1934, 1941, 1945, 1950]

/-- What five faces say of it, and its lists. This lesson comes up in the search for the last class, and another lesson applies there. -/
def realLesson : Lesson := ⟨[
  (0, 0xa508050808081080082a0284040408400415441540028008020aa20a800a821000856085400560025),
  (1, 0xa508050808081080082a0284040408400415441540028008020aa20a800ac00400856085400540085),
  (3, 0x212a012a002a0000042b0095001500000215021504220400010a810ac00a820000854085600560025),
  (4, 0x212a012a002a0000042b00950015000002150215800a8000010a810a820ac00000854085410541085),
  (5, 0x212a012a002a0000042b00950015000002150215800a8000010a810a820ac00000854085410541085)],
  ⟨[0, 1, 3, 4, 5], false⟩, ⟨[1, 2, 4, 5, 3], true⟩⟩

/-- The two lists. -/
def realGone : List Word := [[1, 0, 3, 5, 4], [1, 2, 4, 5, 3]]

/-- Different words over six fields, and without each field just the words that there must be. -/
noncomputable def sound (ws gone : List Word) : Bool :=
  decide ws.Nodup && (ws.all clean && (List.range 6).all fun m =>
    rearranged (ws.map (without m)) (gone.map (without m) ++ Extra.targets (List.range 6) m))

theorem real_sound : sound (realNumbers.map wordOf) realGone = true := by decide +kernel

theorem real_rest : (decide ([] ∈ realNumbers.map wordOf) && (realGone.all (fun g => !decide (g ∈ realNumbers.map wordOf)) &&
    (realLesson.words.all (fun n => decide (n ∈ realNumbers)) && (decide (realGone.getD 0 [] ∈ realLesson.p.lists) &&
      decide (realGone.getD 1 [] ∈ realLesson.q.lists))))) = true := by decide +kernel

/-- **This is a table**: it lacks just these two lists. -/
theorem real_table : Lacks (realNumbers.map wordOf) realGone (List.range 6) := by
  obtain ⟨n, h⟩ := Bool.and_eq_true_iff.mp real_sound
  obtain ⟨c, h⟩ := Bool.and_eq_true_iff.mp h
  have c := fun w hw => clean_iff (List.all_eq_true.mp c w hw)
  obtain ⟨e, r⟩ := Bool.and_eq_true_iff.mp real_rest
  refine Lacks.of_surplus ⟨fun w hw => (c w hw).1, fun w hw x hx => List.mem_range.mpr ((c w hw).2 x hx), fun m hm =>
    rearranged_perm (List.all_eq_true.mp h m hm)⟩ (Absent.range_nodup 6) (of_decide_eq_true e) (of_decide_eq_true n) fun g hg => ?_
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp r).1 g hg
  exact of_decide_eq_false (Bool.not_eq_true' _ |>.mp h)

/-- **No plan refutes its lesson.** -/
theorem no_plan (t : Open.Sets.Plan) : realLesson.ends t = false := Bool.eq_false_iff.mpr fun h => by
  obtain ⟨_, r⟩ := Bool.and_eq_true_iff.mp real_rest
  obtain ⟨_, r⟩ := Bool.and_eq_true_iff.mp r
  obtain ⟨k, r⟩ := Bool.and_eq_true_iff.mp r
  obtain ⟨p, q⟩ := Bool.and_eq_true_iff.mp r
  exact (Lesson.ends_sound h).2 _ _ _ (of_decide_eq_true p) (of_decide_eq_true q) real_table fun n hn =>
    List.mem_map_of_mem (of_decide_eq_true (List.all_eq_true.mp k n hn))

end Cleap.Tests.REP208

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Sets.gather_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Sets.gather_eq
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Sets.some_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Sets.some_bit
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Sets.all_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Sets.all_bit
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Sets.reached_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Sets.reached_bit
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Sets.past_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Sets.past_bit
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Sets.branch_old' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Sets.branch_old
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Sets.branch_new' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Sets.branch_new
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Sets.more' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Sets.more
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Sets.load_two' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Sets.load_two
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Sets.free' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Sets.free
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Sets.not_past' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Sets.not_past
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Sets.step_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Sets.step_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Sets.walk_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Sets.walk_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Sets.ends_state' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Sets.ends_state
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Sets.start_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Sets.start_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Sets.refutes_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Sets.refutes_sound
/-- info: 'Cleap.Tests.REP208.numbers_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.numbers_eq
/-- info: 'Cleap.Tests.REP208.mem_chosen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.mem_chosen
/-- info: 'Cleap.Tests.REP208.clean_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.clean_iff
/-- info: 'Cleap.Tests.REP208.Lesson.ends_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.Lesson.ends_sound
/-- info: 'Cleap.Tests.REP208.refuted_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.refuted_cons
/-- info: 'Cleap.Tests.REP208.number' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.number
/-- info: 'Cleap.Tests.REP208.Side.fits_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.Side.fits_sound
/-- info: 'Cleap.Tests.REP208.given_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.given_sound
/-- info: 'Cleap.Tests.REP208.hopeless_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.hopeless_sound
/-- info: 'Cleap.Tests.REP208.unfit_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.unfit_sound
/-- info: 'Cleap.Tests.REP208.never' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.never
/-- info: 'Cleap.Tests.REP208.excludes_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.excludes_sound
/-- info: 'Cleap.Tests.REP208.size_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.size_cons
/-- info: 'Cleap.Tests.REP208.incidences' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.incidences
/-- info: 'Cleap.Tests.REP208.shared' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.shared
/-- info: 'Cleap.Tests.REP208.shared_least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.shared_least
/-- info: 'Cleap.Tests.REP208.six_six' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.six_six
/-- info: 'Cleap.Tests.REP208.holds0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds0
/-- info: 'Cleap.Tests.REP208.holds1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds1
/-- info: 'Cleap.Tests.REP208.holds2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds2
/-- info: 'Cleap.Tests.REP208.holds3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds3
/-- info: 'Cleap.Tests.REP208.holds4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds4
/-- info: 'Cleap.Tests.REP208.holds5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds5
/-- info: 'Cleap.Tests.REP208.holds6' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds6
/-- info: 'Cleap.Tests.REP208.holds7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds7
/-- info: 'Cleap.Tests.REP208.taught0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.taught0
/-- info: 'Cleap.Tests.REP208.holds8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds8
/-- info: 'Cleap.Tests.REP208.holds9' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds9
/-- info: 'Cleap.Tests.REP208.holds10' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds10
/-- info: 'Cleap.Tests.REP208.holds11' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds11
/-- info: 'Cleap.Tests.REP208.holds12' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds12
/-- info: 'Cleap.Tests.REP208.holds13' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds13
/-- info: 'Cleap.Tests.REP208.holds14' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds14
/-- info: 'Cleap.Tests.REP208.holds15' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds15
/-- info: 'Cleap.Tests.REP208.taught1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.taught1
/-- info: 'Cleap.Tests.REP208.holds16' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds16
/-- info: 'Cleap.Tests.REP208.holds17' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds17
/-- info: 'Cleap.Tests.REP208.holds18' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds18
/-- info: 'Cleap.Tests.REP208.holds19' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds19
/-- info: 'Cleap.Tests.REP208.holds20' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds20
/-- info: 'Cleap.Tests.REP208.holds21' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds21
/-- info: 'Cleap.Tests.REP208.holds22' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds22
/-- info: 'Cleap.Tests.REP208.holds23' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds23
/-- info: 'Cleap.Tests.REP208.holds24' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds24
/-- info: 'Cleap.Tests.REP208.holds25' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds25
/-- info: 'Cleap.Tests.REP208.taught2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.taught2
/-- info: 'Cleap.Tests.REP208.holds26' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds26
/-- info: 'Cleap.Tests.REP208.holds27' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds27
/-- info: 'Cleap.Tests.REP208.holds28' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds28
/-- info: 'Cleap.Tests.REP208.holds29' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds29
/-- info: 'Cleap.Tests.REP208.taught3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.taught3
/-- info: 'Cleap.Tests.REP208.holds30' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds30
/-- info: 'Cleap.Tests.REP208.holds31' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds31
/-- info: 'Cleap.Tests.REP208.holds32' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds32
/-- info: 'Cleap.Tests.REP208.holds33' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds33
/-- info: 'Cleap.Tests.REP208.holds34' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds34
/-- info: 'Cleap.Tests.REP208.holds35' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds35
/-- info: 'Cleap.Tests.REP208.holds36' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds36
/-- info: 'Cleap.Tests.REP208.holds37' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds37
/-- info: 'Cleap.Tests.REP208.holds38' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds38
/-- info: 'Cleap.Tests.REP208.holds39' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds39
/-- info: 'Cleap.Tests.REP208.holds40' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds40
/-- info: 'Cleap.Tests.REP208.holds41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.holds41
/-- info: 'Cleap.Tests.REP208.taught4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.taught4
/-- info: 'Cleap.Tests.REP208.part0_0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.part0_0
/-- info: 'Cleap.Tests.REP208.part0_1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.part0_1
/-- info: 'Cleap.Tests.REP208.part0_2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.part0_2
/-- info: 'Cleap.Tests.REP208.part0_3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.part0_3
/-- info: 'Cleap.Tests.REP208.part0_4' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.part0_4
/-- info: 'Cleap.Tests.REP208.part0_5' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.part0_5
/-- info: 'Cleap.Tests.REP208.part0_6' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.part0_6
/-- info: 'Cleap.Tests.REP208.part2_0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.part2_0
/-- info: 'Cleap.Tests.REP208.part2_1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.part2_1
/-- info: 'Cleap.Tests.REP208.part2_2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.part2_2
/-- info: 'Cleap.Tests.REP208.part2_3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.part2_3
/-- info: 'Cleap.Tests.REP208.part2_4' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.part2_4
/-- info: 'Cleap.Tests.REP208.part2_5' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.part2_5
/-- info: 'Cleap.Tests.REP208.part2_6' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.part2_6
/-- info: 'Cleap.Tests.REP208.part4_0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.part4_0
/-- info: 'Cleap.Tests.REP208.part4_1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.part4_1
/-- info: 'Cleap.Tests.REP208.part4_2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.part4_2
/-- info: 'Cleap.Tests.REP208.part4_3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.part4_3
/-- info: 'Cleap.Tests.REP208.part4_4' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.part4_4
/-- info: 'Cleap.Tests.REP208.part4_5' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.part4_5
/-- info: 'Cleap.Tests.REP208.part4_6' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.part4_6
/-- info: 'Cleap.Tests.REP208.first_field' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.first_field
/-- info: 'Cleap.Tests.REP208.of_parts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.of_parts
/-- info: 'Cleap.Tests.REP208.second' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.second
/-- info: 'Cleap.Tests.REP208.fourth' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.fourth
/-- info: 'Cleap.Tests.REP208.excluded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.excluded
/-- info: 'Cleap.Tests.REP208.taught' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.taught
/-- info: 'Cleap.Tests.REP208.rearranged_perm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.rearranged_perm
/-- info: 'Cleap.Tests.REP208.of_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.of_map
/-- info: 'Cleap.Tests.REP208.no_table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.no_table
/-- info: 'Cleap.Tests.REP208.remains' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.remains
/-- info: 'Cleap.Tests.REP208.exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.exact
/-- info: 'Cleap.Tests.REP208.counted' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.counted
/-- info: 'Cleap.Tests.REP208.without_lessons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.without_lessons
/-- info: 'Cleap.Tests.REP208.each_needed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.each_needed
/-- info: 'Cleap.Tests.REP208.real_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.real_sound
/-- info: 'Cleap.Tests.REP208.real_rest' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.real_rest
/-- info: 'Cleap.Tests.REP208.real_table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.real_table
/-- info: 'Cleap.Tests.REP208.no_plan' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP208.no_plan
