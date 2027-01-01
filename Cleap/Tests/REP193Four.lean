import Cleap.Tests.REP193Search0
import Cleap.Tests.REP193Search1
import Cleap.Tests.REP193Search2
import Cleap.Tests.REP193Search3
import Cleap.Tests.REP193Search4
import Cleap.Tests.REP193Search5
import Cleap.Tests.REP150Six

/-!
# Cleap.Tests.REP193Four: a field that two absent lists of four fields lack (step REP193)

doc/TASK-LEAN-AFTER-1570.md (#1635), "REP193"; results in doc/reports/REPORT-REP193.md. A table for six fields lacks just `p` and `q`, and
each has four fields.

* **`three_shared`**: `p` and `q` don't have just three fields in common. **`two_shared`, `four_shared`**: if they have two or four,
  `q` is one of three lists in the names that `p` gives. **`possible`**: each of these has a table. So `sharp`: no more can be excluded.
* **`not_three`**: in seven fields: if just two of the absent lists lack a field, and have four fields each, they don't share just three.
* Controls: `counted`, `classes`: how many lists there are, and how many are left by reading backwards and exchange. `needs_refutation`.
  `equal_lists`: `p` and `q` aren't the same list. `backwards`: the two survivors with two common fields turn into each other.
  `five_fields`: with five fields the lists can share three. `lost_step`, `other_list`: a certificate refutes only its own list.
-/

namespace Cleap.Tests.REP193

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv
open Two
open Absent (Word)
open REP150 (words lacksAll lacksAll_iff)

attribute [-instance] Fin.instLinearOrderPackage

set_option Elab.async false
set_option maxRecDepth 100000

/-! ## The lists that are refuted -/

/-- The certificates that the kernel checks as a whole. -/
def parts : List (List Case) := [
  part0_0, part0_1, part1_0, part1_1, part1_2, part2_0, part2_1, part2_2, part2_3, part3_0, part3_1, part3_2, part3_3, part4_0, part4_1,
  part4_2, part4_3, part5_0, part5_1, part5_2, part5_3]

/-- One list of each class. The certificates of the first two are cut into three parts each. -/
def searched : List Word := [0, 1, 4, 3] :: [0, 1, 2, 4] :: parts.flatMap (List.map Prod.fst)

theorem all_right : ∀ l ∈ parts, right l = true :=
  List.forall_mem_cons.mpr ⟨right0_0, List.forall_mem_cons.mpr ⟨right0_1, List.forall_mem_cons.mpr ⟨right1_0, List.forall_mem_cons.mpr
  ⟨right1_1, List.forall_mem_cons.mpr ⟨right1_2, List.forall_mem_cons.mpr ⟨right2_0, List.forall_mem_cons.mpr ⟨right2_1,
  List.forall_mem_cons.mpr ⟨right2_2, List.forall_mem_cons.mpr ⟨right2_3, List.forall_mem_cons.mpr ⟨right3_0, List.forall_mem_cons.mpr
  ⟨right3_1, List.forall_mem_cons.mpr ⟨right3_2, List.forall_mem_cons.mpr ⟨right3_3, List.forall_mem_cons.mpr ⟨right4_0,
  List.forall_mem_cons.mpr ⟨right4_1, List.forall_mem_cons.mpr ⟨right4_2, List.forall_mem_cons.mpr ⟨right4_3, List.forall_mem_cons.mpr
  ⟨right5_0, List.forall_mem_cons.mpr ⟨right5_1, List.forall_mem_cons.mpr ⟨right5_2, List.forall_mem_cons.mpr ⟨right5_3,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem refuted : ∀ u ∈ searched, Refuted 4 u :=
  List.forall_mem_cons.mpr ⟨refuted0143, List.forall_mem_cons.mpr ⟨refuted0124, fun u hu => by
    obtain ⟨l, hl, h⟩ := List.mem_flatMap.mp hu
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
    exact right_sound (all_right l hl) c hc⟩⟩

/-- **Two absent lists of four fields don't have just three fields in common.** -/
theorem three_shared : Only 4 4 3 [] := only_of (by decide) (by decide +kernel) refuted

/-- **If they have two in common**, two lists are left. -/
theorem two_shared : Only 4 4 2 [[4, 0, 5, 2], [1, 4, 3, 5]] := only_of (by decide) (by decide +kernel) refuted

/-- **If they have the same fields**, one list is left. -/
theorem four_shared : Only 4 4 4 [[1, 0, 3, 2]] := only_of (by decide) (by decide +kernel) refuted

/-! ## The lists that are possible -/

/-- A table for each list that is left, as the bits of its words. -/
def models : List (Word × Nat) := [
  ([4, 0, 5, 2], 0x1002a002a882a40024000201012a100802000081089508040008008040804002000200a002a202a20a04054005442540005000080404a84020080002042254201000200201020100080014028009480a882800411015109450010014880a884a2800880020000631084050010001084000800a001000052805285000444054425440040052202a212a200280080009042a040040040004210002002800100014a014a1400111095101510010014884a880a8800880020002844084044001000031884202a000400052805285020014a01400442544100a5014002212a010001010400882a008000804401441500020002410141001),
  ([1, 4, 3, 5], 0x100100008042004000c6202100004001086310231001100044318811880050002218c408c40028004511480108000200084318808400010004218c408c40044001104620c620014000886310231000a00114a20a000804200400800800040210020002310631001100044118831880050002208c418c4002800452844808201000100004100411000008000112a112800080000015821580150008020aa20a800ac0008a20a01100400040008880088020002000082a882a00020000118831880028008208c418c400288005288280440100010000220022008010000020aa20a800080000062884a800a2000800ac10ac005800a1),
  ([1, 0, 3, 2], 0xa000000025022542290000800c400c62948000800620063148400080002014224420004000100042000402840442044254a40002003100318a52000200188018c52100020000805089108001000040010810002a000a202a20a00005000510151051000440014a014a14020082010002085401004100800080104000a8002880a88280001400144054414010241030403042a00802080400082150040104020002004018802200240018c54000110012000c6290204420084014a14810221008400a50a010041008010800406200880090006315000044004800318a40811080210052852040884021002942c00228020011000a5)]

theorem models_good : (models.all fun m => lacksAll m.2 6 [[0, 1, 2, 3], m.1]) = true := by decide +kernel

/-- **Each of the three has a table.** -/
theorem possible : ∀ m ∈ models, Lacks (words m.2) [List.range 4, m.1] (List.range 6) := fun m hm =>
  lacksAll_iff (List.all_eq_true.mp models_good m hm)

/-- **Nothing more can be excluded**: a list `qs` that fits has them all. -/
theorem sharp {qs qs' : List Word} (h : Only 4 4 2 qs) (h' : Only 4 4 4 qs') :
    [4, 0, 5, 2] ∈ qs ∧ [1, 4, 3, 5] ∈ qs ∧ [1, 0, 3, 2] ∈ qs' :=
  ⟨h Nat _ (List.range 6) (List.range 4) [4, 0, 5, 2] (Absent.range_nodup 6) rfl (by decide) (by decide) (by decide) (by decide)
      (possible (_, _) (.head _)) rfl rfl rfl,
    h Nat _ (List.range 6) (List.range 4) [1, 4, 3, 5] (Absent.range_nodup 6) rfl (by decide) (by decide) (by decide) (by decide)
      (possible (_, _) (.tail _ (.head _))) rfl rfl rfl,
    h' Nat _ (List.range 6) (List.range 4) [1, 0, 3, 2] (Absent.range_nodup 6) rfl (by decide) (by decide) (by decide) (by decide)
      (possible (_, _) (.tail _ (.tail _ (.head _)))) rfl rfl rfl⟩

/-! ## Seven fields -/

/-- **Seven fields**, with any absent lists: if just two of them lack a field and have four fields each, they don't share just three. -/
theorem not_three {α : Type} [DecidableEq α] {ws rs : List (List α)} {xs p q : List α} (E : Rest.Lists.Extras ws xs rs) (hn : xs.Nodup)
    (h₇ : xs.length = 7) (ne : ∀ r ∈ rs, r ≠ []) {x : α} (hx : x ∈ xs) (h : Rest.left x rs = [p, q]) (lp : p.length = 4)
    (lq : q.length = 4) : common p q ≠ 3 := fun e => by
  have mp : p ∈ Rest.left x rs := h ▸ .head _
  have mq : q ∈ Rest.left x rs := h ▸ .tail _ (.head _)
  have over {r : List α} (h : r ∈ Rest.left x rs) : ∀ y ∈ r, y ∈ without x xs := fun y hy =>
    mem_without.mpr ⟨(E.clean r (Rest.mem_left.mp h).1).2 y hy, fun e => (Rest.mem_left.mp h).2 (e ▸ hy)⟩
  exact nomatch three_shared α _ (without x xs) p q (hn.sublist List.filter_sublist) (Nat.succ.inj ((without_length hn hx).trans h₇))
    (E.clean p (Rest.mem_left.mp mp).1).1 (E.clean q (Rest.mem_left.mp mq).1).1 (over mp) (over mq) (face E hn ne h) lp lq e

/-! ## Controls -/

/-- **How many lists each group has**, as the note counts them. -/
theorem counted : [cases 4 4 2, cases 4 4 3, cases 4 4 4].map List.length = [72, 96, 24] := by decide +kernel

/-- **What reading backwards and exchange leave**: one list of each class is searched, and no two are of one class. -/
theorem classes : [2, 3, 4].map (fun c => (searched.filter fun u => (cases 4 4 c).contains u).length) = [25, 32, 12] ∧
    searched.length = 69 ∧ (searched.all fun u => Nat.beq (searched.filter fun t => (turns 4 u).contains t).length 1) = true := by
  decide +kernel

/-- **Each refutation is needed**: without the one for `0, 1, 2, 4` the group isn't covered. -/
theorem needs_refutation : covered 4 4 3 [] (searched.erase [0, 1, 2, 4]) = false := by decide +kernel

/-- **The survivors aren't covered.** The two with two common fields turn into each other, and the third one only into itself. -/
theorem backwards : covered 4 4 2 [] searched = false ∧ covered 4 4 4 [] searched = false ∧ [1, 4, 3, 5] ∈ turns 4 [4, 0, 5, 2] ∧
    turns 4 [1, 0, 3, 2] = List.replicate 4 [1, 0, 3, 2] := by decide +kernel

/-- **The two lists aren't the same one.** -/
theorem equal_lists {α : Type} [DecidableEq α] {ws : List (List α)} {xs p : List α} (S : Lacks ws [p, p] xs) (hx : xs.Nodup)
    (h₆ : xs.length = 6) (hp : p.Nodup) (op : ∀ x ∈ p, x ∈ xs) (lp : p.length = 4) : False := by
  have c : common p p = 4 := lp ▸ congrArg List.length (List.filter_eq_self.mpr fun x h => decide_eq_true h)
  have m := four_shared α ws xs p p hx h₆ hp hp op op S lp lp c
  match p, lp with
  | [a, b, c, d], _ =>
    have e : label [a, b, c, d] [a, b, c, d] = 0 :: (label [a, b, c, d] [a, b, c, d]).tail := by
      show (if a = a then 0 else _) :: _ = _
      rw [ite_eq_left rfl]; rfl
    rw [e] at m
    exact nomatch List.mem_singleton.mp m

/-- **With five fields two such lists can share three**, so the number of fields matters. -/
theorem five_fields : Lacks (words 0x402040004000000000102000200000000004000810000000000400021000000000000000000000000400000040800000400000800080000000001000204000000040008000400000000000000000000000100000010200000080010000810000004000000005000000020001002000000000000000000000000040004000080000021000200004000000080008000200000080000000840000000000000000000000200010000020000000800800081000000020000000280000001000100425) [[0, 1, 2, 3], [0, 1, 2, 4]] (List.range 5) := lacksAll_iff (by decide +kernel)

/-- **A certificate needs all its steps.** The list `0, 1, 3, 2` has a short one. -/
theorem lost_step : right [([0, 1, 3, 2], c0132)] = true ∧ right [([0, 1, 3, 2], c0132.take 1)] = false := by
  decide +kernel

/-- **A certificate doesn't refute another list**, neither one that has a table nor one that hasn't. -/
theorem other_list : right [([1, 0, 3, 2], c0132)] = false ∧ right [([1, 2, 3, 0], c0132)] = false := by decide +kernel

end Cleap.Tests.REP193

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP193.right_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.right_sound
/-- info: 'Cleap.Tests.REP193.same_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.same_eq
/-- info: 'Cleap.Tests.REP193.walk_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.walk_append
/-- info: 'Cleap.Tests.REP193.cut_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.cut_sound
/-- info: 'Cleap.Tests.REP193.first0143' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.first0143
/-- info: 'Cleap.Tests.REP193.second0143' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.second0143
/-- info: 'Cleap.Tests.REP193.third0143' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.third0143
/-- info: 'Cleap.Tests.REP193.refuted0143' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.refuted0143
/-- info: 'Cleap.Tests.REP193.right0_0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.right0_0
/-- info: 'Cleap.Tests.REP193.right0_1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.right0_1
/-- info: 'Cleap.Tests.REP193.first0124' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.first0124
/-- info: 'Cleap.Tests.REP193.second0124' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.second0124
/-- info: 'Cleap.Tests.REP193.third0124' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.third0124
/-- info: 'Cleap.Tests.REP193.refuted0124' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.refuted0124
/-- info: 'Cleap.Tests.REP193.right1_0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.right1_0
/-- info: 'Cleap.Tests.REP193.right1_1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.right1_1
/-- info: 'Cleap.Tests.REP193.right1_2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.right1_2
/-- info: 'Cleap.Tests.REP193.right2_0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.right2_0
/-- info: 'Cleap.Tests.REP193.right2_1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.right2_1
/-- info: 'Cleap.Tests.REP193.right2_2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.right2_2
/-- info: 'Cleap.Tests.REP193.right2_3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.right2_3
/-- info: 'Cleap.Tests.REP193.right3_0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.right3_0
/-- info: 'Cleap.Tests.REP193.right3_1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.right3_1
/-- info: 'Cleap.Tests.REP193.right3_2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.right3_2
/-- info: 'Cleap.Tests.REP193.right3_3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.right3_3
/-- info: 'Cleap.Tests.REP193.right4_0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.right4_0
/-- info: 'Cleap.Tests.REP193.right4_1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.right4_1
/-- info: 'Cleap.Tests.REP193.right4_2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.right4_2
/-- info: 'Cleap.Tests.REP193.right4_3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.right4_3
/-- info: 'Cleap.Tests.REP193.right5_0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.right5_0
/-- info: 'Cleap.Tests.REP193.right5_1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.right5_1
/-- info: 'Cleap.Tests.REP193.right5_2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.right5_2
/-- info: 'Cleap.Tests.REP193.right5_3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.right5_3
/-- info: 'Cleap.Tests.REP193.all_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.all_right
/-- info: 'Cleap.Tests.REP193.refuted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.refuted
/-- info: 'Cleap.Tests.REP193.three_shared' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.three_shared
/-- info: 'Cleap.Tests.REP193.two_shared' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.two_shared
/-- info: 'Cleap.Tests.REP193.four_shared' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.four_shared
/-- info: 'Cleap.Tests.REP193.models_good' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.models_good
/-- info: 'Cleap.Tests.REP193.possible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.possible
/-- info: 'Cleap.Tests.REP193.sharp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.sharp
/-- info: 'Cleap.Tests.REP193.not_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.not_three
/-- info: 'Cleap.Tests.REP193.counted' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.counted
/-- info: 'Cleap.Tests.REP193.classes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.classes
/-- info: 'Cleap.Tests.REP193.needs_refutation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.needs_refutation
/-- info: 'Cleap.Tests.REP193.backwards' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.backwards
/-- info: 'Cleap.Tests.REP193.equal_lists' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.equal_lists
/-- info: 'Cleap.Tests.REP193.five_fields' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.five_fields
/-- info: 'Cleap.Tests.REP193.lost_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.lost_step
/-- info: 'Cleap.Tests.REP193.other_list' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP193.other_list
