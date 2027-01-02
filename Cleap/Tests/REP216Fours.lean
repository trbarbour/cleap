import Cleap.Tests.REP213Corner
import Cleap.Tests.REP216Search4
import Cleap.Tests.REP216Search5

/-!
# Cleap.Tests.REP216Fours: two absent lists of four fields that share three (step REP216)

doc/TASK-LEAN-AFTER-1702.md (#1763), "REP216"; results in doc/reports/REPORT-REP216.md. In class E of the note the lists have the fields
`01456`, `2346`, `2356` and `456`. Without field `0` three lists are left, and six fields.

* **`never`**: no table for six fields lacks just two lists of four fields and one of three, if the two share three fields, the third one
  shares two with each, and one field is in all three. Any orders, any names.
* `face_never`: so no table for seven fields has such lists without some field. **`no_table`**: none has the lists of class E. No premise.
* **`split`**, **`exact`**: step REP213's three cases, with seven classes in place of eight.
* Controls: `counted`, `said`, `mismatched`, `one_less`, `other_lists`, `lost_step`, `only_here`.
-/

namespace Cleap.Tests.REP216

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv
open Cleap.Trace.Obs.Coins.Any.Chain (Order Decides)
open Cleap.Trace.Obs.FieldsEnv.Rest
open Rest.Lists (Extras)
open Absent (Word)
open Three
open REP169 (Left)
open REP186A (Absent)
open REP203 (lists right)
open REP213 (Is eight corners named)

set_option Elab.async false
set_option maxRecDepth 100000

/-! ## Six fields -/

/-- **How many fields** the three lists have, each two share, and all three share. -/
def fours : List Nat := [4, 4, 3, 3, 2, 2, 1]

/-- The second and the third list of each certificate. The first list is `0123`. -/
def kinds : List (Word × Word) := kinds0 ++ (kinds1 ++ (kinds2 ++ (kinds3 ++ (kinds4 ++ kinds5))))

theorem refuted (k : Word × Word) (h : k ∈ kinds) : Refuted 4 k.1 k.2 := by
  rcases List.mem_append.mp h with h | h
  · exact refuted0 k h
  rcases List.mem_append.mp h with h | h
  · exact refuted1 k h
  rcases List.mem_append.mp h with h | h
  · exact refuted2 k h
  rcases List.mem_append.mp h with h | h
  · exact refuted3 k h
  rcases List.mem_append.mp h with h | h
  · exact refuted4 k h
  · exact refuted5 k h

/-- **The certificates cover all choices of the lists**: those that they refute, in any order of the lists, read forwards or backwards. -/
theorem all_covered : (fine 4 kinds && covered 4 4 3 fours kinds) = true := by decide +kernel

/-- **No table for six fields lacks just three lists of this shape.** -/
theorem never : Never fours :=
  never_of (by decide) (Bool.and_eq_true_iff.mp all_covered).1 (Bool.and_eq_true_iff.mp all_covered).2 refuted

/-! ## Seven fields -/

section
variable {α : Type} [DecidableEq α] {ws rs : List (List α)} {xs : List α}

/-- **A shape without a table for six fields**: no field of a table for seven is missing from just three lists of this shape. -/
theorem face_never {sh : List Nat} (no : Never sh) (E : Extras ws xs rs) (hx : xs.Nodup) (h₇ : xs.length = 7) (ne : [] ∉ rs)
    {x : α} (mx : x ∈ xs) {p q r : List α} (h : (Rest.left x rs).Perm [p, q, r]) : shape p q r ≠ sh := by
  have S : Lacks (keep (without x xs) ws) (Rest.left x rs) (without x xs) :=
    Lacks.of_surplus (E.surplus.face hx (fun r hr => (E.clean r hr).2) x) (hx.sublist List.filter_sublist)
      (mem_keep.mpr ⟨E.empty, nofun⟩) (E.distinct.sublist List.filter_sublist) fun r hr hw =>
        E.absent r (Rest.mem_left.mp hr).1 (fun e => ne (e ▸ (Rest.mem_left.mp hr).1)) (mem_keep.mp hw).1
  have good {l : List α} (m : l ∈ [p, q, r]) : l.Nodup ∧ ∀ y ∈ l, y ∈ without x xs :=
    have m := Rest.mem_left.mp (h.mem_iff.mpr m)
    have c := E.clean _ m.1
    ⟨c.1, fun y hy => mem_without.mpr ⟨c.2 y hy, fun e => m.2 (e ▸ hy)⟩⟩
  have gp := good (.head _)
  have gq := good (.tail _ (.head _))
  have gr := good (.tail _ (.tail _ (.head _)))
  exact no α _ (without x xs) _ _ _ (hx.sublist List.filter_sublist) (Nat.succ.inj ((without_length hx mx).trans h₇)) gp.1 gq.1 gr.1
    gp.2 gq.2 gr.2 (S.perm h)

/-- **Class E of the note.** -/
def classE : List Word := eight.getD 4 []

theorem classE_eq : classE = [[0, 1, 4, 5, 6], [2, 3, 4, 6], [2, 3, 5, 6], [4, 5, 6]] := rfl

/-- **No table has the lists of class E**, whatever their orders and the names of the fields are. No premise. -/
theorem no_table (E : Extras ws xs rs) (hx : xs.Nodup) (h₇ : xs.length = 7) (h₄ : rs.length = 4) (ne : [] ∉ rs) : ¬ Is xs rs classE := fun h => by
  obtain ⟨ys, rs', hy, p, f⟩ := h.fields (by decide) E hx h₇
  have l₇ : ys.length = 7 := hy.length_eq.trans h₇
  have ny : ys.Nodup := hy.nodup_iff.mpr hx
  match rs', p.length_eq.symm.trans h₄ with
  | [a, b, c, d], _ =>
  have fa : a.Perm (named ys [0, 1, 4, 5, 6]) := f 0 (by decide)
  have fb : b.Perm (named ys [2, 3, 4, 6]) := f 1 (by decide)
  have fc : c.Perm (named ys [2, 3, 5, 6]) := f 2 (by decide)
  have fd : d.Perm (named ys [4, 5, 6]) := f 3 (by decide)
  -- the field with a number
  let x := ys[0]'(by omega)
  let F := fun n => ys.getD n x
  have at_ {n : Nat} (hn : n < 7) : ys[n]? = some (F n) := by
    show _ = some (ys.getD n x)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (l₇ ▸ hn)]; rfl
  have inj : ∀ n ∈ List.range 7, ∀ k ∈ List.range 7, F n = F k → n = k := fun n hn k hk e =>
    (List.Nodup.getElem?_inj (l₇ ▸ List.mem_range.mp hn) ny).mp
      ((at_ (List.mem_range.mp hn)).trans (e ▸ (at_ (List.mem_range.mp hk)).symm))
  have names : ∀ {s : Word}, (∀ i ∈ s, i < 7) → named ys s = s.map F := fun {s} => by
    induction s with
    | nil => exact fun _ => rfl
    | cons i s ih =>
      intro o
      obtain ⟨o, o'⟩ := List.forall_mem_cons.mp o
      show List.filterMap _ _ = _
      rw [List.filterMap_cons, at_ o]
      exact congrArg (F i :: ·) (ih o')
  have out {l : List α} {s : Word} (e : l.Perm (named ys s)) (o : ∀ i ∈ s, i < 7) (z : 0 ∉ s) : x ∉ l := fun m => by
    have m := e.mem_iff.mp m
    rw [names o] at m
    obtain ⟨i, hi, e⟩ := List.mem_map.mp m
    have zero : F 0 = x := Option.some.inj ((at_ (by decide)).symm.trans (List.getElem?_eq_getElem (by omega)))
    exact z (inj i (List.mem_range.mpr (o i hi)) 0 (by decide) (e.trans zero.symm) ▸ hi)
  have xa : x ∈ a := by
    refine fa.mem_iff.mpr (List.mem_filterMap.mpr ⟨0, .head _, List.getElem?_eq_getElem (by omega)⟩)
  have ob : ∀ i ∈ [2, 3, 4, 6], i < 7 := by decide
  have oc : ∀ i ∈ [2, 3, 5, 6], i < 7 := by decide
  have od : ∀ i ∈ [4, 5, 6], i < 7 := by decide
  have l : Rest.left x [a, b, c, d] = [b, c, d] := by
    unfold Rest.left
    rw [List.filter_cons_of_neg (by rw [decide_eq_true xa]; decide), List.filter_eq_self]
    have one {l : List α} (h : x ∉ l) : (!decide (x ∈ l)) = true := by rw [decide_eq_false h]; rfl
    exact List.forall_mem_cons.mpr ⟨one (out fb ob (by decide)), List.forall_mem_cons.mpr ⟨one (out fc oc (by decide)),
      List.forall_mem_singleton.mpr (one (out fd od (by decide)))⟩⟩
  refine face_never never (E.perm p) hx h₇ (fun h => ne (p.mem_iff.mpr h)) (hy.mem_iff.mp (List.getElem_mem _)) (.of_eq l) ?_
  rw [shape_perm fb fc fd, names ob, names oc, names od,
    shape_map (xs := List.range 7) inj (fun i h => List.mem_range.mpr (ob i h)) (fun i h => List.mem_range.mpr (oc i h))
      fun i h => List.mem_range.mpr (od i h)]
  decide

/-! ## What is left of the corner -/

/-- **The seven classes that are left** of the note's eight. -/
def seven : List (List Word) := eight.eraseIdx 4

/-- **The three cases of a table with four absent lists**: step REP213's, without class E. No premise. -/
theorem split (A : Absent ws xs rs) (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) :
    2 ≤ (xs.filter fun x => (Rest.left x rs).isEmpty).length ∨ (∀ r ∈ rs, 4 ≤ r.length) ∨ ∃ c ∈ seven, Is xs rs c :=
  (REP213.split A hx h₇ all).imp_right fun h => h.imp_right fun ⟨c, hc, h⟩ => by
    have parts : ∀ c ∈ eight, c = classE ∨ c ∈ seven := by decide +kernel
    rcases parts c hc with rfl | m
    · exact (no_table A.extras hx h₇ A.four (fun h => A.none _ h A.extras.empty) h).elim
    · exact ⟨c, m, h⟩

end

/-- **Exactly what is missing**: seven fields need at least 6,401 orders if and only if no table has two fields in all four absent lists,
none has only lists with four fields or more, and none has lists of the seven classes. -/
theorem exact {c : Ty} (h : (Leaf.all c).length = 7) : (∀ F : List (Order c), Decides F → 6401 ≤ F.length) ↔
    (∀ ws rs, Left ws (digits 7) → Absent ws (digits 7) rs → ((digits 7).filter fun x => (Rest.left x rs).isEmpty).length ≤ 1) ∧
    (∀ ws rs, Left ws (digits 7) → Absent ws (digits 7) rs → ∃ r ∈ rs, r.length ≤ 3) ∧
    ∀ c ∈ seven, ∀ ws rs, Left ws (digits 7) → Absent ws (digits 7) rs → ¬ Is (digits 7) rs c :=
  (REP213.exact h).trans (and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun no c hc => no c (List.mem_of_mem_eraseIdx hc), fun no c hc ws rs L A h => by
      have parts : ∀ c ∈ eight, c = classE ∨ c ∈ seven := by decide +kernel
      rcases parts c hc with rfl | m
      · exact no_table A.extras (List.nodup_finRange 7) List.length_finRange A.four (fun h => A.none _ h A.extras.empty) h
      · exact no c m ws rs L A h⟩)

/-! ## Controls -/

/-- All choices of the second and the third list, with the names that the three lists give. -/
def choices : List (Word × Word) := (sets 4 4 3 fours).flatMap fun BC => (perms BC.1).flatMap fun q => (perms BC.2).map (q, ·)

/-- **The note's count**: 1,728 choices. There is one certificate for each of 444, and `all_covered` needs no more. -/
theorem counted : choices.length = 1728 ∧ kinds.length = 444 ∧ ((sets 4 4 3 fours).length = 12) := by decide +kernel

/-- **The shape says what the lists of class E share** without field `0`, and the note's names `0123`, `0134`, `243` have it too. -/
theorem said : shape [2, 3, 4, 6] [2, 3, 5, 6] [4, 5, 6] = fours ∧ shape [0, 1, 2, 3] [0, 1, 3, 4] [2, 4, 3] = fours ∧
    both [2, 3, 4, 6] [2, 3, 5, 6] = [2, 3, 6] ∧ both [2, 3, 4, 6] [4, 5, 6] = [4, 6] ∧ both [2, 3, 5, 6] [4, 5, 6] = [5, 6] ∧
    both [2, 3, 4, 6] (both [2, 3, 5, 6] [4, 5, 6]) = [6] := by decide +kernel

/-- **Other triples don't have the shape**: with `235` in place of `243`, with the field in all three lists moved, and with a list twice. -/
theorem mismatched : shape [0, 1, 2, 3] [0, 1, 3, 4] [2, 3, 5] ≠ fours ∧ shape [0, 1, 2, 3] [0, 1, 3, 4] [2, 4, 5] ≠ fours ∧
    shape [0, 1, 2, 3] [0, 1, 3, 4] [0, 1, 3] ≠ fours ∧ shape [0, 1, 2, 3] [0, 1, 2, 3] [2, 4, 3] ≠ fours := by decide +kernel

/-- **Without the first or the last certificate**, some choice of the lists is left. -/
theorem one_less : covered 4 4 3 fours (kinds.drop 1) = false ∧ covered 4 4 3 fours kinds.dropLast = false := by decide +kernel

/-- **This certificate refutes neither of two other choices**, and it needs all its steps. -/
theorem other_lists : right 4 [([0, 1, 3, 4], [0, 2, 4], c0134_024)] = true ∧ right 4 [([0, 1, 3, 4], [0, 4, 2], c0134_024)] = false ∧
    right 4 [([0, 1, 4, 3], [0, 2, 4], c0134_024)] = false ∧
    right 4 [([0, 1, 3, 4], [0, 2, 4], c0134_024.map fun n => n / 2048)] = false := by decide +kernel

/-- Is some field missing from just three lists, and do these have the shape `fours` in some order? -/
def found (c : List Word) : Bool := (List.range 7).any fun x =>
  (REP203.triples ((List.range 4).filter fun j => !(c.getD j []).contains x)).any fun t =>
    decide (shape (c.getD t.1 []) (c.getD t.2.1 []) (c.getD t.2.2 []) = fours)

/-- **Of step REP213's ten classes, only class E has the shape**, so this step says nothing of the others. -/
theorem only_here : corners.map found = [false, false, false, false, false, false, true, false, false, false] ∧
    corners.getD 6 [] = classE := by decide +kernel

end Cleap.Tests.REP216

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP216.right0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right0
/-- info: 'Cleap.Tests.REP216.right6' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right6
/-- info: 'Cleap.Tests.REP216.right12' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right12
/-- info: 'Cleap.Tests.REP216.right18' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right18
/-- info: 'Cleap.Tests.REP216.right24' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right24
/-- info: 'Cleap.Tests.REP216.right30' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right30
/-- info: 'Cleap.Tests.REP216.right36' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right36
/-- info: 'Cleap.Tests.REP216.right42' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right42
/-- info: 'Cleap.Tests.REP216.right48' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right48
/-- info: 'Cleap.Tests.REP216.refuted0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.refuted0
/-- info: 'Cleap.Tests.REP216.right1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right1
/-- info: 'Cleap.Tests.REP216.right7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right7
/-- info: 'Cleap.Tests.REP216.right13' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right13
/-- info: 'Cleap.Tests.REP216.right19' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right19
/-- info: 'Cleap.Tests.REP216.right25' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right25
/-- info: 'Cleap.Tests.REP216.right31' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right31
/-- info: 'Cleap.Tests.REP216.right37' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right37
/-- info: 'Cleap.Tests.REP216.right43' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right43
/-- info: 'Cleap.Tests.REP216.refuted1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.refuted1
/-- info: 'Cleap.Tests.REP216.right2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right2
/-- info: 'Cleap.Tests.REP216.right8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right8
/-- info: 'Cleap.Tests.REP216.right14' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right14
/-- info: 'Cleap.Tests.REP216.right20' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right20
/-- info: 'Cleap.Tests.REP216.right26' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right26
/-- info: 'Cleap.Tests.REP216.right32' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right32
/-- info: 'Cleap.Tests.REP216.right38' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right38
/-- info: 'Cleap.Tests.REP216.right44' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right44
/-- info: 'Cleap.Tests.REP216.refuted2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.refuted2
/-- info: 'Cleap.Tests.REP216.right3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right3
/-- info: 'Cleap.Tests.REP216.right9' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right9
/-- info: 'Cleap.Tests.REP216.right15' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right15
/-- info: 'Cleap.Tests.REP216.right21' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right21
/-- info: 'Cleap.Tests.REP216.right27' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right27
/-- info: 'Cleap.Tests.REP216.right33' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right33
/-- info: 'Cleap.Tests.REP216.right39' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right39
/-- info: 'Cleap.Tests.REP216.right45' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right45
/-- info: 'Cleap.Tests.REP216.refuted3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.refuted3
/-- info: 'Cleap.Tests.REP216.right4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right4
/-- info: 'Cleap.Tests.REP216.right10' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right10
/-- info: 'Cleap.Tests.REP216.right16' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right16
/-- info: 'Cleap.Tests.REP216.right22' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right22
/-- info: 'Cleap.Tests.REP216.right28' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right28
/-- info: 'Cleap.Tests.REP216.right34' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right34
/-- info: 'Cleap.Tests.REP216.right40' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right40
/-- info: 'Cleap.Tests.REP216.right46' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right46
/-- info: 'Cleap.Tests.REP216.refuted4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.refuted4
/-- info: 'Cleap.Tests.REP216.right5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right5
/-- info: 'Cleap.Tests.REP216.right11' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right11
/-- info: 'Cleap.Tests.REP216.right17' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right17
/-- info: 'Cleap.Tests.REP216.right23' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right23
/-- info: 'Cleap.Tests.REP216.right29' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right29
/-- info: 'Cleap.Tests.REP216.right35' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right35
/-- info: 'Cleap.Tests.REP216.right41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right41
/-- info: 'Cleap.Tests.REP216.right47' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.right47
/-- info: 'Cleap.Tests.REP216.refuted5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.refuted5
/-- info: 'Cleap.Tests.REP216.refuted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.refuted
/-- info: 'Cleap.Tests.REP216.all_covered' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.all_covered
/-- info: 'Cleap.Tests.REP216.never' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.never
/-- info: 'Cleap.Tests.REP216.face_never' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.face_never
/-- info: 'Cleap.Tests.REP216.classE_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.classE_eq
/-- info: 'Cleap.Tests.REP216.no_table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.no_table
/-- info: 'Cleap.Tests.REP216.split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.split
/-- info: 'Cleap.Tests.REP216.exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.exact
/-- info: 'Cleap.Tests.REP216.counted' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.counted
/-- info: 'Cleap.Tests.REP216.said' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.said
/-- info: 'Cleap.Tests.REP216.mismatched' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.mismatched
/-- info: 'Cleap.Tests.REP216.one_less' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.one_less
/-- info: 'Cleap.Tests.REP216.other_lists' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.other_lists
/-- info: 'Cleap.Tests.REP216.only_here' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP216.only_here
