import Cleap.Tests.REP158Common

/-!
# Cleap.Tests.REP158Short: two absent lists with the same three fields come down to one search on six fields (step REP158)

doc/TASK-LEAN-AFTER-1379.md; doc/NOTE-LEAN-1379-FACES.md; results in doc/reports/REPORT-REP158.md.

* `code`: the twenty digits of the one arrangement of six fields that has to be searched. **`Excluded`**: what step REP160 has to prove
  about it. It is the only premise here.
* **`fits`** (finite): each of the twelve arrangements has the words of `code`, for three of the four other fields and names for them.
* **`no_same`**: so no table for seven fields has the empty list and two absent lists with the same three fields as its extra lists.
* Controls. `three`: for three fields there is such a table, with `0 1 2` and `2 1 0`. `one_way`: with the three fields in one fixed order
  only some of the twelve fit. `other`: with one digit changed none fits.
-/

namespace Cleap.Tests.REP158

set_option maxRecDepth 100000

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Bij Reuse Cleap.Tests.REP111Empty
open Absent (Word pos)
open Rest (With₀ orders)

/-- The arrangement, as in the note: `x3453453503453513524`. The digit 6 is its `x`. -/
def short : List Nat := [6, 3, 4, 5, 3, 4, 5, 3, 5, 0, 3, 4, 5, 3, 5, 1, 3, 5, 2, 4]

/-- **What step REP160 has to prove**: no table for six fields has this arrangement if its extra lists are the empty one, `0 1 2` and
`2 1 0`, and the last two are absent. -/
def Excluded : Prop := ∀ ws : List Word, With₀ ws (List.range 6) [0, 1, 2] [2, 1, 0] → ¬ ∀ w ∈ words short, w ∈ ws

/-- The four orders that are tails in any case. -/
def four : List Word := [[0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1]]

/-- A field to leave out, and an order of the others that begins with `0 1 2`. -/
def outsides : List (Nat × List Nat) := [3, 4, 5, 6].flatMap fun d => orders.map fun o =>
  (d, [0, 1, 2] ++ o.map fun i => (without d [3, 4, 5, 6]).getD i 0)

/-- Whether the words of these digits are there under the names `ys`. -/
def fit (digits ys : List Nat) (J : Nat) : Bool := (words digits).all fun w =>
  let v := w.map fun i => ys.getD i 0
  four.contains v || (Nat.beq v.length 3 && (v.all fun x => Nat.blt x 7) && J.testBit (REP111Empty.code v))

/-- **Each of the twelve arrangements has the words**, for some choice. -/
theorem fits : joint.all (fun J => outsides.any fun c => fit short c.2 J) = true := by decide +kernel

/-- The outsides are what they should be. -/
theorem outside_ok : ∀ c ∈ outsides, c.1 ∉ [0, 1, 2] ∧ c.1 ∈ List.range 7 ∧ c.2.Nodup ∧ (∀ x ∈ List.range 7, x ∈ c.2 ↔ x ≠ c.1) ∧
    (∀ x ∈ c.2, x ∈ List.range 7) ∧ [0, 1, 2].map (fun x => pos x c.2) = [0, 1, 2] ∧ [2, 1, 0].map (fun x => pos x c.2) = [2, 1, 0] ∧
    ∀ i ∈ List.range 6, c.2.getD i 0 ∈ c.2 ∧ pos (c.2.getD i 0) c.2 = i := by decide +kernel

theorem words_small : ∀ w ∈ words short, ∀ x ∈ w, x ∈ List.range 6 := by decide +kernel

/-- **With the names `0 1 2` for one list.** -/
theorem named (no : Excluded) {ws : List Word} {q : Word} (T : With₀ ws (List.range 7) [0, 1, 2] q) (hl : q.length = 3)
    (same : ∀ x, x ∈ [0, 1, 2] ↔ x ∈ q) : False := by
  have lt : ∀ x ∈ q, x < 3 := fun x hx => (by decide : ∀ x ∈ [0, 1, 2], x < 3) x ((same x).mpr hx)
  obtain ⟨rfl, h₄⟩ := Rest.reverse_of T (by decide) hl lt
  refine arranged T (fun x hx => ?_) fun J hJ h => ?_
  · have := (by decide : ∀ x ∈ List.range 3, x ∈ [0, 1, 2]) x (List.mem_range.mpr hx)
    exact ⟨this, (same x).mp this⟩
  obtain ⟨⟨d, ys⟩, hc, hf⟩ := List.any_eq_true.mp (List.all_eq_true.mp fits J hJ)
  obtain ⟨hd, md, hy, iy, oy, e₁, e₂, at_⟩ := outside_ok _ hc
  dsimp only at hd md hy iy oy e₁ e₂ at_ hf
  have U := T.face_of (nodup_range 7) hd fun h => hd ((same d).mpr h)
  have P : ys.Perm (without d (List.range 7)) := Extra.same_perm ((nodup_range 7).sublist List.filter_sublist) hy fun x =>
    ⟨fun hx => mem_without.mpr ⟨oy x hx, (iy x (oy x hx)).mp hx⟩, fun hx => (iy x (mem_without.mp hx).1).mpr (mem_without.mp hx).2⟩
  have len : (without d (List.range 7)).length = 6 := Nat.succ.inj (without_length (nodup_range 7) md)
  have V := U.listed ((nodup_range 7).sublist List.filter_sublist) P len
  rw [e₁, e₂] at V
  refine no _ V fun w hw => List.mem_map.mpr ⟨w.map fun i => ys.getD i 0, mem_keep.mpr ⟨?_, fun x hx => ?_⟩, ?_⟩
  · have hf := List.all_eq_true.mp hf w hw
    rcases Bool.or_eq_true_iff.mp hf with hf | hf
    · exact h₄ _ (List.contains_iff_mem.mp hf)
    · obtain ⟨hf, b⟩ := Bool.and_eq_true_iff.mp hf
      obtain ⟨l, a⟩ := Bool.and_eq_true_iff.mp hf
      exact h _ ⟨Nat.eq_of_beq_eq_true l, fun x hx => Nat.blt_eq.mp (List.all_eq_true.mp a x hx)⟩ b
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact P.mem_iff.mp (at_ i (words_small w hw i hi)).1
  · rw [List.map_map]
    exact (List.map_congr_left fun i hi => (at_ i (words_small w hw i hi)).2).trans (List.map_id w)

/-- **No table for seven fields has the empty list and two absent lists with the same three fields as its extra lists**, if step REP160
excludes the one arrangement. -/
theorem no_same (no : Excluded) {α : Type} [DecidableEq α] {ws : List (List α)} {xs p q : List α} (h : With₀ ws xs p q)
    (hx : xs.Nodup) (h₇ : xs.length = 7) (hp : p.length = 3) (hq : q.length = 3) (same : ∀ x, x ∈ p ↔ x ∈ q) : False := by
  obtain ⟨np, op⟩ := h.clean p (.head _)
  let es := xs.filter fun x => !decide (x ∈ p)
  have me {x : α} : x ∈ es ↔ x ∈ xs ∧ x ∉ p := by
    show x ∈ xs.filter _ ↔ _
    rw [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
  have P : (p ++ es).Perm xs := Extra.same_perm hx (List.nodup_append.mpr ⟨np, hx.sublist List.filter_sublist, fun x hx y hy e =>
    (me.mp hy).2 (e ▸ hx)⟩) fun x => by
      rw [List.mem_append, me]
      exact ⟨fun h => h.elim (op x) And.left, fun h => (Decidable.em (x ∈ p)).imp_right fun n => ⟨h, n⟩⟩
  have T := h.listed hx P h₇
  have e : p.map (fun x => pos x (p ++ es)) = [0, 1, 2] := by
    match p, hp with
    | [a, b, c], _ =>
      have l := Absent.pos_list (s := 0) (P.nodup_iff.mpr hx)
      rw [P.length_eq, h₇] at l
      have l := congrArg (List.take 3) l
      simp only [List.cons_append, List.map_cons, List.take, Nat.zero_add] at l
      exact l
  have same' : ∀ x, x ∈ p.map (fun x => pos x (p ++ es)) ↔ x ∈ q.map (fun x => pos x (p ++ es)) := fun x => by
    rw [List.mem_map, List.mem_map]
    exact exists_congr fun y => and_congr (same y) Iff.rfl
  rw [e] at T same'
  exact named no T ((List.length_map _).trans hq) same'

/-! ## Controls -/

/-- **For three fields there is such a table.** Its two absent lists are `0 1 2` and `2 1 0`. -/
theorem three : With₀ ([[], [0], [1], [2]] ++ four) (List.range 3) [0, 1, 2] [2, 1, 0] :=
  ⟨⟨by decide, by decide, (by decide +kernel : Support.Glued _ _ _)⟩, by decide, by decide, by decide⟩

/-- **The names matter**: with `3 4 5` in this order only some of the twelve fit. -/
theorem one_way : (joint.filter fun J => fit short [0, 1, 2, 3, 4, 5] J).length = 1 := by decide +kernel

/-- **With one digit changed none fits.** -/
theorem other : (joint.all fun J => outsides.all fun c => !fit (short.set 1 4) c.2 J) = true := by decide +kernel

end Cleap.Tests.REP158

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.With₀.listed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.With₀.listed
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.With₀.face_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.With₀.face_of
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Surplus.served' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Surplus.served
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.there_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.there_cons
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.is_cases' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.is_cases
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.demands' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.demands
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.mem_orders' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.mem_orders
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.reverse_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.reverse_of
/-- info: 'Cleap.Tests.REP158.some_side' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP158.some_side
/-- info: 'Cleap.Tests.REP158.agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP158.agree
/-- info: 'Cleap.Tests.REP158.joint_all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP158.joint_all
/-- info: 'Cleap.Tests.REP158.arranged' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP158.arranged
/-- info: 'Cleap.Tests.REP158.joint_each' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP158.joint_each
/-- info: 'Cleap.Tests.REP158.joint_size' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP158.joint_size
/-- info: 'Cleap.Tests.REP158.triples₆_count' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP158.triples₆_count
/-- info: 'Cleap.Tests.REP158.fits' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP158.fits
/-- info: 'Cleap.Tests.REP158.outside_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP158.outside_ok
/-- info: 'Cleap.Tests.REP158.words_small' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP158.words_small
/-- info: 'Cleap.Tests.REP158.named' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP158.named
/-- info: 'Cleap.Tests.REP158.no_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP158.no_same
/-- info: 'Cleap.Tests.REP158.three' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP158.three
/-- info: 'Cleap.Tests.REP158.one_way' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP158.one_way
/-- info: 'Cleap.Tests.REP158.other' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP158.other
