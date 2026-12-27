import Cleap.Bridge.REP84Faces
import Cleap.Tests.REP61Six

/-!
# Cleap.Tests.REP84Supports: two tails too many, seen on fewer fields (step REP84)

doc/TASK-LEAN-AFTER-928.md; results in doc/reports/REPORT-REP84.md. This module uses `Cleap.Bridge.REP84Faces` as
another study would.

* **`seven`** (an importing client): the seven faces of a table for seven fields with two tails too many.
* `same_fields`, `disjoint`, `nested`, `overlapping`, `with_empty`, `both_empty`, `twice`, `all_tight`: two lists of
  each kind added to the table of step REP46 for four fields, and what is left of them on each choice of three fields.
* **`absent`**: a table with two tails too many that has neither of the two lists. No tail of it can be left out.
* `other_two`: for four fields a tail can be left out that is neither of the two. So five in `erase_iff` can't be less.
* `last_empty`: the empty tail is in the surplus, all demands are met without it, and still it has to stay.
* `short`, `damaged`: a table that lacks a demand, and tails that are shortened instead of left out.
-/

namespace Cleap.Tests.REP84Supports

open Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest
open Cleap.Trace.Obs.FieldsEnv.Extra (OneMore extra take_out)
open Cleap.Tests.REP61Six (a b c d four four_tight four_digits)

attribute [-instance] Fin.instLinearOrderPackage

/-- Seven fields and two lists. Where a field is in both, the other six have a tight table. -/
theorem seven {ws : List (List (Fin 7))} {p q : List (Fin 7)} (h : Surplus ws (digits 7) [p, q]) (ho : [] ∈ ws) :
    ws.length = 1959 ∧ ∀ x, let ys := without x (digits 7)
      let vs := keep ys ws
      (x ∈ p → x ∈ q → Tight vs ys) ∧ (x ∈ p → x ∉ q → OneMore vs ys ∧ extra vs ys = q) ∧
        (x ∉ p → x ∈ q → OneMore vs ys ∧ extra vs ys = p) ∧ (x ∉ p → x ∉ q → Surplus vs ys [p, q]) :=
  have hn : (digits 7).Nodup := List.nodup_finRange 7
  ⟨(h.size hn (by decide)).trans (congrArg (· + 2) (by decide +kernel : low (digits 7).length = 1957)),
    fun x => faces h hn (by decide) ho
    (fun y _ => List.mem_finRange y) (fun y _ => List.mem_finRange y) (List.mem_finRange x)⟩

/-! ## Two lists added -/

theorem four_none : Surplus four (digits 4) [] := ((tight_iff_none four_digits.1 four_digits.2).mp four_tight).1

/-- The table with two tails more. -/
theorem added (p q : List (Fin 4)) (hp : p.Nodup) (hq : q.Nodup) : Surplus (p :: q :: four) (digits 4) [p, q] :=
  (four_none.cons hq fun x _ => List.mem_finRange x).cons hp fun x _ => List.mem_finRange x

/-- The surplus of the four faces: without `a`, without `b`, without `c`, without `d`. -/
def left (p q : List (Fin 4)) : List (List (List (Fin 4))) := (digits 4).map fun x => keep (without x (digits 4)) [p, q]

/-- What `left` says is right, for any two lists. -/
theorem left_right (p q : List (Fin 4)) (hp : p.Nodup) (hq : q.Nodup) (x : Fin 4) :
    let ys := without x (digits 4)
    Surplus (keep ys (p :: q :: four)) ys (keep ys [p, q]) ∧
      (keep ys (p :: q :: four)).length = 5 + (keep ys [p, q]).length := by
  have hy : ∀ x : Fin 4, 2 ≤ (without x (digits 4)).length ∧ low (without x (digits 4)).length = 5 := by decide +kernel
  have hn : (without x (digits 4)).Nodup := four_digits.1.sublist List.filter_sublist
  have h := (added p q hp hq).keep four_digits.1 hn fun y _ => List.mem_finRange y
  exact ⟨h, (h.size hn (hy x).1).trans (by rw [(hy x).2])⟩

/-- The same two fields: two faces are tight, and two have both lists. -/
theorem same_fields : left [a, b] [b, a] = [[], [], [[a, b], [b, a]], [[a, b], [b, a]]] := by decide +kernel
/-- No field in common: no face is tight. -/
theorem disjoint : left [a, b] [c, d] = [[[c, d]], [[c, d]], [[a, b]], [[a, b]]] := by decide +kernel
/-- One in the other. -/
theorem nested : left [b] [a, b, c] = [[[b]], [], [[b]], [[b], [a, b, c]]] := by decide +kernel
/-- One field in common, and one that neither has. -/
theorem overlapping : left [a, b] [b, c] = [[[b, c]], [], [[a, b]], [[a, b], [b, c]]] := by decide +kernel
/-- The empty list is left on every face. -/
theorem with_empty : left [] [a, b, c, d] = [[[]], [[]], [[]], [[]]] := by decide +kernel
theorem both_empty : left [] [] = [[[], []], [[], []], [[], []], [[], []]] := by decide +kernel
/-- The same list twice counts twice. -/
theorem twice : left [a, b, c] [a, b, c] = [[], [], [], [[a, b, c], [a, b, c]]] := by decide +kernel
/-- Two lists with all fields: every face is tight, and the table isn't. -/
theorem all_tight : left [a, b, c, d] [d, c, b, a] = [[], [], [], []] ∧
    ¬ Tight ([a, b, c, d] :: [d, c, b, a] :: four) (digits 4) :=
  ⟨by decide +kernel, fun h => absurd ((tight_iff four_digits.1 four_digits.2).mp h).2 (by decide +kernel)⟩

/-! ## A table without the two lists -/

/-- Take the members of one list out of the other. -/
def uses {β : Type} [BEq β] : List β → List β → Bool
  | [], r => r.isEmpty
  | x :: l, r => r.contains x && uses l (r.erase x)

theorem uses_perm {β : Type} [BEq β] [LawfulBEq β] : ∀ {l r : List β}, uses l r = true → l.Perm r
  | [], [], _ => .refl _
  | x :: l, r, h => by
    obtain ⟨hx, h⟩ := Bool.and_eq_true_iff.mp h
    exact ((uses_perm h).cons x).trans (take_out (List.contains_iff_mem.mp hx)).symm

/-- The definition, checked. -/
theorem surplus_of {ws rs : List (List (Fin 4))} (hn : ∀ w ∈ ws, w.Nodup)
    (h : ∀ m ∈ digits 4, uses (ws.map (without m)) (rs.map (without m) ++ Extra.targets (digits 4) m) = true) :
    Surplus ws (digits 4) rs := ⟨hn, fun _ _ x _ => List.mem_finRange x, fun m hm => uses_perm (h m hm)⟩

/-- Eighteen tails. A solver found them. -/
abbrev table : List (List (Fin 4)) := [[], [b, a], [b, c], [c, a], [d, a], [d, b], [d, c], [a, c, b], [a, d, b],
  [b, d, a], [c, a, d], [c, b, d], [d, a, c], [a, b, c, d], [b, a, d, c], [c, d, b, a], [d, b, c, a], [d, c, a, b]]

theorem table_surplus : Surplus table (digits 4) [[d, b, a], [d, c, a]] :=
  surplus_of (by decide +kernel) (by decide +kernel)

/-- **Neither of the two lists is in this table**, and no tail of it can be left out. Without `a` and without `d` it is
tight. -/
theorem absent : [d, b, a] ∉ table ∧ [d, c, a] ∉ table ∧
    (∀ v ∈ table, ¬ ∀ m ∈ digits 4, ∀ u ∈ Extra.targets (digits 4) m, u ∈ (table.erase v).map (without m)) ∧
    ∀ x ∈ [a, d], Tight (keep (without x (digits 4)) table) (without x (digits 4)) := by
  refine ⟨by decide +kernel, by decide +kernel, fun v hv h => ?_, fun x hx => ?_⟩
  · have e := (table_surplus.free_iff four_digits.1 hv).mp h
    exact absurd e ((by decide +kernel : ∀ v ∈ table, ¬ ∀ m ∈ digits 4, ∃ r ∈ [[d, b, a], [d, c, a]],
      without m r = without m v) v hv)
  · have h₂ : ∀ x ∈ [a, d], 2 ≤ (without x (digits 4)).length := by decide +kernel
    exact (face_tight table_surplus four_digits.1 List.mem_cons_self (fun _ _ y _ => List.mem_finRange y) (h₂ x hx)).mpr
      ((by decide +kernel : ∀ x ∈ [a, d], ∀ r ∈ [[d, b, a], [d, c, a]], x ∈ r) x hx)

/-! ## Controls -/

/-- **Four fields are too few for `erase_iff`**: the tail that is left out isn't one of the two lists. The surplus can
be written with two pairs of lists. -/
theorem other_two : let ws := [a, b, d, c] :: [b, a, c, d] :: four
    Surplus ws (digits 4) [[a, b, c, d], [b, a, d, c]] ∧ [a, b, d, c] ∈ ws ∧
      ∀ m ∈ digits 4, ∀ u ∈ Extra.targets (digits 4) m, u ∈ (ws.erase [a, b, d, c]).map (without m) :=
  ⟨surplus_of (by decide +kernel) (by decide +kernel), List.mem_cons_self, by decide +kernel⟩

/-- **The empty tail has to stay**, though it is in the surplus and all demands are met without it. The table is the one
of step REP46, with the tail `d` in place of the empty one, and the empty one and `c` more. -/
theorem last_empty : ∃ ws : List (List (Fin 4)), Surplus ws (digits 4) [[]] ∧ [] ∈ ws ∧
    (∀ m ∈ digits 4, ∀ u ∈ Extra.targets (digits 4) m, u ∈ (ws.erase []).map (without m)) ∧
    ¬ Passes (ws.erase []) (wanted (digits 4)) (digits 4) := by
  refine ⟨[[], [a], [b], [c], [d], [a, b, c], [c, b, a], [a, b, d], [d, b, a], [c, b, d], [d, b, c], [a, c, d],
    [d, c, a], [b, c, a, d], [b, d, a, c], [c, d, a, b], [a, d, c, b]], ?_, List.mem_cons_self, by decide +kernel,
    fun h => absurd h.1 (by decide +kernel)⟩
  exact surplus_of (by decide +kernel) (by decide +kernel)

/-- A table that lacks a demand has no surplus of any kind. -/
theorem short (rs : List (List (Fin 4))) : ¬ Surplus (four.eraseIdx 5) (digits 4) rs := fun h => by
  have onto : ∀ m ∈ digits 4, ∀ u ∈ Extra.targets (digits 4) m, u ∈ (four.eraseIdx 5).map (without m) :=
    fun m hm u hu => (h.all m hm).mem_iff.mpr (List.mem_append_right _ hu)
  exact absurd onto (by decide +kernel)

/-- **Tails must be left out whole.** With `d` erased from all of them instead, two more tails are there than the
surplus says. -/
theorem damaged : let ws := [a, b, c] :: [b, d] :: four
    (keep [a, b, c] ws).length = 5 + 1 ∧ (ws.map (without d)).length = 5 + 13 := by decide +kernel

/-- info: 'Cleap.Tests.REP84Supports.seven' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms seven
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.erase_passes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms erase_passes
/-- info: 'Cleap.Tests.REP84Supports.absent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms absent

end Cleap.Tests.REP84Supports
