import Cleap.Bridge.REP73Absent
import Cleap.Tests.REP61Six

/-!
# Cleap.Tests.REP73Shapes: tables whose extra list is no tail, with a cycle and without one (step REP73)

doc/TASK-LEAN-AFTER-867.md; results in doc/reports/REPORT-REP73.md. This module uses `Cleap.Bridge.REP73Absent` as
another study would.

* **`seven`** (an importing client): what a table for seven fields looks like if its extra list is no tail.
* `round_after`, `round_before`, `round_back`: tables for four fields with a cycle, the fourth field after it or before
  it, and the cycle in the other direction. `in_order`, `in_order_four`: tables without a cycle, for an extra list of
  three and of four fields.
* `blocks`: the listings and the orders of the tables without one field, computed. In one of them two fields are
  exchanged.
* `three_round`: the least case, three fields and nothing outside.
* Controls: no such table has an extra list with one or two fields (`small`), a field inside a cycle (`split`), or an
  extra list that goes round against the cycle (`against`). `present`: with the extra list among the tails one field is
  possible.
-/

namespace Cleap.Tests.REP73Shapes

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Gap
open Cleap.Tests.REP61Six (a b c d four four_digits)

attribute [-instance] Fin.instLinearOrderPackage

/-- **Seven fields.** The extra list has three fields or more. If it has four, the pairs run along one listing. If it
has three, either they do, or the three are a cycle and a block in the listing of the others. -/
theorem seven {ws : List (List (Fin 7))} {w : List (Fin 7)} (h : Missing ws (digits 7) w) :
    3 ≤ w.length ∧ (Ordered ws (digits 7) w (arrange ws (digits 7)) ∨
      w.length = 3 ∧ ∃ p a b c q, w.Perm [a, b, c] ∧ Block ws (digits 7) p a b c q) := by
  have hn : (digits 7).Nodup := List.nodup_finRange 7
  refine ⟨h.three hn (by decide), (h.shape hn (by decide)).imp id ?_⟩
  rintro ⟨a, b, c, hp, hb⟩
  exact ⟨hp.length_eq, _, a, b, c, _, hp, hb⟩

/-! ## Tables for four fields -/

/-- Take the members of one list out of another. Nothing may be missing or left. The core library's check for
rearrangements is proved with the axiom of choice. -/
def rearranged {β : Type} [BEq β] : List β → List β → Bool
  | [], l => l.isEmpty
  | x :: k, l => l.contains x && rearranged k (l.erase x)

theorem take_out {β : Type} [BEq β] [LawfulBEq β] {v : β} : ∀ {l : List β}, v ∈ l → l.Perm (v :: l.erase v)
  | x :: l, h => by
    rw [List.erase_cons]
    cases e : x == v with
    | true => rw [ite_eq_left rfl, eq_of_beq e]
    | false =>
      rw [ite_eq_right Bool.false_ne_true]
      have h := (List.mem_cons.mp h).resolve_left (Ne.symm (beq_eq_false_iff_ne.mp e))
      exact ((take_out h).cons x).trans (.swap v x _)

theorem rearranged_sound {β : Type} [BEq β] [LawfulBEq β] : ∀ {k l : List β}, rearranged k l = true → k.Perm l
  | [], [], _ => .refl _
  | x :: k, l, h => by
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    exact ((rearranged_sound h₂).cons x).trans (take_out (List.contains_iff_mem.mp h₁)).symm

/-- The equations, checked. -/
def check {n : Nat} (ws : List (List (Fin n))) (w : List (Fin n)) : Bool :=
  !ws.contains w && ws.contains [] && ws.all (fun v => decide v.Nodup) && decide w.Nodup &&
    (digits n).all fun m => rearranged (ws.map (without m))
      (without m w :: seqs (without m (digits n)) (digits n).length)

theorem check_sound {n : Nat} {ws : List (List (Fin n))} {w : List (Fin n)} (h : check ws w = true) :
    Missing ws (digits n) w := by
  unfold check at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := h
  refine ⟨fun hw => ?_, List.contains_iff_mem.mp h₂, fun v hv => of_decide_eq_true (List.all_eq_true.mp h₃ v hv),
    fun _ _ x _ => List.mem_finRange x, of_decide_eq_true h₄, fun x _ => List.mem_finRange x,
    fun m hm => rearranged_sound (List.all_eq_true.mp h₅ m hm)⟩
  rw [List.contains_iff_mem.mpr hw] at h₁
  cases h₁

/-- The cycle `a, b, c`, and `d` after all three. -/
abbrev after : List (List (Fin 4)) := [[], [a, b], [c, a], [b, c], [b, a, c], [a, c, b], [a, d], [c, d], [d, a, c],
  [d, c, b], [d, b, a], [b, d], [a, d, b, c], [b, d, c, a], [a, b, c, d], [c, b, a, d], [c, d, a, b]]

/-- The cycle `a, b, c`, and `d` before all three. -/
abbrev before : List (List (Fin 4)) := [[], [a, b], [c, a], [b, c], [b, a, c], [a, c, b], [d, a], [d, b], [b, a, d],
  [d, c], [a, c, d], [b, c, d, a], [a, b, d, c], [c, b, d], [c, a, d, b], [d, a, b, c], [d, c, b, a]]

/-- `b` and `c` exchanged. -/
def turned (x : Fin 4) : Fin 4 := if x = b then c else if x = c then b else x

/-- No cycle, and `a, b, c` is no tail. -/
abbrev straight : List (List (Fin 4)) := [[], [a, b], [a, c], [a, d], [b, c], [b, a, c], [c, a, b], [b, d],
  [d, b, a], [c, d], [d, c, a], [a, b, d, c], [a, c, d, b], [d, a, b, c], [d, c, b], [b, c, a, d], [c, b, d, a]]

/-- No cycle, and `a, b, c, d` is no tail. -/
abbrev straight_four : List (List (Fin 4)) := [[], [a, b], [a, c], [a, d], [b, c], [c, b, a], [b, d], [d, b, a],
  [c, d], [d, c, a], [d, c, b], [b, a, c, d], [b, c, d, a], [a, b, d, c], [d, a, b, c], [a, c, b, d], [c, a, d, b]]

theorem round_after : Missing after (digits 4) [a, b, c] ∧ Cycle after a b c :=
  ⟨check_sound (by decide +kernel), by decide +kernel⟩

theorem round_before : Missing before (digits 4) [a, b, c] ∧ Cycle before a b c :=
  ⟨check_sound (by decide +kernel), by decide +kernel⟩

/-- **The other direction**: the cycle is `a, c, b`, and so is the extra list. -/
theorem round_back : Missing (after.map (List.map turned)) (digits 4) [a, c, b] ∧
    Cycle (after.map (List.map turned)) a c b ∧ ¬ Cycle (after.map (List.map turned)) a b c :=
  ⟨check_sound (by decide +kernel), by decide +kernel⟩

/-- **Without a cycle** the pairs run along one listing. -/
theorem in_order : Missing straight (digits 4) [a, b, c] ∧ Ordered straight (digits 4) [a, b, c] [a, b, c, d] :=
  ⟨check_sound (by decide +kernel), .refl _, by decide +kernel⟩

/-- So they do for an extra list with all four fields, where no cycle is possible. -/
theorem in_order_four : Missing straight_four (digits 4) [a, b, c, d] ∧
    Ordered straight_four (digits 4) [a, b, c, d] [a, b, c, d] :=
  ⟨check_sound (by decide +kernel), .refl _, by decide +kernel⟩

/-- **The orders of the tables without one field**, computed by `arrange` of step REP61. Without `b` the fields `a` and
`c` are exchanged. No order of all four fields gives these three. -/
theorem blocks : Block after (digits 4) [] a b c [d] ∧ Block before (digits 4) [d] a b c [] ∧
    arrange (keep [b, c, d] after) [b, c, d] = [b, c, d] ∧ arrange (keep [a, c, d] after) [a, c, d] = [c, a, d] ∧
    arrange (keep [a, b, d] after) [a, b, d] = [a, b, d] ∧
    ¬ ∃ ys ∈ seqs (digits 4) 4, without a ys = [b, c, d] ∧ without b ys = [c, a, d] ∧ without c ys = [a, b, d] :=
  ⟨⟨.refl _, by decide +kernel⟩, ⟨rearranged_sound (by decide +kernel), by decide +kernel⟩, by decide +kernel⟩

/-- **Three fields and nothing outside.** Each table without a field has one pair. -/
theorem three_round : let ws : List (List (Fin 3)) := [[], [0, 1], [2, 0], [1, 2], [1, 0, 2], [0, 2, 1]]
    Missing ws (digits 3) [0, 1, 2] ∧ Block ws (digits 3) [] 0 1 2 [] :=
  ⟨check_sound (by decide +kernel), .refl _, by decide +kernel⟩

/-! ## Controls -/

/-- **No extra list with one or two fields**, if it isn't a tail. -/
theorem small (ws : List (List (Fin 4))) : ¬ Missing ws (digits 4) [a] ∧ ¬ Missing ws (digits 4) [a, b] :=
  ⟨fun h => absurd (h.three four_digits.1 (by decide)) (by decide),
    fun h => absurd (h.three four_digits.1 (by decide)) (by decide)⟩

/-- **If it is a tail, it can have one field.** The equations hold for a tight table and the tail `a` more. So the
hypothesis that `w` is no tail is needed. -/
theorem present : (∀ m ∈ digits 4, (([a] :: four).map (without m)).Perm
      (without m [a] :: seqs (without m (digits 4)) (digits 4).length)) ∧ check ([a] :: four) [a] = false :=
  ⟨fun m hm => rearranged_sound (List.all_eq_true.mp
    (by decide +kernel : ((digits 4).all fun m => rearranged (([a] :: four).map (without m))
      (without m [a] :: seqs (without m (digits 4)) (digits 4).length)) = true) m hm), by decide +kernel⟩

/-- **No field lies inside the cycle.** `d` can't come after `a` and before `b`. -/
theorem split {ws : List (List (Fin 4))} {w : List (Fin 4)} (h : Missing ws (digits 4) w) (hc : Cycle ws a b c) :
    ¬ ([a, d] ∈ ws ∧ [d, b] ∈ ws) := fun ⟨h₁, h₂⟩ => by
  have hn := four_digits.1
  have hd : d ∉ w := fun hd => absurd ((h.cycle_only hn (by decide) hc).mem_iff.mp hd) (by decide)
  rcases h.outside hn (by decide) hc (List.mem_finRange d) hd with ⟨h₃, _, _⟩ | ⟨_, h₃, _⟩
  · exact (h.one_way hn (by decide) (List.mem_finRange a) (List.mem_finRange d) (by decide)).2 ⟨h₁, h₃⟩
  · exact (h.one_way hn (by decide) (List.mem_finRange b) (List.mem_finRange d) (by decide)).2 ⟨h₃, h₂⟩

/-- **The extra list doesn't go against the cycle.** For the tables above the equations fail then. -/
theorem against {ws : List (List (Fin 4))} (hc : Cycle ws a b c) : ¬ Missing ws (digits 4) [c, b, a] := fun h =>
  absurd (h.turn four_digits.1 (by decide) hc) (by decide)

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP73Shapes.seven' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms seven
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Gap.Missing.face' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Missing.face
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Gap.Missing.turn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Missing.turn
/-- info: 'Cleap.Tests.REP73Shapes.split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms split
/-- info: 'Cleap.Tests.REP73Shapes.round_back' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms round_back
/-- info: 'Cleap.Tests.REP73Shapes.blocks' depends on axioms: [propext] -/
#guard_msgs in #print axioms blocks

end Cleap.Tests.REP73Shapes
