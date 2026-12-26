import Cleap.Bridge.REP61Tight
import Cleap.Tests.REP53Six

/-!
# Cleap.Tests.REP61Six: the structure of the tables for four and six fields (step REP61)

doc/TASK-LEAN-AFTER-811.md; results in doc/reports/REPORT-REP61.md. This module uses `Cleap.Bridge.REP61Tight` as
another study would.

* `four_order`, **`four_normal`**: the table of step REP46 for four fields has the order `c, b, d, a`. Renamed, its
  pairs run along `a, b, c, d`, and the renaming back gives the table again.
* **`six_parts`**: the 326 tails of step REP53 hold a table of the least size for each part of the six fields.
* **`one_table_iff`** (an importing client): these 326 tails alone give 1,099 orders that decide every client, for any
  six bits in any nesting. The tables for five fields and fewer aren't used.
* Controls: a cycle of three pairs (`no_cycle`, `cycle_fails`), a table without the empty tail (`empty_needed`), one
  field (`one_field`), a field erased instead of whole tails left out (`erased`), wrong tables (`wrong`).
-/

namespace Cleap.Tests.REP61Six

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv
open Cleap.Tests.REP53Six (six Six Piece env f₁ f₂ f₃ both)

attribute [-instance] Fin.instLinearOrderPackage

/-! ## Four fields -/

section Four

abbrev a : Fin 4 := 0
abbrev b : Fin 4 := 1
abbrev c : Fin 4 := 2
abbrev d : Fin 4 := 3

/-- The tails of step REP46 for four fields. -/
abbrev four : List (List (Fin 4)) := REP46Five.candidate 4

theorem four_digits : (digits 4).Nodup ∧ 2 ≤ (digits 4).length := ⟨List.nodup_finRange 4, by decide⟩

theorem four_tight : Tight four (digits 4) := (tight_quick four_digits.1 four_digits.2).mpr (by decide +kernel)

/-- The order of the table isn't that of the alphabet. -/
theorem four_order : arrange four (digits 4) = [c, b, d, a] ∧ Runs four [c, b, d, a] ∧ ¬ Runs four (digits 4) := by
  decide +kernel

/-- **The normal form, computed.** -/
theorem four_normal : normal four (digits 4) = [[], [b, d], [b, c], [a, d], [a, b], [a, c], [c, d], [d, b, a],
      [d, c, b], [d, c, a], [c, b, a], [b, d, a, c], [b, c, a, d], [a, d, b, c], [a, c, b, d], [c, d, a, b]] ∧
    (digits 4).map (rename four (digits 4)) = [d, b, a, c] ∧ (digits 4).map (unname four (digits 4)) = [c, b, d, a] ∧
    (normal four (digits 4)).map (List.map (unname four (digits 4))) = four := by decide +kernel

/-- It is tight, and its pairs run along `a, b, c, d`. The theorem says so. -/
theorem four_normal_tight : Tight (normal four (digits 4)) (digits 4) ∧ Runs (normal four (digits 4)) (digits 4) :=
  have h := normalize four_digits.1 four_tight
  ⟨h.1, h.2.1⟩

/-- No other listing of the four fields does. -/
theorem four_unique {ys : List (Fin 4)} (hp : [c, b, d, a].Perm ys) (h : Runs four ys) : ys = [c, b, d, a] :=
  (four_tight.runs_unique hp (fun y _ => List.mem_finRange y) four_order.2.1 h).symm

end Four

/-! ## Six fields -/

section Parts

theorem six_digits : (digits 6).Nodup ∧ 2 ≤ (digits 6).length := ⟨List.nodup_finRange 6, by decide⟩

theorem six_tight : Tight six (digits 6) :=
  (tight_iff six_digits.1 six_digits.2).mpr ⟨REP53Six.six_wanted, by decide +kernel⟩

/-- It is in normal form already. -/
theorem six_runs : Runs six (digits 6) := by decide +kernel

/-- **Each part of the fields has a table of the least size in it**: the tails over that part. -/
theorem six_parts {ys : List (Fin 6)} (hy : ys.Nodup) (h₂ : 2 ≤ ys.length) :
    Passes (keep ys six) (wanted ys) ys ∧ (keep ys six).length = low ys.length :=
  have h := (tight_iff hy h₂).mp (six_tight.keep fun y _ => List.mem_finRange y)
  ⟨h.1, Nat.le_antisymm h.2 (h.1.length hy)⟩

/-- Some of them, computed. -/
theorem six_parts_some : (keep [0, 1, 3, 4, 5] six).length = 65 ∧ (keep [1, 2, 4, 5] six).length = 16 ∧
    keep [0, 3, 5] six = [[], [0, 3], [0, 5], [3, 5], [5, 3, 0]] ∧ keep [4, 2] six = [[], [2, 4]] := by decide +kernel

end Parts

section Client

variable {c : Ty} {d : Tm [] c} {e e' : Tm [.shared c] .bit}

/-- The table for the fields of a type. -/
def tableOf (h : (Leaf.all c).length = 6) : List (List (Leaf c)) :=
  six.map (List.map fun i => (Leaf.all c).get (i.cast h.symm))

theorem tableOf_tight (h : (Leaf.all c).length = 6) : Tight (tableOf h) (Leaf.all c) := by
  have inj : ∀ i j : Fin 6, (Leaf.all c).get (i.cast h.symm) = (Leaf.all c).get (j.cast h.symm) → i = j := fun i j e =>
    Fin.ext (show (i.cast h.symm).val = (j.cast h.symm).val from congrArg Fin.val (get_inj (nodup_all c) _ _ e))
  refine (six_tight.map inj).congr fun x => ⟨fun _ => x.mem_all, fun hx => ?_⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem hx
  exact List.mem_map.mpr ⟨i.cast h, List.mem_finRange _, rfl⟩

/-- **1,099 orders from one table decide every client** that shares the result of a piece, for any six bits. -/
theorem one_table_iff (h : (Leaf.all c).length = 6) : (oneTable (tableOf h)).length = 1099 ∧
    ((∀ o ∈ oneTable (tableOf h), SameOn d e e' (order o.1 o.2)) ↔
      ∀ {b : Ty} (t : Tm [.shared .bit, .shared c] b), Agree (.letS d (.letS e t)) (.letS d (.letS e' t))) := by
  refine ⟨?_, enough (oneTable_meets (tableOf_tight h))⟩
  have h' : total low 6 = 1099 := by decide +kernel
  rw [oneTable_length (tableOf_tight h), h, h']

/-- The same, computed for given programs. -/
def decides (d : Tm [] Six) (e e' : Piece) : Bool :=
  (oneTable (tableOf (c := Six) rfl)).all fun o => sameWhole d e e' o.1 o.2

/-- **A positive and an adverse pair** of step REP53: two fields with one coin can be asked for in either order, and two
with a coin each can't. -/
theorem pairs : decides env (both f₁ f₂) (both f₂ f₁) = true ∧ decides env (both f₂ f₃) (both f₃ f₂) = false := by
  decide +kernel

end Client

/-! ## Controls -/

section Controls

/-- **No tight table has a cycle**, whatever its fields are. -/
theorem no_cycle {ws : List (List (Fin 6))} (h : Tight ws (digits 6)) (x y z : Fin 6) :
    ¬ ([x, y] ∈ ws ∧ [y, z] ∈ ws ∧ [z, x] ∈ ws) := fun ⟨h₁, h₂, h₃⟩ => by
  have h₄ := h.trans h₁ h₂
  have ne : x ≠ z := fun e => (List.nodup_cons.mp (h.nodup _ h₃)).1 (e ▸ List.mem_cons_self)
  exact (h.one_way (List.mem_finRange x) (List.mem_finRange z) ne).2 ⟨h₄, h₃⟩

/-- The attempt for three fields, computed: no fifth tail completes a cycle. With the pairs in one direction one
does. -/
theorem cycle_fails : ((seqs (digits 3) 3).filter fun t => quick [[], [0, 1], [1, 2], [2, 0], t] (digits 3)) = [] ∧
    ((seqs (digits 3) 3).filter fun t => quick [[], [0, 1], [1, 2], [0, 2], t] (digits 3)) = [[2, 1, 0]] := by
  decide +kernel

/-- **The empty tail has to be asked for.** For two fields the tails `a` and `b` give each list exactly once without
`a`, and without `b`. The brief's property alone would allow this table, which has fields alone and no pair. -/
theorem empty_needed : let ws : List (List (Fin 2)) := [[0], [1]]
    (∀ m ∈ digits 2, (seqs (without m (digits 2)) 2).all (fun u => (ws.map (without m)).count u == 1) = true) ∧
      ¬ Tight ws (digits 2) :=
  ⟨by decide +kernel, fun h => h.no_single 0 List.mem_cons_self⟩

/-- **One field**: the tails over it are the empty tail only. That is tight, and it isn't enough. -/
theorem one_field : keep [0] six = [[]] ∧ Tight (keep [0] six) [0] ∧
    ¬ Passes (keep [0] six) (wanted [0]) [0] ∧ tailsFor six [0] = [[0], []] :=
  ⟨by decide +kernel, six_tight.keep fun y _ => List.mem_finRange y,
    fun h => absurd (passes_iff.mpr h) (by decide +kernel), by decide +kernel⟩

/-- **To erase a field isn't to leave tails out.** Without the field `f` the 326 tails are all lists over the other
five. The tails without `f` are 65. -/
theorem erased : (six.map (without 5)).length = 326 ∧ [3] ∈ six.map (without 5) ∧
    (∀ ys, ¬ Tight (six.map (without 5)) ys) ∧ (keep [0, 1, 2, 3, 4] six).length = 65 :=
  ⟨by decide +kernel, by decide +kernel,
    six_tight.erased (List.mem_finRange 5) (List.mem_finRange 3) (by decide), by decide +kernel⟩

/-- **Wrong data**: a tail with a field twice, the two orders of a pair, a tail there twice, and one tail too many. -/
theorem wrong : ¬ Tight [[], [0, 1, 0]] (digits 2) ∧ ¬ Tight [[], [0, 1], [1, 0]] (digits 2) ∧
    ¬ Tight [[], [0, 1], [0, 1]] (digits 2) ∧ ¬ Tight (four ++ [[a, b, d]]) (digits 4) ∧
    Tight [[], [1, 0]] (digits 2) := by
  have two : (digits 2).Nodup ∧ 2 ≤ (digits 2).length := ⟨List.nodup_finRange 2, by decide⟩
  rw [tight_quick two.1 two.2, tight_quick two.1 two.2, tight_quick two.1 two.2, tight_quick two.1 two.2,
    tight_quick four_digits.1 four_digits.2]
  decide +kernel

end Controls

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.tight_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms tight_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Tight.keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tight.keep
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Tight.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tight.trans
/-- info: 'Cleap.Trace.Obs.FieldsEnv.normalize' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms normalize
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Tight.runs_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tight.runs_unique
/-- info: 'Cleap.Tests.REP61Six.six_parts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms six_parts
/-- info: 'Cleap.Tests.REP61Six.one_table_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms one_table_iff
/-- info: 'Cleap.Tests.REP61Six.no_cycle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_cycle
/-- info: 'Cleap.Tests.REP61Six.wrong' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms wrong

end Cleap.Tests.REP61Six
