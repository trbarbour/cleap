import Cleap.Tests.REP193Four
import Cleap.Tests.REP195Count
import Cleap.Tests.REP205Five

/-!
# Cleap.Tests.REP205Effect: one order for each list, with the new rule (step REP205)

doc/TASK-LEAN-AFTER-1635.md (#1702), "REP205"; results in doc/reports/REPORT-REP205.md. Four absent lists in a table for seven fields. Each field
that just two of them lack has a face, and a list has the same order in all its faces (step REP195).

* `new`: the rule of `REP205Five`, and **`holds`**. `old`: step REP193's rule for two lists of four fields with two in common.
* **`no_table`**: four lists that the two rules exclude together. Each pair of them is possible, so this needs the same names in all faces
  (**`conflict`**), and both rules (`needs_both`).
* `countNew`: how many of step REP186A's patterns fit the twelve rules. Evaluated, not a theorem.
-/

namespace Cleap.Tests.REP205

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv
open Orders Two
open Rest.Lists (pattern)

set_option maxRecDepth 100000

def new : Rule := ⟨4, 5, 3, survivors⟩
def old : Rule := ⟨4, 4, 2, [[4, 0, 5, 2], [1, 4, 3, 5]]⟩

/-- **Both rules hold**, by the certificates of the two steps. -/
theorem holds : ∀ r ∈ [old, new], r.Holds :=
  List.forall_mem_cons.mpr ⟨REP193.two_shared, List.forall_mem_singleton.mpr three_common⟩

/-- **The pattern of these four lists.** Lists 2 and 3 alone lack field 0, and each of the other four pairs with one of them alone lacks a field. -/
def torn : List (List Bool) := REP195.of [[0, 1, 3, 5, 6], [0, 2, 4, 5, 6], [1, 2, 5, 6], [3, 4, 5, 6]]

/-- **Each of the five faces is possible by itself, but not all with one order for each list.** -/
theorem conflict : (edges [old, new] torn).map (fun e => (e.i, e.j)) = [(2, 3), (3, 1), (3, 0), (2, 1), (2, 0)] ∧
    (edges [old, new] torn).all (REP195.alone torn) = true ∧ fits [old, new] torn = false := by decide +kernel

/-- **So no table for seven fields lacks just four such lists**, whatever their orders are. No premise. -/
theorem no_table {α : Type} [DecidableEq α] {ws rs : List (List α)} {xs ys : List α} (E : Rest.Lists.Extras ws xs rs) (hx : xs.Nodup)
    (h₇ : xs.length = 7) (h₄ : rs.length = 4) (ne : ∀ r ∈ rs, r ≠ []) (hy : ys.Perm xs) : pattern ys rs ≠ torn := fun e =>
  Bool.false_ne_true (conflict.2.2.symm.trans (fits_iff.mpr (e ▸ necessary holds E hx h₇ h₄ ne hy)))

/-- **One rule isn't enough**, and the eleven rules of step REP195 aren't either. -/
theorem needs_both : fits [old] torn = true ∧ fits [new] torn = true ∧ fits REP195.rules torn = true := by decide +kernel

/-- **Two names for one field hide this.** With these orders just one of the five faces fails, and it has list 0. With another order of list 0 that
face is fine as well, but then the other face of list 0 fails. So a check that takes an order for each face by itself accepts the four lists. -/
theorem two_orders : let w : Absent.Word → List (Nat × Absent.Word) := fun u => [(0, u), (1, [5, 2, 0, 4, 6]), (2, [1, 5, 2, 6]), (3, [5, 4, 6, 3])]
    (edges [old, new] torn).map (obeys (w [5, 6, 3, 1, 0])) = [true, true, true, true, false] ∧
      (edges [old, new] torn).map (obeys (w [0, 3, 1, 5, 6])) = [true, true, false, true, true] := by decide +kernel

/-- **How many patterns fit all twelve rules**: 6,490 without the new one. Evaluated, and not a theorem. -/
def countNew : Nat := (REP186A.patterns.filter (fits (new :: REP195.rules))).length

#guard countNew = 6484

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP205.name_big' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP205.name_big
/-- info: 'Cleap.Tests.REP205.name_small' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP205.name_small
/-- info: 'Cleap.Tests.REP205.name_undo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP205.name_undo
/-- info: 'Cleap.Tests.REP205.turn_turn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP205.turn_turn
/-- info: 'Cleap.Tests.REP205.turn_clean' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP205.turn_clean
/-- info: 'Cleap.Tests.REP205.lacks_turn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP205.lacks_turn
/-- info: 'Cleap.Tests.REP205.images₀' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP205.images₀
/-- info: 'Cleap.Tests.REP205.images₁' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP205.images₁
/-- info: 'Cleap.Tests.REP205.images₂' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP205.images₂
/-- info: 'Cleap.Tests.REP205.images₃' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP205.images₃
/-- info: 'Cleap.Tests.REP205.turn_mod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP205.turn_mod
/-- info: 'Cleap.Tests.REP205.images_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP205.images_right
/-- info: 'Cleap.Tests.REP205.right_' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP205.right_
/-- info: 'Cleap.Tests.REP205.turns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP205.turns
/-- info: 'Cleap.Tests.REP205.more' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP205.more
/-- info: 'Cleap.Tests.REP205.sets_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP205.sets_right
/-- info: 'Cleap.Tests.REP205.sets_' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP205.sets_
/-- info: 'Cleap.Tests.REP205.all_told' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP205.all_told
/-- info: 'Cleap.Tests.REP205.roots_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP205.roots_right
/-- info: 'Cleap.Tests.REP205.searched_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP205.searched_none
/-- info: 'Cleap.Tests.REP205.three_common' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP205.three_common
/-- info: 'Cleap.Tests.REP205.models_good' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP205.models_good
/-- info: 'Cleap.Tests.REP205.possible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP205.possible
/-- info: 'Cleap.Tests.REP205.sharp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP205.sharp
/-- info: 'Cleap.Tests.REP205.seven' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP205.seven
/-- info: 'Cleap.Tests.REP205.together_' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP205.together_
/-- info: 'Cleap.Tests.REP205.counted' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP205.counted
/-- info: 'Cleap.Tests.REP205.without_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP205.without_one
/-- info: 'Cleap.Tests.REP205.backwards' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP205.backwards
/-- info: 'Cleap.Tests.REP205.swapped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP205.swapped
/-- info: 'Cleap.Tests.REP205.wrong_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP205.wrong_step
/-- info: 'Cleap.Tests.REP205.wrong_list' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP205.wrong_list
/-- info: 'Cleap.Tests.REP205.wrong_lesson' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP205.wrong_lesson
/-- info: 'Cleap.Tests.REP205.holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP205.holds
/-- info: 'Cleap.Tests.REP205.conflict' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP205.conflict
/-- info: 'Cleap.Tests.REP205.no_table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP205.no_table
/-- info: 'Cleap.Tests.REP205.needs_both' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP205.needs_both
/-- info: 'Cleap.Tests.REP205.two_orders' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP205.two_orders

end Cleap.Tests.REP205
