import Cleap.Bridge.REP81Pairs
import Cleap.Tests.REP71Extra

/-!
# Cleap.Tests.REP81Two: tables with two tails too many (step REP81)

doc/TASK-LEAN-AFTER-928.md; results in doc/reports/REPORT-REP81.md. This module uses `Cleap.Bridge.REP81Pairs` as another
study would.

* **`seven`** (an importing client): 1,959 tails for seven fields that meet the condition of step REP46 have two spare lists
  for each field, and these fit together in pairs.
* `copies`: a tight table and one tail twice more: the two spare lists are the same for each field. `one_without`: two tails
  that differ, and are the same without one field. `odd_tail`: a tail with a field twice is allowed.
* `one_absent`: a table for four fields with one spare tail that it has, and one that it doesn't have.
* Controls: `short`: a family with as many tails that lacks a demand. The lists that are left don't fit together. `short_fits`:
  with another such family they do, so the demands have to be checked first.
-/

namespace Cleap.Tests.REP81Two

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Extra
open Cleap.Tests.REP61Six (a b c d four four_tight four_digits)
open Cleap.Tests.REP71Extra (without_abc)

attribute [-instance] Fin.instLinearOrderPackage

/-! ## Seven fields -/

theorem seven_digits : (digits 7).Nodup ∧ 2 ≤ (digits 7).length ∧ low (digits 7).length = 1957 :=
  ⟨List.nodup_finRange 7, by decide, by decide +kernel⟩

/-- **Seven fields and 1,959 tails, whatever they are.** -/
theorem seven {ws : List (List (Fin 7))} (h : Passes ws (wanted (digits 7)) (digits 7)) (hl : ws.length = 1959) :
    (∀ m, ∃ p q, spare ws (digits 7) m = [p, q]) ∧ ∀ i j, j ≠ i →
      ((spare ws (digits 7) i).map (without j)).Perm ((spare ws (digits 7) j).map (without i)) :=
  ⟨fun m => two seven_digits.1 seven_digits.2.1 h (by rw [hl, seven_digits.2.2]) (List.mem_finRange m),
    fun i j ne => compatible seven_digits.1 h (List.mem_finRange i) (List.mem_finRange j) ne⟩

/-! ## Four fields, computed -/

/-- Whether the spare lists for each two fields fit together. -/
def fits {n : Nat} (ws : List (List (Fin n))) : Bool := (digits n).all fun i => (digits n).all fun j =>
  let p := (spare ws (digits n) i).map (without j)
  let q := (spare ws (digits n) j).map (without i)
  decide (i = j) || (p ++ q).all fun v => p.count v == q.count v

/-- **One tail twice more**: the spare lists are the same. -/
theorem copies : (digits 4).map (spare ([d, a, b] :: [d, a, b] :: four) (digits 4)) =
    [[[d, b], [d, b]], [[d, a], [d, a]], [[d, a, b], [d, a, b]], [[a, b], [a, b]]] := by decide +kernel

/-- The theorem says so for every tail, and every number of copies. -/
theorem copies_all (w : List (Fin 4)) (n : Nat) (m : Fin 4) :
    (spare (List.replicate n w ++ four) (digits 4) m).Perm (List.replicate n (without m w)) :=
  List.map_replicate (f := without m) ▸ spare_added four_digits.1 four_digits.2 four_tight _ (List.mem_finRange m)

/-- **Two tails that are the same without `c`**, and differ without any other field. -/
theorem one_without : (digits 4).map (spare ([c, a, b] :: [a, c, b] :: four) (digits 4)) =
      [[[c, b], [c, b]], [[c, a], [a, c]], [[a, b], [a, b]], [[c, a, b], [a, c, b]]] ∧
    fits ([c, a, b] :: [a, c, b] :: four) = true := by decide +kernel

/-- **A tail with a field twice**: it stays among the spare lists. -/
theorem odd_tail : (digits 4).map (spare ([a, a] :: [b] :: four) (digits 4)) =
      [[[], [b]], [[a, a], []], [[a, a], [b]], [[a, a], [b]]] ∧ fits ([a, a] :: [b] :: four) = true := by decide +kernel

/-- **One spare tail that is there and one that isn't**: `d, b` was added, and `a, b, c` is no tail of the table. -/
theorem one_absent : (digits 4).map (spare ([d, b] :: without_abc) (digits 4)) =
      [[[b, c], [d, b]], [[a, c], [d]], [[a, b], [d, b]], [[b], [a, b, c]]] ∧
    fits ([d, b] :: without_abc) = true ∧ [a, b, c] ∉ without_abc := by decide +kernel

/-! ## Control -/

/-- The table and two tails, with `d` in the place of `b, d`. That does for the field `b` only. -/
def lacking : List (List (Fin 4)) := [d, a, b] :: [d, a, b] :: [d] :: four.erase [b, d]

/-- **One demand is missing** for each field but `b`: as many tails, and the condition fails. The extraction still gives an
answer. But only for `b` there are two lists, and those for different fields don't fit together. -/
theorem short : lacking.length = low 4 + 2 ∧ quick lacking (digits 4) = false ∧ fits lacking = false ∧
    (digits 4).map (fun m => (spare lacking (digits 4) m).length) = [3, 2, 3, 3] := by decide +kernel

/-- **To count isn't enough**: a family that lacks the tail `b, d` altogether has three lists for each field, and they fit
together. So a program has to check that every required list was there. -/
theorem short_fits : quick ([d, a, b] :: [d, a, b] :: [] :: four.erase [b, d]) (digits 4) = false ∧
    fits ([d, a, b] :: [d, a, b] :: [] :: four.erase [b, d]) = true := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP81Two.seven' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms seven
/-- info: 'Cleap.Tests.REP81Two.copies_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms copies_all
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Extra.count_spare' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms count_spare

end Cleap.Tests.REP81Two
