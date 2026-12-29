import Cleap.Tests.REP163FarTails

/-!
# Cleap.Tests.REP163Best: how strong the list with 1,988 tails is (step REP163)

doc/TASK-LEAN-AFTER-1379.md; results in doc/reports/REPORT-REP163.md. The list is that of step REP142. *Full* lists serve all demands of
seven fields.

* **`region_least`**: each full list with the 56 tails `stay` has at least 1,988 tails. `reached`: step REP142's list is one of these. So
  1,988 is the least number, as long as these 56 stay. `stay_count`: how many they are.
* **`leaves`**: a full list with fewer than 1,988 tails leaves out one of the 56, and **at least 14** tails of step REP142's list.
* Controls. `lost`: without a tail the list isn't full. `heavy`: a weight that is too large is refused.
  `needed`: with one tail fewer than the 56 the certificate shows nothing.
-/

namespace Cleap.Tests.REP163

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Weights Reuse
open REP142Best (tails tails_pass length)

set_option Elab.async false
set_option maxRecDepth 100000
attribute [-instance] Fin.instLinearOrderPackage

/-- No tail is twice in step REP142's list. -/
theorem tails_different : tails.Nodup :=
  (fresh_nodup (f := fun w => Open.place [1957, 326, 65, 16, 5, 2, 1] [] (w.map Fin.val)) (seen := 0) (by decide +kernel)).1

/-- **Step REP142's list is full.** -/
theorem tails_full : Full tails := ⟨tails_different, by decide +kernel, tails_pass⟩

theorem stay_count : Stay.stay.length = 56 ∧ (Stay.stay.all fun w => tails.contains w) = true := by decide +kernel

theorem stay_different : Stay.stay.Nodup :=
  (fresh_nodup (f := fun w => Open.place [1957, 326, 65, 16, 5, 2, 1] [] (w.map Fin.val)) (seen := 0) (by decide +kernel)).1

/-- Step REP142's list has these. -/
theorem reached : Full tails ∧ (∀ w ∈ Stay.stay, w ∈ tails) ∧ tails.length = 1988 :=
  ⟨tails_full, fun w hw => List.contains_iff_mem.mp (List.all_eq_true.mp stay_count.2 w hw), length⟩

/-- **With these 56 tails no full list is shorter than 1,988.** -/
theorem region_least {ws : List (List (Fin 7))} (h : Full ws) (kept : ∀ w ∈ Stay.stay, w ∈ ws) : 1988 ≤ ws.length :=
  length ▸ stay_least Stay.done Stay.enough Stay.all tails_full stay_different reached.2.1 Stay.few h kept

/-- **What a shorter list leaves out**: one of the 56 tails, and at least 14 tails of step REP142's list. -/
theorem leaves {ws : List (List (Fin 7))} (h : Full ws) (short : ws.length < 1988) :
    (∃ w ∈ Stay.stay, w ∉ ws) ∧ 14 ≤ (gone (plain tails) (plain ws)).length :=
  ⟨Decidable.byContradiction fun no => Nat.not_le_of_lt short (region_least h fun w hw => Decidable.byContradiction fun n => no ⟨w, hw, n⟩),
    far (k := 13) Far.done Far.enough Far.all tails_different Far.each (by decide) h (length ▸ short)⟩

/-! ## Controls -/

/-- **Without the tail `12364` the list isn't full.** -/
theorem lost : ¬ Full (tails.filter (· != [0, 1, 2, 5, 3])) := fun h => REP142Best.lost.2 h.passes

/-- **Weights that are too large are refused**: one is greater than the greatest load. -/
theorem heavy : bounded cap 7 fields (places (trie [0, 65536]) fields []) = false := by decide +kernel

/-- **If a tail of the 56 may go, the certificate shows nothing.** -/
theorem needed : Nat.blt (cap * tails.length)
    (126606033 + (cap + sum (fun w => cap - load (weight (trie Stay.weights)) fields w) (plain Stay.stay.tail))) = false := by decide +kernel

end Cleap.Tests.REP163
