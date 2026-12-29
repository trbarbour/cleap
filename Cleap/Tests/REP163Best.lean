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

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.sum_cons' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.sum_cons
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.sum_perm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.sum_perm
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.sum_map' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.sum_map
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.sum_sub' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.sum_sub
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.sum_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.sum_le
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.sum_same' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.sum_same
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.sum_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.sum_add
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.sum_swap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.sum_swap
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.sum_split' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.sum_split
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.carries' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.carries
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.mem_gone' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.mem_gone
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.lacks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.lacks
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.region' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.region
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.few_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.few_of
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.many' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.many
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.follow_snoc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.follow_snoc
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.when_true' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.when_true
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.places_load' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.places_load
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.more_places' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.more_places
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.each_all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.each_all
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.bounded_from' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.bounded_from
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.bounded_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.bounded_sound
/-- info: 'Cleap.Tests.REP163.val_inj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.val_inj
/-- info: 'Cleap.Tests.REP163.in_digits' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.in_digits
/-- info: 'Cleap.Tests.REP163.plain_inj' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.plain_inj
/-- info: 'Cleap.Tests.REP163.plain_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.plain_nodup
/-- info: 'Cleap.Tests.REP163.mem_fields' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.mem_fields
/-- info: 'Cleap.Tests.REP163.fields_nodup' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.fields_nodup
/-- info: 'Cleap.Tests.REP163.serves' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.serves
/-- info: 'Cleap.Tests.REP163.fresh_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.fresh_nodup
/-- info: 'Cleap.Tests.REP163.shares' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.shares
/-- info: 'Cleap.Tests.REP163.capped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.capped
/-- info: 'Cleap.Tests.REP163.stay_least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.stay_least
/-- info: 'Cleap.Tests.REP163.far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.far
/-- info: 'Cleap.Tests.REP163.Stay.done' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.Stay.done
/-- info: 'Cleap.Tests.REP163.Stay.share1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.Stay.share1
/-- info: 'Cleap.Tests.REP163.Stay.share2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.Stay.share2
/-- info: 'Cleap.Tests.REP163.Stay.share3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.Stay.share3
/-- info: 'Cleap.Tests.REP163.Stay.share4' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.Stay.share4
/-- info: 'Cleap.Tests.REP163.Stay.share5' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.Stay.share5
/-- info: 'Cleap.Tests.REP163.Stay.share6' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.Stay.share6
/-- info: 'Cleap.Tests.REP163.Stay.share7' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.Stay.share7
/-- info: 'Cleap.Tests.REP163.Stay.enough' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.Stay.enough
/-- info: 'Cleap.Tests.REP163.Stay.all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.Stay.all
/-- info: 'Cleap.Tests.REP163.Stay.few' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.Stay.few
/-- info: 'Cleap.Tests.REP163.Far.done' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.Far.done
/-- info: 'Cleap.Tests.REP163.Far.share1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.Far.share1
/-- info: 'Cleap.Tests.REP163.Far.share2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.Far.share2
/-- info: 'Cleap.Tests.REP163.Far.share3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.Far.share3
/-- info: 'Cleap.Tests.REP163.Far.share4' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.Far.share4
/-- info: 'Cleap.Tests.REP163.Far.share5' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.Far.share5
/-- info: 'Cleap.Tests.REP163.Far.share6' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.Far.share6
/-- info: 'Cleap.Tests.REP163.Far.share7' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.Far.share7
/-- info: 'Cleap.Tests.REP163.Far.enough' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.Far.enough
/-- info: 'Cleap.Tests.REP163.Far.all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.Far.all
/-- info: 'Cleap.Tests.REP163.Far.each' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.Far.each
/-- info: 'Cleap.Tests.REP163.tails_different' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.tails_different
/-- info: 'Cleap.Tests.REP163.tails_full' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.tails_full
/-- info: 'Cleap.Tests.REP163.stay_count' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.stay_count
/-- info: 'Cleap.Tests.REP163.stay_different' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.stay_different
/-- info: 'Cleap.Tests.REP163.reached' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.reached
/-- info: 'Cleap.Tests.REP163.region_least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.region_least
/-- info: 'Cleap.Tests.REP163.leaves' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.leaves
/-- info: 'Cleap.Tests.REP163.lost' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.lost
/-- info: 'Cleap.Tests.REP163.heavy' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.heavy
/-- info: 'Cleap.Tests.REP163.needed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP163.needed

end Cleap.Tests.REP163
