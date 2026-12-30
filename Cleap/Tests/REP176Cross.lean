import Cleap.Tests.REP163Best
import Cleap.Tests.REP176Region

/-!
# Cleap.Tests.REP176Cross: across the protected region (step REP176)

doc/TASK-LEAN-AFTER-1440.md; results in doc/reports/REPORT-REP176.md. Step REP142's list has 1,988 tails. In step REP163's region against the
first control 929 of them stay, and 1,059 may be exchanged.

* **`region_bound`**: a full list with these 929 tails has 1,984 or more. Step REP163's weights gave 1,983. `region_reached`: the known list
  is one of these.
* **`shorter`**: what a shorter list with these 929 tails would be: 1,984 to 1,987 tails, 14 or more left out, one of them protected.
* Controls for the walk, with two fields. `small`: it adds up all weights. `heavy_refused`: a load that is too large. `heavy_omitted`: the
  same load on a tail that isn't there. `carrying_refused`: a tail that has to be there carries something.
-/

namespace Cleap.Tests.REP176

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Weights Reuse REP163
open REP142Best (tails)

attribute [-instance] Fin.instLinearOrderPackage

/-- **The bound for the region.** -/
theorem region_bound {ws : List (List (Fin 7))} (h : Full ws) (kept : ∀ w ∈ frozen, w ∈ ws) : 1984 ≤ ws.length := cross h kept

/-- Whether the second list has the elements of the first in the same order. Each element of it is looked at once. -/
def inOrder {β : Type} [DecidableEq β] : List β → List β → Bool
  | vs, [] => vs.isEmpty
  | [], _ :: _ => true
  | v :: vs, w :: ws => if v = w then inOrder vs ws else inOrder (v :: vs) ws

theorem of_inOrder {β : Type} [DecidableEq β] : ∀ {ws vs : List β}, inOrder vs ws = true → ∀ v ∈ vs, v ∈ ws
  | [], [], _, _, hv => hv
  | _ :: _, [], _, _, hv => nomatch hv
  | w :: ws, a :: vs, h, v, hv => by
    unfold inOrder at h
    by_cases e : a = w
    · rw [ite_eq_left e] at h
      exact (List.mem_cons.mp hv).elim (fun c => c ▸ e ▸ List.mem_cons_self) fun hv => List.mem_cons_of_mem _ (of_inOrder h v hv)
    · rw [ite_eq_right e] at h
      exact List.mem_cons_of_mem _ (of_inOrder h v hv)

/-- **Step REP142's list has the tails that stay**: 929 of its 1,988. -/
theorem region_reached : Full tails ∧ (∀ w ∈ frozen, w ∈ tails) ∧ frozen.length = 929 ∧ tails.length = 1988 :=
  ⟨tails_full, of_inOrder (by decide +kernel), by decide +kernel, REP142Best.length⟩

/-- **All that is known of a shorter list in the region.** -/
theorem shorter {ws : List (List (Fin 7))} (h : Full ws) (kept : ∀ w ∈ frozen, w ∈ ws) (short : ws.length < 1988) :
    1984 ≤ ws.length ∧ (∃ w ∈ Stay.stay, w ∉ ws) ∧ 14 ≤ (gone (plain tails) (plain ws)).length :=
  ⟨region_bound h kept, leaves h short⟩

/-! ## Controls -/

/-- Two fields. The demands: `0` and the empty tail, `0` and `1`, `1` and the empty tail, `1` and `0`, with these weights. -/
def two (a b c d : Nat) : Place := ⟨0, .cons 0 a (.cons 1 b .nil .nil) (.cons 1 c (.cons 0 d .nil .nil) .nil)⟩

/-- All weights, and one more. Each load is 5 at most, that of `01`: it serves `1` without `0`, and `0` without `1`. -/
theorem small : walk 5 2 [] (start (two 1 2 1 3) [0, 1]) [] [] = 7 + 1 ∧ load (weight (two 1 2 1 3)) [0, 1] [0, 1] = 5 := by decide +kernel

/-- **A load that is too large is refused.** -/
theorem heavy_refused : walk 4 2 [] (start (two 1 2 1 3) [0, 1]) [] [] = 0 := by decide +kernel

/-- It is allowed for tails that aren't there, if all of these are named. -/
theorem heavy_omitted : walk 4 2 [] (start (two 1 2 1 3) [0, 1]) [[0, 1], [1, 0]] [] = 7 + 1 ∧
    walk 4 2 [] (start (two 1 2 1 3) [0, 1]) [[0, 1]] [] = 0 := by decide +kernel

/-- **A tail that has to be there must carry nothing.** -/
theorem carrying_refused : walk 5 2 [] (start (two 1 2 1 3) [0, 1]) [] [[1]] = 0 ∧
    walk 5 2 [] (start (two 0 2 0 0) [0, 1]) [] [[]] = 2 + 1 := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.least
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.mem_after' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.mem_after
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.mem_ends' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.mem_ends
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.ends_mem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.ends_mem
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.fits_or' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.fits_or
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.join_some' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.join_some
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.when_some' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.when_some
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.at_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.at_step
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.at_same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.at_same
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.on_map' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.on_map
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.heavy_map' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.heavy_map
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.spare_map' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.spare_map
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.off_map' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.off_map
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.mem_turn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.mem_turn
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.apart_perm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.apart_perm
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.of_onward' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.of_onward
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.mem_onward' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.mem_onward
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.onward_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.onward_nodup
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.sum_append' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.sum_append
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.sum_flat' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.sum_flat
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.walk_from' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.walk_from
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.walk_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.walk_sound
/-- info: 'Cleap.Tests.REP176.case_least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP176.case_least
/-- info: 'Cleap.Tests.REP176.all_nil' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP176.all_nil
/-- info: 'Cleap.Tests.REP176.all_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP176.all_cons
/-- info: 'Cleap.Tests.REP176.Case0.done' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP176.Case0.done
/-- info: 'Cleap.Tests.REP176.Case0.least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP176.Case0.least
/-- info: 'Cleap.Tests.REP176.Case1.done' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP176.Case1.done
/-- info: 'Cleap.Tests.REP176.Case1.least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP176.Case1.least
/-- info: 'Cleap.Tests.REP176.Case2.done' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP176.Case2.done
/-- info: 'Cleap.Tests.REP176.Case2.least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP176.Case2.least
/-- info: 'Cleap.Tests.REP176.Case3.done' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP176.Case3.done
/-- info: 'Cleap.Tests.REP176.Case3.least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP176.Case3.least
/-- info: 'Cleap.Tests.REP176.cross' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP176.cross
/-- info: 'Cleap.Tests.REP176.region_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP176.region_bound
/-- info: 'Cleap.Tests.REP176.of_inOrder' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP176.of_inOrder
/-- info: 'Cleap.Tests.REP176.region_reached' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP176.region_reached
/-- info: 'Cleap.Tests.REP176.shorter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP176.shorter
/-- info: 'Cleap.Tests.REP176.small' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP176.small
/-- info: 'Cleap.Tests.REP176.heavy_refused' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP176.heavy_refused
/-- info: 'Cleap.Tests.REP176.heavy_omitted' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP176.heavy_omitted
/-- info: 'Cleap.Tests.REP176.carrying_refused' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP176.carrying_refused

end Cleap.Tests.REP176
