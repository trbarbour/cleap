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

end Cleap.Tests.REP176
