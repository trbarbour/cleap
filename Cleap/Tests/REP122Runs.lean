import Cleap.Tests.REP122Small

/-!
# Cleap.Tests.REP122Runs: nine tests where four runs or more show one value (step REP122)

Brief REP122 of the work packages after #1147 (#1203); results in doc/reports/REPORT-REP122.md. All choices of the
environments and all tosses of the pieces are at the place `1`, so a client can't tell them apart.

* **`more_decide`**: nine tests decide every client if the environment is of one of the kinds of `More`.
* `Rest` is what is still open, and `rest_iff` says so. `rest_less`: it is a part of what step REP113 left.
* **`fork`**, which step REP113 left open, is settled with weights. **`fork_equal`**: without weights the count fails.
* `bend` once more, with the count and without. `swapped`: weights are not for it, and the list of ends settles it.
* `small_shared`: the environments of `Cleap.Tests.REP122Small`. `five`: an environment with five runs, still open.
-/

namespace Cleap.Tests.REP122Runs

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.Uses
open Cleap.Trace.Obs.FieldsEnv.Nine
  (Kinds Three₂ Full₂ Weighed₂ More word more_env world₂ second₂ sides loads leftBy empty wsum hits wsize)
open Cleap.Tests.TraceCount (Bit Bits)
open Cleap.Tests.REP27Env (Piece x₁ x₂ toss thenDo waits)
open Cleap.Tests.REP70Reruns
open Cleap.Tests.REP80Decide
open Cleap.Tests.REP87Mutual
open Cleap.Tests.REP103Shared
open Cleap.Tests.REP113Two (with₄ k₁ k₂ k₃ k₄ fork swapped)

section Decide

variable {d d' : Tm [] Bits} {e e' : Piece}

/-- **Nine tests decide every client in these environments.** There is no condition on the pieces. -/
theorem more_decide (k : More d) (h : ∀ w ∈ nine, Same d d' e e' w) : Same₂ d d' e e' :=
  have ⟨hy, hby⟩ := more_env k (in_one h)
  decide_of h hy hby

theorem more_same (k : More d) (h : passes d e e' = true) : Same₂ d d e e' :=
  more_decide k fun w hw => same_iff.mp (List.all_eq_true.mp h w hw)

end Decide

/-! ## What is left -/

/-- **The lemma that is still open**, for environments of none of these kinds. -/
def Rest : Prop := ∀ (d : Tm [] Bits) (e e' : Piece), ¬ Settled d e e' → ¬ More d →
  (∀ ds ∈ FieldsEnv.Nine.nine, .res ∈ ds → Same d d e e' (word [false, true] ds)) →
  Same d d e e' [r] ∧ Same d d e e' [b, r]

/-- It is all that is missing for step REP113's lemma, and so for all environments. -/
theorem rest_less : Rest ↔ Cleap.Tests.REP113Two.Rest :=
  ⟨fun l d e e' n _ h =>
      have : Decidable (Same d d e e' [r] ∧ Same d d e e' [b, r]) :=
        decidable_of_iff (_ ∧ _) (and_congr same_iff same_iff)
      Decidable.byContradiction fun no => no (l d e e' n (fun k => no (more_env k h)) h),
    fun l d e e' n k h => l d e e' n (fun k' => k (.inl k')) h⟩

theorem rest_iff : Rest ↔ ∀ (d d' : Tm [] Bits) (e e' : Piece), (∀ w ∈ nine, Same d d' e e' w) → Same₂ d d' e e' :=
  rest_less.trans Cleap.Tests.REP113Two.rest_iff

/-! ## Four runs with one value -/

/-- **`fork` is settled**: the second side of each choice weighs six times the first one. -/
theorem fork_weighed : Weighed₂ fork 1 6 0 := by decide +kernel
theorem fork_more : More fork := .inr (.inr ⟨1, 6, 0, fork_weighed⟩)

/-- Two pieces that toss before, between and after their reads. -/
theorem fork_shared : Same₂ fork fork left₁ right₁ := more_same fork_more (by decide +kernel)

/-- **An importing client** that runs the piece three times, and reads both fields in between. -/
theorem fork_thrice : Agree (.letS fork (.letN left₁ thrice)) (.letS fork (.letN right₁ thrice)) := fork_shared.2 thrice

/-- **Equal counts, the obstruction.** Without weights no run can be chosen, since three ends show what the start
shows, and two runs of `x₂` leave equally much. -/
theorem fork_equal : (∀ i < 4, ¬ Weighed₂ fork 1 1 i) ∧ ¬ Full₂ fork ∧ ¬ Kinds fork := by decide +kernel

/-- **What is counted of the three ends**: their number, their weight, and the weight of those that show the same as
the first run. That run's rest weighs `2` of `4` without weights, and `2 * 3 ≤ (4 - 3) * 3` is false. With weights it
is `7` of `49`, and `7 * 48 ≤ (49 - 13) * 13` is true. -/
theorem fork_loads : (3, 3, 3) ∈ loads (world₂ fork) empty true (sides 1 1) (leftBy fork true 0) ∧
    (3, 13, 13) ∈ loads (world₂ fork) empty true (sides 1 6) (leftBy fork true 0) ∧
    [1, 6].map (fun y => (wsum (sides 1 y) (hits (world₂ fork) (leftBy fork true 0)) (second₂ fork),
      wsize (sides 1 y) (second₂ fork))) = [(2, 4), (7, 49)] := by
  decide +kernel

/-! ## The other examples of step REP113 -/

/-- **`bend` again**: three runs, and equal weights do. So this contains that step's count for `bend`. -/
theorem bend_weighed : Weighed₂ bend 1 1 0 ∧ ¬ Full₂ bend := by decide +kernel
theorem bend_again : Same₂ bend bend left₁ right₁ :=
  more_same (.inr (.inr ⟨1, 1, 0, bend_weighed.1⟩)) (by decide +kernel)

/-- **`swapped` is out of scope for weights**, whatever they are: `x₂` can show both values. -/
theorem swapped_scope (x y i : Nat) : ¬ Weighed₂ swapped x y i := fun ⟨_, _, w, h⟩ => by
  exact (by decide +kernel : ∀ w, ¬ FieldsEnv.Nine.One (world₂ swapped) empty w) w h.one

/-- But no ends that show what the start shows are too few, and so it is settled too. -/
theorem swapped_full : Full₂ swapped := by decide +kernel
theorem swapped_shared : Same₂ swapped swapped left₂ right₂ := more_same (.inr (.inl swapped_full)) (by decide +kernel)

/-! ## The small environments -/

open Cleap.Tests.REP122Small (Field env kind kind_more)

/-- Each environment of `Cleap.Tests.REP122Small` where `kind` finds something. That is each one in its list. -/
theorem small_shared {f : Field × Field} (k : kind f ≤ 2) {e e' : Piece} (h : passes (env f) e e' = true) :
    Same₂ (env f) (env f) e e' := more_same (kind_more k) h

/-- **The first case that is still open: five runs with one value.** `x₂` waits for a second draw on either side, and
for a third one after `false`, `false`. `x₁` waits for the same draws, and for one more after `false`, `true`. -/
def five : Field × Field :=
  let u := Field.val false
  (.on 0 (.on 1 (.on 2 u u) (.on 4 u u)) (.on 3 u u), .on 0 (.on 1 (.on 2 u u) u) (.on 3 u u))
theorem five_open : ¬ Kinds (env five) ∧ ¬ Full₂ (env five) := by decide +kernel
/-- No weights up to `6` do. The program `scripts/rep122/cover.py` finds none up to `12`. -/
def weights : List (Nat × Nat × Nat) := (List.range 7).flatMap fun x => (List.range 7).flatMap fun y =>
  (List.range 5).map fun i => (x, y, i)
#guard weights.all fun (x, y, i) => !decide (Weighed₂ (env five) x y i)

/-! ## Controls -/

/-- **A pair that differs in `fork`.** Of the nine tests `y12` and `yy` tell the two apart. -/
theorem fork_apart : apartIn fork (thenDo toss (.lit false)) (thenDo x₂ (thenDo toss (.lit false))) =
    [[r, a, b], [r, s]] := by
  decide +kernel

/-- **A client that tells them apart**: it runs the piece twice. -/
theorem fork_client : ¬ Agree (.letS (runs fork (thenDo toss (.lit false))) (tup r [s]))
    (.letS (runs fork (thenDo x₂ (thenDo toss (.lit false)))) (tup r [s])) := fun h => by
  have := same_iff.mpr (same_client.mp h)
  revert this; decide +kernel

/-- A weight of `0` is refused, also where the rest of the condition holds. -/
theorem no_zero (d : Tm [] Bits) (x i : Nat) : ¬ Weighed₂ d x 0 i ∧ ¬ Weighed₂ d 0 x i :=
  ⟨fun h => absurd h.2.1 (by decide), fun h => absurd h.1 (by decide)⟩
/-- So is a run that isn't there, and one that leaves nothing. -/
theorem fork_wrong : ¬ Weighed₂ fork 1 6 3 ∧ ¬ Weighed₂ fork 1 6 4 ∧ ¬ Weighed₂ fork 6 1 0 := by decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Nine.enough_full' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Nine.enough_full
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Nine.enough_weighed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Nine.enough_weighed
/-- info: 'Cleap.Tests.REP122Runs.more_decide' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms more_decide
/-- info: 'Cleap.Tests.REP122Runs.rest_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rest_iff
/-- info: 'Cleap.Tests.REP122Runs.fork_shared' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fork_shared
/-- info: 'Cleap.Tests.REP122Runs.small_shared' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms small_shared

end Cleap.Tests.REP122Runs
