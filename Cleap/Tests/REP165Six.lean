import Cleap.Bridge.REP165Ends
import Cleap.Tests.REP164Six

/-!
# Cleap.Tests.REP165Six: no environment with up to six runs is left (step REP165)

doc/TASK-LEAN-AFTER-1379.md (#1440), "REP165"; results in doc/reports/REPORT-REP165.md. The environments are those of
steps REP132 and REP143. All choices of the environments and all tosses of the pieces are at the place `1`.

* **`last_same`, `last_thrice`**: the same tree goes on for both pieces. A piece and a client.
* `even_same`, `pair_same`: only one piece ends at the start, and the last environment with five runs.
* `rest_met`: the fourteen environments that step REP164 leaves open.
* **`second_run`**: only the test that runs the piece twice tells two pieces apart.
* `last_apart`, `some_trees`, `strict`, `seven_open`: controls.
-/

namespace Cleap.Tests.REP165Six

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.Uses
open Cleap.Trace.Obs.FieldsEnv.Nine (Met₂ met_env Held onward world₂ empty Tr BarsLe Bars)
open Cleap.Tests.TraceCount (Bit Bits)
open Cleap.Tests.REP27Env (Piece x₂ toss thenDo)
open Cleap.Tests.REP70Reruns
open Cleap.Tests.REP80Decide
open Cleap.Tests.REP87Mutual
open Cleap.Tests.REP103Shared
open Cleap.Tests.REP132Runs (left₃ right₃ pair shapes rests env)
open Cleap.Tests.REP143Six (of last)
open Cleap.Tests.REP164Six (even)

/-! ## Decisions for an importer -/

/-- **Nine tests decide every client in these environments.** -/
theorem decided {d : Tm [] Bits} {e e' : Piece} (k : Met₂ d) (h : ∀ w ∈ nine, Same d d e e' w) : Same₂ d d e e' :=
  have ⟨hy, hby⟩ := met_env k (in_one h)
  decide_of h hy hby

theorem decided_same {d : Tm [] Bits} {e e' : Piece} (k : Met₂ d) (h : passes d e e' = true) : Same₂ d d e e' :=
  decided k fun w hw => same_iff.mp (List.all_eq_true.mp h w hw)

/-! ## Settled environments -/

/-- The case that step REP132 leaves open, with a sixth run: the same tree goes on for both pieces. -/
theorem last_met : Met₂ last := by decide +kernel
theorem last_same : Same₂ last last left₃ right₃ := decided_same last_met (by decide +kernel)

/-- **An importing client** that runs the piece three times. -/
theorem last_thrice : Agree (.letS last (.letN left₃ thrice)) (.letS last (.letN right₃ thrice)) := last_same.2 thrice

/-- Only one piece ends at the start, and the other one goes on with five ends. -/
theorem even_met : Met₂ even := by decide +kernel
theorem even_same : Same₂ even even left₃ right₃ := decided_same even_met (by decide +kernel)

/-- **The last two environments with five runs**, open since step REP132: `pair` and its mirror image. -/
theorem other_met : Met₂ (env (REP132Runs.of 8 [0, 1, 2, 0, 1])) := by decide +kernel
theorem pair_met : Met₂ pair := by decide +kernel
theorem pair_same : Same₂ pair pair left₃ right₃ := decided_same pair_met (by decide +kernel)

/-- The environments that step REP164 leaves open. In the first ten the same tree goes on for both pieces, in the next
two so it does, or something else is the case. In the last two only one piece ends at the start. -/
def left : List (Nat × List Nat) :=
  [(5, [2, 0, 1, 0, 0, 0]), (7, [2, 0, 0, 0, 0, 1]), (14, [0, 1, 2, 0, 0, 0]), (17, [0, 1, 0, 0, 0, 2]),
    (19, [2, 0, 1, 0, 0, 0]), (21, [0, 1, 2, 0, 0, 0]), (23, [2, 0, 0, 0, 0, 1]), (26, [0, 0, 0, 2, 0, 1]),
    (33, [0, 1, 0, 0, 0, 2]), (35, [0, 0, 0, 0, 1, 2]), (19, [0, 0, 0, 2, 0, 1]), (20, [0, 0, 0, 0, 1, 2]),
    (20, [1, 0, 0, 1, 1, 1]), (20, [1, 1, 1, 0, 0, 1])]
theorem rest_met : ∀ x ∈ left, Met₂ (of x.1 x.2) := by decide +kernel

/-! ## Controls -/

/-- **Only `yy` tells these two pieces apart**: one gives `false`, the other one reads `x₂` first. So the second run is
needed in these environments, and the other eight tests aren't enough. -/
theorem second_run : ∀ d ∈ [last, even, pair], apartIn d (.lit false) (thenDo x₂ (.lit false)) = [[r, s]] := by
  decide +kernel

/-- **A pair that differs in `last`** in one more test, `y12`. -/
theorem last_apart : apartIn last (thenDo toss (.lit false)) (thenDo x₂ (thenDo toss (.lit false))) =
    [[r, a, b], [r, s]] := by decide +kernel

/-- The trees of one piece that can go on with too few ends, by their numbers of ends. -/
def few (d : Tm [] Bits) : List Nat :=
  ((onward (world₂ d) empty false).filter fun D => decide (D.size < 6 ∧ Held (world₂ d) empty D)).map Tr.size
/-- There are such trees. The condition isn't true for want of one, as step REP164's is. -/
theorem some_trees : few last = [3, 5, 5, 5] ∧ few even = [5] := by decide +kernel

/-- Step REP132's condition for ends elsewhere is too strong for the trees with five ends. The numbers are those of
`last`: nine ways to read `x₁`, and two ends go on where three ways are left. -/
theorem strict : ¬ Bars 9 5 3 2 ∧ BarsLe 9 5 3 2 := by decide

/-- `x₂` has the form with the number `i` and seven runs. -/
def seven (i : Nat) (more : List Nat) : Tm [] Bits :=
  let s := (shapes 7 7).getD i .end
  env (s.fill 0 (rests 6 more), s.fill 0 (more.map fun _ => .val false))

#guard (shapes 7 7).length = 132
/-- **The condition can fail.** With seven runs most environments of this kind are settled, but not all. In the first
one the counts allow that one piece ends at the start, in the second one two trees differ in too few places. -/
theorem seven_open : ¬ Met₂ (seven 19 [2, 0, 0, 0, 0, 0, 0]) ∧ ¬ Met₂ (seven 16 [1, 0, 0, 0, 0, 0, 0]) ∧
    Met₂ (seven 19 [0, 0, 0, 0, 0, 0, 2]) := by decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Nine.met_env' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Nine.met_env
/-- info: 'Cleap.Tests.REP165Six.decided' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms decided
/-- info: 'Cleap.Tests.REP165Six.rest_met' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rest_met
/-- info: 'Cleap.Tests.REP165Six.last_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms last_same

end Cleap.Tests.REP165Six
