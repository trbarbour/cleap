import Cleap.Bridge.REP164Behind
import Cleap.Tests.REP155Six

/-!
# Cleap.Tests.REP164Six: the tree that goes on is that of one piece (step REP164)

doc/TASK-LEAN-AFTER-1379.md (#1440), "REP164"; results in doc/reports/REPORT-REP164.md. The environments are those of
step REP143. All choices of the environments and all tosses of the pieces are at the place `1`.

* **`lone_same`, `lone_thrice`**: an environment that step REP155 leaves open is settled. A piece and a client.
* `trees_free`: step REP155's `trees`, with two different trees that go on, needs no weights any more.
* `lone_apart`, `held_self`, `lone_trees`, `wrong_run`: controls. `still_open`: two environments that are left.
-/

namespace Cleap.Tests.REP164Six

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.Uses
open Cleap.Trace.Obs.FieldsEnv.Nine (Decided decided_env Free₂ Placed₂ Held shows run world₂ empty Tr own)
open Cleap.Tests.TraceCount (Bit Bits)
open Cleap.Tests.REP27Env (Piece x₂ toss thenDo)
open Cleap.Tests.REP70Reruns
open Cleap.Tests.REP80Decide
open Cleap.Tests.REP87Mutual
open Cleap.Tests.REP103Shared
open Cleap.Tests.REP132Runs (left₃ right₃ few)
open Cleap.Tests.REP143Six (of trees last)

/-! ## Decisions for an importer -/

/-- **Nine tests decide every client in these environments**: step REP155's `placed_decide` for the larger class. -/
theorem decided {d : Tm [] Bits} {e e' : Piece} (k : Decided d) (h : ∀ w ∈ nine, Same d d e e' w) : Same₂ d d e e' :=
  have ⟨hy, hby⟩ := decided_env k (in_one h)
  decide_of h hy hby

theorem decided_same {d : Tm [] Bits} {e e' : Piece} (k : Decided d) (h : passes d e e' = true) : Same₂ d d e e' :=
  decided k fun w hw => same_iff.mp (List.all_eq_true.mp h w hw)

/-- The condition has no numbers, so there is nothing to look for. -/
theorem certificate {d : Tm [] Bits} (h : Free₂ d) : Decided d := .inr h

/-! ## Settled environments -/

/-- `x₂` has six runs. `x₁` waits once more behind the last two of them. Step REP155 leaves open the case where only one
piece ends at the start. -/
def lone : Tm [] Bits := of 20 [0, 0, 0, 0, 1, 1]
theorem lone_free : Free₂ lone := by decide +kernel
theorem lone_same : Same₂ lone lone left₃ right₃ := decided_same (certificate lone_free) (by decide +kernel)

/-- **An importing client** that runs the piece three times. -/
theorem lone_thrice : Agree (.letS lone (.letN left₃ thrice)) (.letS lone (.letN right₃ thrice)) := lone_same.2 thrice

/-- **Two different trees with equally many ends** could go on in `trees` (step REP143's `no_weights`). Neither is the
tree of one piece, so step REP155's comparison and its weights aren't needed here. -/
theorem trees_free : Free₂ trees := by decide +kernel

/-! ## Controls -/

/-- **A pair that differs in `lone`.** Of the nine tests `y12` and `yy` tell the two apart. -/
theorem lone_apart : apartIn lone (thenDo toss (.lit false)) (thenDo x₂ (thenDo toss (.lit false))) =
    [[r, a, b], [r, s]] := by decide +kernel

/-- **The condition refuses a tree only if no piece has it.** The tree of a piece that reads `x₂` and tosses is held. -/
theorem held_self : ∀ d ∈ [lone, trees, last], Held (world₂ d) empty (shows (world₂ d)
    (run (world₂ d) (.ask true (.toss (some 1) (.done false) (.done true)) (.done false)) empty)) := by decide +kernel

/-- There is a tree with too few ends in `lone`. The condition isn't true for want of one. -/
theorem lone_trees : (few lone).map Tr.size = [5] := by decide +kernel

/-- An end that leaves another number of ways than the run of `x₂` fits no own tree. -/
theorem wrong_run :
    own (.node (some 1) (.leaf (false, false)) (.leaf (false, false))) (.leaf (.leaf (false, false))) = [] ∧
    Tr.leaf () ∈ own (.leaf (false, false)) (.leaf (.leaf (false, false))) := by decide +kernel

/-! ## What is left -/

/-- Only one piece ends at the start, and one tree with five ends goes on. Each of them leaves two ways to read `x₁`. -/
def even : Tm [] Bits := of 20 [1, 0, 0, 1, 1, 1]
theorem still_open : ¬ Free₂ even ∧ ¬ Free₂ last := by decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Nine.nine_follow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Nine.nine_follow
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Nine.free_env' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Nine.free_env
/-- info: 'Cleap.Tests.REP164Six.decided' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms decided
/-- info: 'Cleap.Tests.REP164Six.lone_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms lone_same

end Cleap.Tests.REP164Six
