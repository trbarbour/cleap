import Cleap.Bridge.REP177Crowd
import Cleap.Tests.REP165Six

/-!
# Cleap.Tests.REP177Seven: environments with seven runs that the older conditions miss (step REP177)

doc/TASK-LEAN-AFTER-1440.md (#1508), "REP177"; results in doc/reports/REPORT-REP177.md. The environments are those of
steps REP143 and REP165, with seven runs of `x₂`.

* **`alike_many`**: the 20 environments where step REP165 finds two trees too much alike. One more count is enough.
* **`single_many`**: the six where its counts allow that one piece ends at the start. They need weights.
* `first_same`, `first_thrice`: a piece and an importing client. `six_many`: nothing of step REP165 is lost.
* `second_run`, `first_apart`, `needs_weights`: controls.
* **`ten_balance`**: with ten runs there is a tree that these weights never exclude.
-/

namespace Cleap.Tests.REP177Seven

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.Uses
open Cleap.Trace.Obs.FieldsEnv.Nine (Many₂ many_env Met₂ Held onward world₂ empty Tr runs₂ wsize wmarks wsum hits heavy
  SameTree)
open Cleap.Tests.TraceCount (Bit Bits)
open Cleap.Tests.REP27Env (Piece x₂ toss thenDo)
open Cleap.Tests.REP70Reruns
open Cleap.Tests.REP80Decide
open Cleap.Tests.REP87Mutual
open Cleap.Tests.REP103Shared
open Cleap.Tests.REP132Runs (left₃ right₃)
open Cleap.Tests.REP143Six (of)
open Cleap.Tests.REP165Six (seven left rest_met)

/-! ## Decisions for an importer -/

/-- **Nine tests decide every client in these environments.** -/
theorem decided {ps : List (Nat × Nat)} {d : Tm [] Bits} {e e' : Piece} (k : Many₂ ps d)
    (h : ∀ w ∈ nine, Same d d e e' w) : Same₂ d d e e' :=
  have ⟨hy, hby⟩ := many_env k (in_one h)
  decide_of h hy hby

theorem decided_same {ps : List (Nat × Nat)} {d : Tm [] Bits} {e e' : Piece} (k : Many₂ ps d)
    (h : passes d e e' = true) : Same₂ d d e e' :=
  decided k fun w hw => same_iff.mp (List.all_eq_true.mp h w hw)

/-! ## The environments with seven runs -/

/-- Two trees are too much alike for step REP165's condition. -/
def alike : List (Nat × List Nat) :=
  [(16, [1, 0, 0, 0, 0, 0, 0]), (25, [1, 0, 0, 0, 0, 0, 0]), (44, [0, 0, 1, 0, 0, 0, 0]), (47, [0, 0, 0, 0, 1, 0, 0]),
    (48, [0, 0, 0, 0, 0, 0, 1]), (49, [0, 0, 1, 0, 0, 0, 0]), (50, [0, 0, 0, 0, 1, 0, 0]), (53, [0, 0, 0, 0, 0, 0, 1]),
    (58, [1, 0, 0, 0, 0, 0, 0]), (63, [0, 0, 1, 0, 0, 0, 0]), (70, [0, 0, 0, 0, 1, 0, 0]), (71, [0, 0, 0, 0, 0, 0, 1]),
    (78, [1, 0, 0, 0, 0, 0, 0]), (81, [0, 0, 1, 0, 0, 0, 0]), (82, [0, 0, 0, 0, 1, 0, 0]), (83, [1, 0, 0, 0, 0, 0, 0]),
    (84, [0, 0, 1, 0, 0, 0, 0]), (87, [0, 0, 0, 0, 1, 0, 0]), (106, [0, 0, 0, 0, 0, 0, 1]),
    (115, [0, 0, 0, 0, 0, 0, 1])]
/-- **They are settled**, with the weight 1 for each side. -/
theorem alike_many : ∀ x ∈ alike, Many₂ [(0, 0)] (seven x.1 x.2) := by decide +kernel

/-- The counts of step REP165 allow that only one piece ends at the start. -/
def single : List (Nat × List Nat) :=
  [(19, [2, 0, 0, 0, 0, 0, 0]), (56, [0, 0, 0, 2, 0, 0, 0]), (59, [0, 0, 0, 0, 0, 0, 2]), (66, [2, 0, 0, 0, 0, 0, 0]),
    (72, [0, 0, 0, 2, 0, 0, 0]), (109, [0, 0, 0, 0, 0, 0, 2])]
/-- The weights 1 and 2, 2 and 1, 2 and 2. -/
def scales : List (Nat × Nat) := [(0, 1), (1, 0), (1, 1)]
/-- **They are settled** with these weights. -/
theorem single_many : ∀ x ∈ single, Many₂ scales (seven x.1 x.2) := by decide +kernel

/-- Nothing of step REP165 is lost: the fourteen environments with six runs, without any weights. -/
theorem six_many : ∀ x ∈ left, Many₂ [] (of x.1 x.2) := fun x hx => (rest_met x hx).many

/-- The first one of `alike`. -/
def first : Tm [] Bits := seven 16 [1, 0, 0, 0, 0, 0, 0]
theorem first_same : Same₂ first first left₃ right₃ :=
  decided_same (alike_many _ List.mem_cons_self) (by decide +kernel)

/-- **An importing client** that runs the piece three times. -/
theorem first_thrice : Agree (.letS first (.letN left₃ thrice)) (.letS first (.letN right₃ thrice)) :=
  first_same.2 thrice

/-! ## Controls -/

/-- **Only `yy` tells these two pieces apart** here too. The new count doesn't use this test, but the case that the same
tree goes on for both pieces does. -/
theorem second_run : apartIn first (.lit false) (thenDo x₂ (.lit false)) = [[r, s]] := by decide +kernel

/-- **A pair that differs in `first`.** -/
theorem first_apart : apartIn first (thenDo toss (.lit false)) (thenDo x₂ (thenDo toss (.lit false))) =
    [[r, a, b], [r, s]] := by decide +kernel

/-- With the weight 1 alone the condition fails. -/
theorem needs_weights : ¬ Many₂ [(0, 0)] (seven 19 [2, 0, 0, 0, 0, 0, 0]) := by decide +kernel

/-! ## A tree that no weights exclude -/

abbrev Six : Ctx := [.shared .bit, .shared .bit, .shared .bit, .shared .bit, .shared .bit, .shared .bit]

def draw : Nat → Tm Six .bit
  | 0 => .var .here
  | 1 => .var (.there .here)
  | 2 => .var (.there (.there .here))
  | 3 => .var (.there (.there (.there .here)))
  | 4 => .var (.there (.there (.there (.there .here))))
  | _ => .var (.there (.there (.there (.there (.there .here)))))

/-- A choice by a draw. No way uses one twice. -/
def on (k : Nat) (l r : Tm Six .bit) : Tm Six .bit := .ite (draw k) l r

/-- Ten runs. The one with the sides 1, 0, 1, 0 goes on. -/
def tenth (rest : Tm Six .bit) : Tm Six .bit :=
  let e := .lit false
  on 0 (on 1 e (on 2 (on 3 e e) (on 3 e e))) (on 1 (on 2 (on 3 e e) (on 3 rest e)) e)

/-- `x₂` has ten runs, and `x₁` waits for two more draws after one of them. -/
def ten : Tm [] Bits :=
  let e := .lit false
  .letS toss (.letS toss (.letS toss (.letS toss (.letS toss (.letS toss
    (.pair (tenth (on 4 (on 5 e e) (on 5 e e))) (tenth e)))))))

/-- What is left of `x₁` after that run. -/
def rest₄ : Tr (Bool × Bool) :=
  .node (some 1) (.node (some 1) (.leaf (false, false)) (.leaf (false, false)))
    (.node (some 1) (.leaf (false, false)) (.leaf (false, false)))
def weights : List (Nat × Nat) := (List.range 6).flatMap fun a => (List.range 6).map fun b => (a, b)

/-- **In the tree with seven ends the two sides of `Alone` are equal**, for all these weights. By the report they are
equal for any weights. So neither they nor step REP165's count exclude it. But it isn't the tree of one piece, and nine
tests are enough here. -/
theorem ten_balance : (∀ D ∈ onward (world₂ ten) empty false, D.size = 7 → ¬ Held (world₂ ten) empty D ∧
    ∀ p ∈ weights, wsum (heavy p) (hits (world₂ ten) rest₄) ((world₂ ten).ask true empty) * (wsize (heavy p) D - 1) =
      wmarks (heavy p) rest₄ D * (wsize (heavy p) ((world₂ ten).ask true empty) - wsize (heavy p) D) ∧
        1 ≤ wmarks (heavy p) rest₄ D) ∧
    (∃ D ∈ onward (world₂ ten) empty false, D.size = 7) ∧ Many₂ [] ten := by decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Nine.many_env' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Nine.many_env
/-- info: 'Cleap.Tests.REP177Seven.decided' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms decided
/-- info: 'Cleap.Tests.REP177Seven.alike_many' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms alike_many
/-- info: 'Cleap.Tests.REP177Seven.single_many' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms single_many
/-- info: 'Cleap.Tests.REP177Seven.first_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms first_same
/-- info: 'Cleap.Tests.REP177Seven.ten_balance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ten_balance

end Cleap.Tests.REP177Seven
