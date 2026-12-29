import Cleap.Bridge.REP155Places
import Cleap.Tests.REP154Six

/-!
# Cleap.Tests.REP155Six: two different trees with equally many ends (step REP155)

doc/TASK-LEAN-AFTER-1314.md (#1379), "REP155"; results in doc/reports/REPORT-REP155.md. The environments are those of
step REP143. All choices of the environments and all tosses of the pieces are at the place `1`.

* **`trees_same`, `trees_thrice`**: `trees`, which steps REP143 and REP154 leave open, is settled. A piece and a client.
* `one_other`: the two trees of step REP143 that no weights tell apart. They differ in places.
* `trees_apart`, `trees_need`, `trees_weights`, `beyond_self`, `uneven_zero`: controls. `still_open`: `last` stays open.
-/

namespace Cleap.Tests.REP155Six

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.Uses
open Cleap.Trace.Obs.FieldsEnv.Nine (Placed placed_env Placed₂ Parted₂ Frac beyond Uneven unit)
open Cleap.Tests.TraceCount (Bit Bits)
open Cleap.Tests.REP27Env (Piece x₂ toss thenDo)
open Cleap.Tests.REP70Reruns
open Cleap.Tests.REP80Decide
open Cleap.Tests.REP87Mutual
open Cleap.Tests.REP103Shared
open Cleap.Tests.REP132Runs (left₃ right₃)
open Cleap.Tests.REP143Six (of trees last)

/-! ## Decisions for an importer -/

/-- **Nine tests decide every client in these environments**: step REP154's `mostly_decide` for the larger class. -/
theorem placed_decide {d : Tm [] Bits} {e e' : Piece} (k : Placed d) (h : ∀ w ∈ nine, Same d d e e' w) :
    Same₂ d d e e' :=
  have ⟨hy, hby⟩ := placed_env k (in_one h)
  decide_of h hy hby

theorem placed_same {d : Tm [] Bits} {e e' : Piece} (k : Placed d) (h : passes d e e' = true) : Same₂ d d e e' :=
  placed_decide k fun w hw => same_iff.mp (List.all_eq_true.mp h w hw)

theorem certificate {d : Tm [] Bits} (Ω : List Frac) (h : Placed₂ d Ω) : Placed d := .inr ⟨Ω, h⟩

/-! ## A settled environment -/

/-- **`trees` is settled.** The pair of weights is for the other cases. -/
theorem trees_settles : Placed₂ trees [⟨3, 3, 1⟩] := by decide +kernel
theorem trees_same : Same₂ trees trees left₃ right₃ := placed_same (certificate _ trees_settles) (by decide +kernel)

/-- **An importing client** that runs the piece three times. -/
theorem trees_thrice : Agree (.letS trees (.letN left₃ thrice)) (.letS trees (.letN right₃ thrice)) :=
  trees_same.2 thrice

/-- **The two trees that no weights tell apart** (step REP143's `no_weights`). Each goes on with one end more in two
places where the other one ends. `x₂` has six runs, and there are seven ways to read `x₁`. -/
theorem one_other : beyond unit REP143Six.one REP143Six.other = 1 ∧ beyond unit REP143Six.other REP143Six.one = 1 ∧
    Uneven 6 7 5 1 := by decide +kernel

/-! ## Controls -/

/-- **A pair that differs in `trees`.** Of the nine tests `y12` and `yy` tell the two apart. -/
theorem trees_apart : apartIn trees (thenDo toss (.lit false)) (thenDo x₂ (thenDo toss (.lit false))) =
    [[r, a, b], [r, s]] := by decide +kernel

/-- Without the comparison of places the same weights are refused. -/
theorem trees_need : ¬ Parted₂ trees [⟨3, 3, 1⟩] := by decide +kernel
/-- The comparison alone isn't enough: the other cases need weights. -/
theorem trees_weights : ¬ Placed₂ trees [] := by decide +kernel

/-- **A tree doesn't differ from itself in any place**, and then the condition never holds. So nothing is claimed here
about the same tree on both sides. -/
theorem beyond_self (ω : FieldsEnv.Nine.Wt) {β : Type} : ∀ D : FieldsEnv.Nine.Tr β, beyond ω D D = 0
  | .leaf _ => rfl
  | .node p l r => by
    show ω p false * beyond ω l l + ω p true * beyond ω r r = 0
    rw [beyond_self ω l, beyond_self ω r, Nat.mul_zero, Nat.mul_zero]
theorem uneven_zero {K B d : Int} (i : 1 ≤ d) (j : d ≤ K) : ¬ Uneven K B d 0 := fun ⟨_, h⟩ => by
  have := Int.mul_nonneg (Int.sub_nonneg_of_le i) (Int.sub_nonneg_of_le j)
  rw [Int.zero_mul] at h
  exact absurd (Int.lt_of_le_of_lt this h) (Int.lt_irrefl 0)

/-! ## What is left -/

/-- Step REP132's open environment with a sixth run. The same tree goes on for both pieces there. -/
theorem still_open : ¬ Placed₂ last [⟨3, 3, 1⟩, ⟨9, 1, 3⟩, ⟨1, 2, 2⟩] := by decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Nine.beyond_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Nine.beyond_le
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Nine.excluded_differ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Nine.excluded_differ
/-- info: 'Cleap.Tests.REP155Six.placed_decide' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms placed_decide
/-- info: 'Cleap.Tests.REP155Six.trees_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms trees_same

end Cleap.Tests.REP155Six
