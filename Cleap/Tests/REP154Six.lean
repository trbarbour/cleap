import Cleap.Bridge.REP154Parts
import Cleap.Tests.REP143Six

/-!
# Cleap.Tests.REP154Six: weights that aren't whole, where six runs show one value (step REP154)

doc/TASK-LEAN-AFTER-1314.md (#1379), "REP154"; results in doc/reports/REPORT-REP154.md. The environments are those of
step REP143. All choices of the environments and all tosses of the pieces are at the place `1`.

* **`parts_same`, `parts_thrice`**: `parts`, which step REP143 left open, is settled with the weights `3` and `1/3`. A
  piece and an importing client.
* `three_settles`: an environment with three pairs of weights, one for each kind of case that is left.
* `rounded`, `wrong_certificate`, `no_zero`: weights that are refused. `parts_apart`: a pair that differs.
* `still_open`: `trees` and `last` stay open. **`twin_alike`**: fractions don't tell trees apart that weigh the same.
-/

namespace Cleap.Tests.REP154Six

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.Uses
open Cleap.Trace.Obs.FieldsEnv.Nine (Mostly mostly_env Parted₂ Frac fsize near_size carry Twin₃)
open Cleap.Tests.TraceCount (Bit Bits)
open Cleap.Tests.REP27Env (Piece x₂ toss thenDo)
open Cleap.Tests.REP70Reruns
open Cleap.Tests.REP80Decide
open Cleap.Tests.REP87Mutual
open Cleap.Tests.REP103Shared
open Cleap.Tests.REP132Runs (left₃ right₃)
open Cleap.Tests.REP143Six (of parts trees last)

/-! ## Decisions for an importer -/

/-- **Nine tests decide every client in these environments**: step REP132's `most_decide` for the larger class. -/
theorem mostly_decide {d : Tm [] Bits} {e e' : Piece} (k : Mostly d) (h : ∀ w ∈ nine, Same d d e e' w) :
    Same₂ d d e e' :=
  have ⟨hy, hby⟩ := mostly_env k (in_one h)
  decide_of h hy hby

theorem mostly_same {d : Tm [] Bits} {e e' : Piece} (k : Mostly d) (h : passes d e e' = true) : Same₂ d d e e' :=
  mostly_decide k fun w hw => same_iff.mp (List.all_eq_true.mp h w hw)

theorem certificate {d : Tm [] Bits} (Ω : List Frac) (h : Parted₂ d Ω) : Mostly d := .inr ⟨Ω, h⟩

/-! ## Settled environments -/

/-- **`parts` is settled** with one pair of weights: `9/3` for the first side of each choice, `1/3` for the second. -/
theorem parts_settles : Parted₂ parts [⟨9, 1, 3⟩] := by decide +kernel
theorem parts_same : Same₂ parts parts left₃ right₃ := mostly_same (certificate _ parts_settles) (by decide +kernel)

/-- **An importing client** that runs the piece three times. -/
theorem parts_thrice : Agree (.letS parts (.letN left₃ thrice)) (.letS parts (.letN right₃ thrice)) :=
  parts_same.2 thrice

/-- `x₁` waits behind the last three runs. -/
def three : Tm [] Bits := of 26 [0, 0, 0, 1, 1, 2]
/-- The weights `1/2` and `1`, `2` and `2`, `5/3` and `4/3`. -/
def pairs : List Frac := [⟨1, 2, 2⟩, ⟨2, 2, 1⟩, ⟨5, 4, 3⟩]
theorem three_settles : Parted₂ three pairs := by decide +kernel
theorem three_same : Same₂ three three left₃ right₃ := mostly_same (certificate _ three_settles) (by decide +kernel)

/-! ## Controls -/

/-- **A pair that differs in `parts`.** Of the nine tests `y12` and `yy` tell the two apart. -/
theorem parts_apart : apartIn parts (thenDo toss (.lit false)) (thenDo x₂ (thenDo toss (.lit false))) =
    [[r, a, b], [r, s]] := by decide +kernel

/-- The denominator matters: the same numerators as whole weights are refused. -/
theorem rounded : ¬ Parted₂ parts [⟨9, 1, 1⟩] := by decide +kernel
/-- Weights for one environment are refused for another, and two of the three pairs aren't enough. -/
theorem wrong_certificate : ¬ Parted₂ three [⟨9, 1, 3⟩] ∧ ¬ Parted₂ three pairs.tail := by decide +kernel
/-- Neither a side nor the denominator may be `0`. -/
theorem no_zero (d : Tm [] Bits) (Ω : List Frac) (x y : Nat) :
    ¬ Parted₂ d (⟨0, x, y⟩ :: Ω) ∧ ¬ Parted₂ d (⟨x, 0, y⟩ :: Ω) ∧ ¬ Parted₂ d (⟨x, y, 0⟩ :: Ω) :=
  ⟨fun ⟨_, h⟩ => absurd (h.pos _ List.mem_cons_self).1 (Nat.not_succ_le_zero 0),
    fun ⟨_, h⟩ => absurd (h.pos _ List.mem_cons_self).2.1 (Nat.not_succ_le_zero 0),
    fun ⟨_, h⟩ => absurd (h.pos _ List.mem_cons_self).2.2 (Nat.not_succ_le_zero 0)⟩

/-! ## What is left -/

/-- Neither `trees` nor `last` is settled with these fractions. -/
theorem still_open : ∀ d ∈ [trees, last], ¬ Parted₂ d (⟨9, 1, 3⟩ :: pairs) := by decide +kernel

/-- Step REP143's two trees weigh the same with fractions too. This is `carry` once more, from the whole weights. -/
theorem same_parts {q : Frac} (h : 1 ≤ q.m) {n : Nat} (i : 3 ≤ n) :
    fsize q n REP143Six.one = fsize q n REP143Six.other :=
  carry h fun T => ⟨_, near_size (n := n) h (T := T) i, by
    rw [show FieldsEnv.Nine.wsize (q.whole T) REP143Six.one = _ from REP143Six.same_weight ..]
    exact near_size h i⟩

/-- **If the trees that go on for the two pieces weigh the same, the equations have a solution**, whatever the
fractions are. The trees weigh less than the runs of `x₂` here, and not less than one end. -/
theorem twin_alike {K B O d : Int} (i : O ≤ d) (j : d < K) : ¬ Twin₃ K B O d d := fun ⟨m, _, r⟩ => by
  refine FieldsEnv.Nine.refutes₃_not (u := K - O) (u' := K - O) (e := K - d) (e' := K - d) r (by omega) (by omega)
    (by omega) (by omega) ?_ ?_ ?_
  all_goals
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_comm B, Int.mul_comm O K, Int.mul_comm d]
    omega

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Nine.carry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Nine.carry
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Nine.enough_parts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Nine.enough_parts
/-- info: 'Cleap.Tests.REP154Six.mostly_decide' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mostly_decide
/-- info: 'Cleap.Tests.REP154Six.three_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms three_same
/-- info: 'Cleap.Tests.REP154Six.twin_alike' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms twin_alike

end Cleap.Tests.REP154Six
