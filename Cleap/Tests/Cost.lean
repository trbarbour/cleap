import Cleap.Tests.Fairness
import KicsLean.Cost

/-!
# Cleap.Tests.Cost: inspections, fuel and nodes for addition (step F1, F1.4)

doc/TASK-F1.md, T8 (C1–C6 and the replay bound); `KicsLean/Cost.lean`.

| Mode | Inspections of `a` (`addT`) | Fuel needed (`add.L`) | Search nodes |
| --- | --- | --- | --- |
| ground `a + b` | `a + 1` (C2) | 0 (C3) | 1 at every fuel (`ground_nodes`) |
| `a` a hole (narrowing) | `a + 1` | exactly `a + 1` (C4) | grows with the target (`sumTo_nodes`) |

Fuel is narrowing depth, not work: the ground mode inspects as much as the narrowing mode and
needs no fuel at all. The search's node count is a third measure: one probe per node.
-/

namespace Cleap.Tests.Cost

open KicsLean (searchAt)

/-- `a + b` on ground numerals, as a program of the reference. -/
def ground (a b : Nat) : KicsLean.Program KicsLean.N.L := fun n _ =>
  KicsLean.add.L n (KicsLean.N.L.ofNat a) (KicsLean.N.L.ofNat b)

theorem probe_ofNat (D : KicsLean.DecisionMap) :
    ∀ k, KicsLean.N.L.probe D (KicsLean.N.L.ofNat k) = .value (KicsLean.N.L.ofNat k)
  | 0 => rfl
  | k + 1 => by
    simp only [KicsLean.N.L.ofNat, KicsLean.N.L.probe, probe_ofNat D k, KicsLean.Probe.map]

/-- **C6, ground mode.** The search of a ground sum visits exactly one node, at every fuel
(0 included) and every positive budget, and reports the sum. -/
theorem ground_nodes (a b n budget : Nat) (hb : 1 ≤ budget) :
    (searchAt (ground a b) n budget).nodes = 1 ∧
      (searchAt (ground a b) n budget).answers.map (·.value) = [KicsLean.N.L.ofNat (a + b)] := by
  obtain ⟨b', rfl⟩ : ∃ b', budget = b' + 1 := ⟨budget - 1, by omega⟩
  have hp : KicsLean.Normalize.probe [] (ground a b n KicsLean.Supply.root) =
      .value (KicsLean.N.L.ofNat (a + b)) := by
    show KicsLean.N.L.probe [] _ = _
    simp only [ground, KicsLean.N.L.add.L_ofNat, probe_ofNat]
  cases b' with
  | zero => simp [searchAt, KicsLean.bfs, KicsLean.visit, hp, KicsLean.children, KicsLean.record]
  | succ b'' =>
    simp [searchAt, KicsLean.bfs, KicsLean.visit, hp, KicsLean.children, KicsLean.record]

/-- **C6, narrowing mode.** `sumTo k` narrows its free `x`: the nodes per round grow with the
target, at fuel `k + 1` (exhaustive for `k = 3`). -/
theorem sumTo_nodes :
    (searchAt (SumTo.sumTo.R (n 0)).run 1 1000).nodes = 4 ∧
    (searchAt (SumTo.sumTo.R (n 1)).run 2 1000).nodes = 7 ∧
    (searchAt (SumTo.sumTo.R (n 3)).run 4 1000).nodes = 13 ∧
    (searchAt (SumTo.sumTo.R (n 3)).run 4 1000).flags.exhaustive = true := by
  decide +kernel

/-- **C1, C2** on examples: the twin computes the sum and counts `a + 1` inspections. -/
example : KicsLean.addT 3 4 = (7, 4) := rfl

/-- **The replay bound** on a run: `sumTo 3` under the fair schedule (base 16) stops at stage 2
after 6 + 9 + 13 nodes; the bound for stage 2 is `16 * 2 ^ 3 - 16 = 112`. -/
theorem sumTo3_replay :
    ((SumTo.sumTo.R (n 3)).searchFair 4).perRound = [(1, 6, 1), (2, 9, 1), (4, 13, 2)] ∧
    ((SumTo.sumTo.R (n 3)).searchFair 4).totalNodes = 28 := by
  decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.Cost.ground_nodes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ground_nodes

end Cleap.Tests.Cost
