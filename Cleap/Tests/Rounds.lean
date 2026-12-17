import Cleap.Tests.Prune
import KicsLean.BranchRounds

/-!
# Tests of the rounds of the pruned search (step C3c, part 1)

The terms of `Cleap.Tests.Branch` under `searchPStages`, with `combSolver` and slice 5. Each row
shows the snapshot (as `pview`), the witness stream (fuel and model) and per round its fuel,
credit, nodes and fuel spent.

* B1 over credits 0, 5, 10: unresolved, still unresolved, then refuted; the run stops at the
  first exhaustive round.
* The snapshot never mixes rounds: when an exhaustive round is followed by a round with no credit,
  the snapshot is the later, unresolved one, as D23 says (the last round's result).
* B9 over credits 0 and 40: the witness stream holds the second round's witness only, tagged
  with its fuel.
* A fuel-dependent program: the witness is tagged with the fuel of the round that found it.
* B6 under the coupled schedule: stops at stage 1 with both values witnessed.
* No stages: the snapshot is not exhaustive (R2).
* Spent fuel per round is at most its credit, and the sum at most the stages' (R5).
-/

namespace Cleap.Tests.Rounds

-- The seven-part rows need a larger instance search for their decidable equality.
set_option synthInstance.maxSize 1024

open KicsLean
open Cleap.Tests.Branch
open Cleap.Tests.Prune (pview)
open Cleap.Tests.ExactStore (natCtx combSolver)
open Cleap.Tests.Constrained (xId)

/-- B9's term: an atom guard over the hole. -/
def b9t : KicsLean.N.L := .guard g1 (.atom twoX) (.hole xId)

/-- What a run shows: the snapshot, the witness stream and the rounds. -/
def rview (r : PRounds KicsLean.N.L) :
    (List (Nat × Bool × List Int) × Bool × Bool × List Refusal × Nat × Nat × Nat) ×
      List (Nat × List Int) × List (Nat × Nat × Nat × Nat) :=
  (pview r.last,
    r.witnesses.map (fun p => (p.1, match p.2.label with
      | .witnessed m => m
      | .unresolved => [])),
    r.perRound.map fun q => (q.1.fuel, q.1.credit, q.2.1, q.2.2))

/-- B1 over rising credit: the third round refutes it and the run stops there. -/
theorem r_b1 : rview (searchPStages natCtx combSolver 5 true (fun _ _ => b1)
    [⟨1, 10, 0⟩, ⟨1, 10, 5⟩, ⟨1, 10, 10⟩, ⟨1, 10, 20⟩] PRounds.start) =
    (([], false, true, [], 2, 10, 2), [], [(1, 0, 3, 0), (1, 5, 3, 5), (1, 10, 2, 10)]) := by
  decide +kernel

/-- Without `stop`, a round with no credit after the exhaustive one gives the snapshot: the
snapshot is the last round's, never a mix. -/
theorem r_b1_last : rview (searchPStages natCtx combSolver 5 false (fun _ _ => b1)
    [⟨1, 10, 0⟩, ⟨1, 10, 10⟩, ⟨1, 10, 0⟩] PRounds.start) =
    (([(2, true, [])], true, false, [], 3, 0, 1), [], [(1, 0, 3, 0), (1, 10, 2, 10), (1, 0, 3, 0)]) := by
  decide +kernel

/-- B9 over credits 0 and 40: one witness, from the second round. -/
theorem r_b9 : rview (searchPStages natCtx combSolver 5 true (fun _ _ => b9t)
    [⟨1, 10, 0⟩, ⟨2, 10, 40⟩] PRounds.start) =
    (([(1, false, [1])], false, true, [], 2, 40, 2), [(2, [1])], [(1, 0, 2, 0), (2, 40, 2, 40)]) := by
  decide +kernel

/-- Without `stop`, the stream keeps the witness of every round (duplicates kept). -/
theorem r_b9_stream : rview (searchPStages natCtx combSolver 5 false (fun _ _ => b9t)
    [⟨1, 10, 40⟩, ⟨2, 10, 40⟩] PRounds.start) =
    (([(1, false, [1])], false, true, [], 2, 40, 2), [(1, [1]), (2, [1])],
      [(1, 40, 2, 40), (2, 40, 2, 40)]) := by
  decide +kernel

/-- A program whose answer needs fuel 2: the witness is tagged with fuel 2. -/
def grows : Program KicsLean.N.L := fun n _ => if n < 2 then b1 else b9t

theorem r_grows : rview (searchPStages natCtx combSolver 5 true grows
    [⟨1, 10, 0⟩, ⟨2, 10, 40⟩] PRounds.start) =
    (([(1, false, [1])], false, true, [], 2, 40, 2), [(2, [1])], [(1, 0, 3, 0), (2, 40, 2, 40)]) := by
  decide +kernel

/-- B6 under the coupled schedule (nodes 5, credit 10 at stage 0): stage 0 starves the leaves,
stage 1 witnesses both values and stops. -/
theorem r_b6 : rview (searchPStages ctx6 combSolver 5 true (fun _ _ => b6) (fairPStages 5 10 3)
    PRounds.start) =
    (([(1, false, [0]), (1, false, [1])], false, true, [], 5, 20, 4), [(2, [0]), (2, [1])],
      [(1, 10, 5, 10), (2, 20, 5, 20)]) := by
  decide +kernel

/-- **R2** on a row: no stages, not exhaustive. -/
theorem r_nil : rview (searchPStages natCtx combSolver 5 true grows [] PRounds.start) =
    (([], false, false, [], 0, 0, 0), [], []) := by
  decide +kernel

/-- **R5** on a row: the fuel spent over B6's rounds is at most the schedule's credit. -/
theorem r_b6_spent :
    natSum ((searchPStages ctx6 combSolver 5 true (fun _ _ => b6) (fairPStages 5 10 3)
      PRounds.start).perRound.map (·.2.2)) ≤ natSum ((fairPStages 5 10 3).map (·.credit)) := by
  decide +kernel

end Cleap.Tests.Rounds
