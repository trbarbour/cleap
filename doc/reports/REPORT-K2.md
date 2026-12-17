# Report: step K2 (local discovery, a solver that makes progress, the counters; open items of the V2 record)

17 December 2026 · brief: `doc/TASK-K2.md` · design: `doc/DESIGN.md` D14, D25, D34, D38, D40, L19, Q18 · code: `KicsLean/RefSolver.lean` (new), `Cleap/Tests/SolverProgress.lean` (new) · trace: `doc/TRACE.md` §47

**Status: in progress.** Parts are delivered in stop order, one pull request per group: A0 and A1 first.

Every theorem depends on at most `propext` and `Quot.sound`, and the headline axioms are pinned. The statements of `Progress`, `delivery`, `delivery_stage`, `searchPStages_complete`, `searchP_spent_le` and `paired_ofF` are unchanged.

## 1. Criteria and theorems

| Item | Status | Evidence |
| --- | --- | --- |
| H1 (A0) | Done: on `x = 4` the test solver answers unknown, so the driver returns no model at any budget, and `¬ Progress combSolver` | `x4_sat`, `comb_unknown`, `solve_x4`, `not_progress` (`Cleap/Tests/SolverProgress.lean`) |
| H2 (A1) | Done: the reference solver is sound through the driver for every closer (`refSolverC_sound`, from `solve_model_sound`), and meets the staged law: for a store with a model `ρ`, radius `r ≥ max |ρ x|` over its columns and fuel `refFuel r Γ = 2 (2r + 3) ^ w` give a checked model, at every larger fuel too | `refSolverC_staged`, `refSolver_staged`, `ref_explore`, `vol_split` (`KicsLean/RefSolver.lean`) |
| H3 (A1) | Done, as the second alternative: no single radius meets `Progress`, whatever the closer (`x = r + 1` is unknown to it at every budget); the staged law is the contract it meets (§2) | `refSolverC_not_progress`, `refSolver_not_progress` |
| Y1 (A1) | Done: `x = 4`, `x = -3`, and `x + y = 9, x − y = 1` (model `(5, 4)`, outside the old box) give a checked model at the predicted radius and fuel and none one radius below; in a round, `2x = 8` is witnessed at the credit the law predicts (27 at slice 5), first at 15, never under `refSolver 3` or the test solver | `y1_fuel`, `y1_x4`, `y1_xm3`, `y1_two`, `y1_two_staged`, `y1_round_*` |
| Y2 (A1) | Done: every row of `Cleap/Tests/Prune.lean` (REPORT-C3b) gives the same view (labels, flags, nodes, fuel, calls) under the old solver and under the reference solver with the old solver's closures as its closer. Without a closer, the rows the old solver closed stay unresolved; no row loses soundness | `y2_rows`, `y2_b2_open` |

## 2. Design findings

**What one unit of solver fuel buys (W2).** In the reference solver one unit is one call, and one call makes one split or proposes one point, after reading each atom of the store once per column. The enumeration of a box is a tree of such calls, never one call. The proof counts cells: a split at the lower bound of an open column divides the cells of the clipped box `[-(r+1), r+1]^w` between its children (`vol_split`), and a tree that divides `V` cells makes at most `2V − 1` calls (`ref_explore`). So `refFuel r Γ = 2 (2r + 3) ^ w` suffices, and the bound reads the store's own bounds: in `y1_round_*` the store's `x ≥ 0` leaves 6 cells, 11 calls, and the first witnessing leaf fuel is 10.

**Should the driver pass fuel to a solver (D40, W1)?** `Progress` asks one function of the store to find a model once the driver's budget is large enough. A solver that does bounded work per call and receives no fuel can grow its effort only through the store, so a fixed radius fails `Progress` (H3). Two ways out, both open: pass the stage (or the remaining budget) to the solver, which is what the staged law assumes; or let the solver keep its radius in the store, as a counter column split like any other (a fixed solver could then meet `Progress` with the driver unchanged, at the price of one reserved column). Recommendation: pass the stage, as D40 already allows ("an explicit stage input"), and keep `Progress` as the sufficient law it is.

**Progress and refutation are separate (W3).** The box alone refutes nothing; with a closer it decides every C3b row as the old solver did. A test backend is the pair: a closer for refutation, the box for models.
