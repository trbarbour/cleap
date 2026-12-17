# Report: step K1 (resource contracts: credit delivery, the fuel unit, solver progress, task limits)

17 December 2026 · brief: `doc/TASK-K1.md` · design: `doc/DESIGN.md` D14, D23, D25, L3, L10, L19, Q18 · code: `KicsLean/BranchDelivery.lean`, `SolverProgress.lean`, `BranchParTasks.lean`, `BranchReserve.lean` (new), `KicsLean/BranchPrune.lean` (`FeePolicy`), `KicsLean/ParallelTasks.lean` (the `k = 0` contract), `Cleap/Tests/ResourceContracts.lean`, `Cleap/Tests/ReservePolicy.lean` (new) · trace: `doc/TRACE.md` §42

**Status: complete.** K1.0, K1.1, K1.2 and K1.4 in PR 94; K1.3 (the leaf reserve) in a follow-up PR (§3).

> **Credit reaches the leaf, and the bound is tight on a chain.** Along a path of depth `d` with at most `A` children per step and `m` fee-paying steps, the leaf keeps at least `credit / A ^ d − m · slice` (`delivery`). So from an explicit stage of `fairPStages` on, the leaf has any fuel `L` asked for (`delivery_stage`). On a chain of three guards with slice 5, the predicted credit (16) is exactly the first credit that witnesses the leaf (`p3_*`). Witnessing also needs the solver to make progress (`Progress`, a hypothesis). The solver that always answers unknown never witnesses a branch with a log, at any credit (`unknown_unresolved`).

Every theorem depends on at most `propext` and `Quot.sound`, and the axioms are pinned. The statements of `searchP_spent_le`, `searchPStages_complete`, `searchPStages_present`, `parPTasks_eq` and `parRoundChunked_eq` are unchanged.

## 1. Criteria and theorems

| Item | Status | Evidence |
| --- | --- | --- |
| K1 (one level) | Done: a kept child among `k ≤ A` children keeps at least `s / A` less its charge (0 with an empty log, `slice` otherwise) | `split_ge`, `kept_share_ge` |
| K2 (a path) | Done: `credit / A ^ d − m · slice` | `CreditPath`, `delivery` |
| K3 (a stage) | Done: at least `L` once `(L + m · slice) · A ^ d ≤ cbase · 2 ^ j`; such a stage exists when `cbase > 0` | `delivery_stage`, `exists_stage` |
| K4 | Done under `Progress`: a branch with a satisfiable store is witnessed from a leaf fuel on; with K3, from an explicit stage on, once the round answers it. Satisfiability follows from a covered solution (`satisfiable_of_true`) | `leafLabel_witnessed`, `searchP_witnessed_of_progress`, `witnessed_on_path` |
| K5 | Done: the unknown solver leaves every branch with a log unresolved, at any credit; atom-free answers are still witnessed | `unknown_unresolved`, `unknown_empty_log`, `k5_b6`, `k5_b6_more`, `k5_atomFree` |
| K6 | Done: calls are at most the charged children of the visited nodes plus the answers with a log, counted by a ghost counter that provably changes nothing. A call can cost no fuel | `searchP_calls_le`, `gbfs_ghost`, `k6_call_no_fuel` |
| K7 | Done: the pruned search and its theorems are stated once for any `FeePolicy`; the reserve policy has the work account, soundness, coverage and witnesses by instantiation | `FeePolicy`, `searchP_reserve_spent_le`, `searchP_reserve_sound`, `searchP_reserve_covers`, `searchP_reserve_witnessed`, `reserve_keeps`, `reserve_fee_le_slice` |
| P1 | Done: `b6` at credit 10 is starved under the slice and witnessed under the reserve (slice 5, reserve 1) at the same credit. Least credit that witnesses both candidates: 2 under the reserve; the slice leaves both unresolved up to 10. The chain of P3 needs 16 under the slice and 1 under the reserve | `b6_starved`, `p1_b6_reserve`, `p1_least`, `p1_chain3` |
| P2 | Done: table in §3. No row loses soundness (K7) | `p2_*` (`Cleap/Tests/ReservePolicy.lean`) |
| K8 | Done: the chunked pruned round equals `parP` for every `k` and schedule, with at most `k` tasks (none for `k = 0`) | `parPChunked_eq`, `pTaskCount_le_limit` |
| K9 | Done: the binding round with `k = 0` starts no task and equals its model. Before this step `k = 0` meant one chunk, and a task when live | `taskCount_le_limit`, `parRoundChunked_eq` (unchanged) |
| P3 | Done: K3's prediction equals the first witnessing credit on a chain of three guards | `p3_leaf`, `p3_unresolved`, `p3_witnessed`, `p3_prediction` |
| P4 | Done: task counts 0, 1, 2, 4 for the binding round, and 0, 1, 2, 2 for the pruned round; results equal the model | `p4_binding`, `p4_pruned` |
| P5 | Done: both completion orders and real tasks (`#guard`) | `p5_k0`, `p5_k1_rev`, `p5_k8_rev` |

## 2. Design findings

**The delivery bound (C2).** Its shape is `credit / A ^ d − m · slice`. Division costs a factor `A` per level, the fee a constant per charged level, so the loss to fees does not grow with the credit and the bound is unbounded in it. **`split`'s larger-shares-first rule is neutral for the bound.** Every share is at least `⌊c / k⌋` whichever child gets the remainder, and the bound uses only that. It would matter only for a bound that tracks the remainder, which a worst-case path cannot use. The bound is tight on a chain (`A = 1`), where it is exact.

**D14, the unit.** It is confirmed: a call can cost no fuel (B1 at credit 0, one call, nothing spent). So fuel and calls are separate accounts, as C1 decided, and `calls` has its own bound (K6). Proposal for D14: "the unit is solver fuel; calls are counted apart and bounded by K6."

**K6, refuting again below an atom.** Every child of a node whose log is not empty pays a fee and a call, the children of a choice below a posted atom included, though they inherit the same log. The bound is tight in that sense: B6's four calls are two guard checks and two leaves. Re-refuting is worth its calls only where the log or the bindings changed, because only then can the store differ. Proposal: charge a child only when its log or map differs from its parent's, and keep the parent's verdict otherwise. That is a later change to `prune`. The call account above is the baseline it should be measured against.

**L19, three notions, two obligations.** Reaching and covering come from `searchPStages_complete`, and delivery from `delivery_stage`. The witness needs `Progress`, which is not derivable: `unknownSolver` satisfies every theorem of C3b and never witnesses. **Is `Progress` right for the present solver?** It is the weakest form the proof needs, with a fuel threshold per store. Because fuel is the solver's own budget, a solver that searches models by size meets it without a separate bound on model size. A solver that enumerates models with no bound would need one, which `Progress` would then hide inside its threshold. Proposal for L19: name `Progress` as the third obligation, with `unknownSolver` as its witness of necessity.

**C7, `k = 0`.** It now means inline, for both rounds. The old `max k 1` meant one task at `k = 0`, which contradicted "a limit of `k` means at most `k` tasks". Pinned: `taskCount t3 2 100 0 = 0` (was 1 when live).

**C8, the repeated prefix.** Not re-measured here. REPORT-N5's measurement stands: each pruned round probes its prefix once before it forks, and the chunked round changes only how workers are grouped. No speed-up is claimed.

## 3. K1.3: the leaf reserve

**How it is built.** `FeePolicy` (in `KicsLean/BranchPrune.lean`) says how much of its share a child with a log may spend on a check; `fee` caps it by the share. `prune`, `pvisit`, `pbfs`, `searchP` and every theorem of step C3b now take a policy. A number coerces to the slice policy (`FeePolicy.slice`), so every caller and every protected statement reads as before and elaborates to the same search; no proof above `BranchPrune` changed. `FeePolicy.reserve slice r` lets a check take at most `slice` of what the share holds above `r` (C6). I preferred this to a parallel pipeline: one set of theorems, and K7 is an instantiation (`KicsLean/BranchReserve.lean`).

**P2, the benchmarks of REPORT-C3b** (slice 5; reserve: slice 5, reserve 1; same credits as `Cleap/Tests/Prune.lean`):

| Row (credit) | Slice: witnessed / refuted / unresolved, fuel, calls | Reserve: same |
| --- | --- | --- |
| B2 (10) | 0 / refuted at guard / 0, 10, 2 | 0 / refuted at guard / 0, 9, 2 |
| B3 (40) | 1 / – / 0, 40, 2 | 1 / – / 0, 40, 2 |
| B4 (10) | 0 / refuted / 0, 5, 1 | 0 / refuted / 0, 5, 1 |
| B5 (10) | 0 / refuted / 0, 10, 2 | 0 / refuted / 0, 9, 2 |
| B6 (40) | 2 / – / 0, 40, 4 | 2 / – / 0, 40, 4 |
| B6 (10), P1 | 0 / – / 2, 10, 4 | **2** / – / 0, 10, 4 |
| B8 (40) | 1 / – / 0, 0, 0 | 1 / – / 0, 0, 0 |
| B9 (40) | 1 / – / 0, 40, 2 | 1 / – / 0, 40, 2 |
| wide (40) | 0 / refuted, 2 nodes / 0, 10, 2 | same |
| B4 reversed (40) | 0 / refuted / 0, 10, 2 | same |
| wide (6) | 0 / refuted, 2 nodes / 0, 6, 2 | 0 / – / **7**, 11 nodes, 6, 9 |
| B1 (6) | refuted at guard, 2 nodes | refuted at the leaf, 3 nodes |

**Finding: neither policy dominates.** The reserve gives the leaf its fuel at small credits (B6 witnessed from credit 2 against 11 and more; the P3 chain from 1 against 16). It costs guard checks deeper down: below a second guard the share can be all reserve, so the check is skipped. `wide` at credit 6 then searches its eight-way choice and returns seven unresolved candidates where the slice refutes in two nodes. So **the default stays the slice**, and the reserve is selected by passing `FeePolicy.reserve` (C6 as written).

**On the reserve's form.** A constant reserve is what the rows show; its failure is the deep guard with a small share. A fraction of the share would fail the same way at small credits. Growing the reserve with the stage, against a constant slice, keeps both: at early stages the guards are checked as now, and once `delivery_stage` says the leaf would get `L` anyway, a reserve of `L` costs the guards nothing they would use. Proposal for D25: keep `FeePolicy` as the parameter, and let a staged round choose `reserve 0` up to the stage of K3 and `reserve L` after it. Not built here; `FeePolicy.allow` sees the share only, so a staged policy is a policy per stage, which `fairPStages` can pass without changing the pipeline.
