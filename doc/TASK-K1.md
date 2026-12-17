# Task brief: step K1 (resource contracts: credit delivery, the fuel unit, a leaf reserve, task limits)

16 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-63-79.md` (sections on C3b, C3c and N5, and item 4 of its sequence), `doc/reports/REPORT-C3b.md`, `doc/reports/REPORT-N5.md`, and `doc/DESIGN.md` D14, D23, D25, L3, L10, L19, Q18

## Goal and scope

Step C3b threads one solver credit through a round, and `fairPStages` grows it. Soundness and the bound `spent ≤ credit` are proved. Nothing yet says that a satisfiable path ever gets enough credit at its leaf, and Astra's review separates three notions that the design had run together (L19):

1. the search **reaches** a candidate;
2. a candidate **covers** a concrete solution;
3. the solver returns a checked **witness** for it.

The first two follow from growth of fuel and nodes (step F1, `searchPStages_complete`). The third needs two more facts, which must stay apart: credit arrives at the leaf, and the solver makes progress with it. This step proves the first, states the second as a hypothesis with a negative control, and settles three smaller contracts.

Parts, in stop order:

- **K1.0** Pin the current behaviour.
- **K1.1** The credit-delivery lemma.
- **K1.2** Solver progress as a named hypothesis, and eventual witnessing under it.
- **K1.3** A leaf reserve, compared with the present slice policy.
- **K1.4** The task limit: `k = 0`, and the pruned parallel round.

Two tasks run in parallel:

- steps N2b and N2c (N2a is merged, `doc/reports/REPORT-N2.md`) rename the raw relation, make the public `answers` the sorted one, and edit `KicsLean/Meaning.lean`, `SortedAnswers.lean`, the capability statement and the generator;
- `doc/TASK-V2.md` adds modules under `Cleap/Bridge/` and `Cleap/Source/`.

You may edit `KicsLean/BranchPrune.lean`, `BranchRounds.lean`, `BranchPar.lean`, `ParallelTasks.lean`, add modules beside them, and edit `Cleap/Tests/Prune.lean`, `Rounds.lean`, `ParPrune.lean`, `ParallelTasks.lean`. Don't change the statements of `searchP_spent_le`, `searchPStages_complete`, `searchPStages_present`, `parPTasks_eq` or `parRoundChunked_eq`; if a part needs one changed, stop and report.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Inputs

- `KicsLean/BranchPrune.lean`: `fee`, `prune`, `split`, `pvisit`, `pbfs`, `searchP`, `leafFuel`, `leafCall`, `PSearchResult` (`spent` is fuel, `calls` is invocations).
- `KicsLean/BranchRounds.lean`: `PStage`, `fairPStages base cbase k` (fuel `2^j`, nodes `base * 2^j`, credit `cbase * 2^j`).
- `KicsLean/BranchPar.lean`: `parP`, `parPTasks` (one task per frontier worker).
- `KicsLean/ParallelTasks.lean`: `chunksOf k` cuts into `max k 1` chunks; `taskCount_le`.
- `Cleap/Tests/Prune.lean`: `b6_starved`, credit 10 and slice 5.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| C1 | The unit | Credit, `fee`, `slice`, `leafFuel` and `spent` are solver fuel. `calls` counts invocations and is bounded separately. Rebuilding stores and checking certificates are outside both. Names and doc comments say so. |
| C2 | Delivery (what is proved) | For a fixed finite path through the tree at a fixed program fuel, with splits of arity at most `A` and `m` guard charges of at most `slice` each, the credit left at its leaf has an explicit lower bound in the round's credit, and the bound is unbounded as the credit grows. So for every target `L` there is a stage of `fairPStages` from which the leaf's fuel is at least `L`, given that the path is visited and none of its branches is refuted. |
| C3 | Delivery (what is not claimed) | Nothing about the solver. A path that the node budget cuts is the business of reaching, not delivery. A refuted branch is excluded by hypothesis; for a satisfiable log it follows from the soundness of `refute`, which may be used. |
| C4 | Progress | `Progress solver`: for every satisfiable list of atoms there is a fuel from which the solver returns a checked model. It is a hypothesis on a solver, proved for none in this step. Eventual witnessing is delivery plus progress plus reaching. |
| C5 | Negative control | A solver that always answers unknown never yields a witnessed candidate, at any stage, for a branch whose log is satisfiable and not empty. A leaf with an empty log is witnessed without the solver (`leafLabel`), and that stays. This is a theorem, and it shows C4 can't be dropped. |
| C6 | Leaf reserve | A second policy beside the present one: a guard check may take at most `slice` of what its share holds above a reserve kept for the leaf. Both policies satisfy `spent ≤ credit` and the theorems of C3b. The default changes only if the comparison (K1.3) supports it; otherwise both stay, selected by a parameter. |
| C7 | Task limit | A limit of `k` means at most `k` tasks. `k = 0` runs inline, with no `Task.spawn`. The same contract for the binding round and the pruned round. The result equals the pure model for every `k`. |
| C8 | What a task bound is | A bound on tasks created. Not on repeated prefix work, and not on elapsed time. The report measures the prefix probed twice (REPORT-N5) and doesn't claim a speed-up. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| K1 | A share after one level: a child of a node with share `s` among at most `A` children keeps at least `s / A - slice` (in the form `split` supports) | Required |
| K2 | The delivery bound along a path of depth `d` with `m` guards (C2) | Required |
| K3 | From some stage of `fairPStages` on, the leaf fuel of that path is at least `L` | Required |
| K4 | Eventual witnessing under `Progress` (C4), for a solution that `searchPStages_complete` covers on a branch with a non-empty log | Required for K1.2 |
| K5 | The unknown solver never witnesses a branch with a non-empty log (C5); an atom-free answer is still witnessed under it | Required for K1.2 |
| K6 | `calls` is at most the number of children passed to `prune` with a non-empty log, plus the number of answers with a non-empty log. Every child of a visited node counts, the children of a choice below a posted atom included, since each inherits the log and pays a fee. An example has `calls > 0` and `spent = 0` | Required |
| K7 | The reserve policy satisfies `spent ≤ credit`, and soundness and coverage carry over | Required for K1.3 |
| K8 | A chunked pruned round equals `parP`, and creates at most `k` tasks; with `k = 0`, none | Required for K1.4 |
| K9 | The binding round with `k = 0` creates no task and equals its model | Required for K1.4 |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| P1 | `b6_starved` under both policies | Starved under the slice policy (unchanged); witnessed under the reserve, at the same credit if the reserve allows, else the least credit is reported |
| P2 | The benchmarks of REPORT-C3b under both policies | A table: candidates witnessed, refuted and unresolved, fuel spent, calls. No row loses soundness. |
| P3 | A deep path with a guard at every level | The stage K3 predicts is at or after the first stage that witnesses it |
| P4 | `k = 0`, `1`, `2` and more than the number of workers, both rounds | Results equal to the model; task counts 0, 1, at most 2, at most the number of workers |
| P5 | The schedule permutation test of C4 on the chunked pruned round | Unchanged results |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit re-pinned.
- [ ] K1.0: K6 and the current `k = 0` behaviour pinned. K1.1: K1–K3, P3.
- [ ] K1.2: K4, K5. K1.3: K7, P1, P2. K1.4: K8, K9, P4, P5.
- [ ] `doc/TRACE.md` gains section 42. `doc/reports/REPORT-K1.md` is added.

## Out of scope

- Proving `Progress` for the linear integer solver.
- Refunds of unspent guard credit, and caching of stores (REPORT-C3b's deferred items), beyond what C6 needs.
- Changing the default schedule of `Refining.search` (Q18).
- Deeper fork levels, cancellation and the first-answer `IO` API.
- Counts over constrained capsules (the witness stream stays out of the count interface, D23).

## What to report back

In `doc/reports/REPORT-K1.md`: the status of each criterion and theorem; **design findings** against D14, D25, L19 and C1–C8, with evidence (this matters most). In particular: the shape of the delivery bound and whether `split`'s larger-shares-first rule helps or hurts it; whether the reserve should be a constant, a fraction of the share, or grow with the stage; whether refuting again at every choice child below an atom (K6) is worth its calls, or the check should run only where the log or the bindings changed; whether `Progress` is the right hypothesis for the present solver or needs a bound on model size; and what the pruned round's repeated prefix costs. Don't edit `doc/DESIGN.md`; propose changes in the report.
