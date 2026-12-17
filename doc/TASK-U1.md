# Task brief: step U1 (a theorem about a run: indexed rounds, one derivation, the returned model)

17 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-107-116.md` §§1–2 and item 3 of its order, `doc/REVIEW-K2-DESIGN.md` (W1), `doc/reports/REPORT-K2.md` §§2 and 4, and `doc/DESIGN.md` D36, D40, L17, L19, L24, Q20, Q26

## Goal and scope

Step K2 proves that the schedule witnesses a leaf: for **one term** `t` and a fixed joint derivation, every late enough round of the reference solver, with radius `j` and credit and nodes `2 ^ j`, witnesses it (`schedule_witnessed`). A user doesn't run one term. They run rounds, and the runner has a different interface (read on `main` at `0328e05`):

- `PStage` holds fuel, nodes and credit, and no index;
- `searchPStages S solver slice stop P sts acc` takes **one solver** for the whole list;
- `fairPStages` grows program fuel as well, so each round runs a different term `P (2 ^ j) Supply.root`.

Two things follow. A reference solver of fixed radius passed to the runner leaves a model outside its box at every stage (`refSolverC_not_progress` is already the reason). And applying `schedule_witnessed` at each fuel gives a threshold per fuel; nothing in that order of quantifiers makes the current stage catch up with its own threshold.

The second gap is in what a witness tells a client. `searchP_witnessed` takes the label `.witnessed m` and concludes that some valuation satisfies the branch and gives an instance. The list `m` is not in the conclusion. That is enough for presence, and too little for a client that shows the numbers as bindings, or a capsule that projects private variables away.

Parts, in stop order:

- **U1.0** Pin the fixed-radius run, as the negative control.
- **U1.1** Indexed rounds: the schedule selects the solver.
- **U1.2** The run theorem: one derivation carried through refinement.
- **U1.3** The witness stream of a long run, and early stopping.
- **U1.4** The returned model.
- **U1.5** A generated, refining example end to end.

Two tasks run beside this one:

- step P1 (in progress) edits `Cleap/Meta/Connect.lean`, `Typing.lean`, `Cleap/Bridge/Capability.lean`, `KicsLean/ScopedRepair.lean` and the typing tests, and still owns the pair-valued `t6` and the free product root;
- `doc/TASK-B2.md` edits `Cleap/Meta/Capability.lean`, `Cleap/Bridge/Extract.lean` and their tests.

You may edit `KicsLean/BranchRounds.lean`, `Schedule.lean`, `LocalDiscovery.lean`, `BranchSearch.lean`, `BranchPrune.lean`, add modules beside them, and add tests. Don't change the statements of `schedule_witnessed`, `witnessed_of_derivation`, `local_discovery`, `searchPStages_complete`, `searchPStages_present`, `searchP_witnessed` or `branch_witnessed`; add beside them, and derive the old runner as the constant case.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| I1 | The index | A round has an index `j`, and the schedule gives, for each index, the fuel, the nodes, the credit and the solver. The runner over a fixed solver is the constant case, with its theorems kept. |
| I2 | The radius | It is the solver's configuration, chosen by the schedule. It stays out of the logical store, out of the branch, and out of `Holds` (D40). |
| I3 | Replay | The witness stream tags an entry with the round's index beside its fuel. Two stages can have the same fuel and different solvers, and a presence claim is about the program at that fuel under that configuration. |
| I4 | One derivation | Start from one finite joint derivation at fuel `n`, with its branch, depth, valuation and value. Once the schedule's fuel reaches `n`, carry that **same** derivation to each later term by refinement (`JDerivation.mono`). The map and the log don't change, so the exact store and its model don't either. Don't choose a derivation per stage. |
| I5 | Branching | A bound common to the refinements `P m Supply.root` for `m ≥ n`, as a hypothesis (Q20). A bound per term is not enough for this argument. Weakening it to the prefixes visited is a later step. |
| I6 | One threshold | Factor the numerical part of `schedule_witnessed` (the stage from which radius, nodes and credit suffice) into a lemma that doesn't mention the term, and apply `witnessed_of_derivation` to each refined term. The result is one stage `J` for the run. It is an existence in `Prop`; no client computes it (L24). |
| I7 | The stream | With stopping off, a run of more than `J` rounds has the leaf's candidate, witnessed, in its stream, at every round from `J` on. With stopping on, the run either has it or ended earlier at an exhaustive round whose candidates cover the solution. Promise neither the same model nor a round that never ran. |
| I8 | The returned model | A corollary of `branch_witnessed`, for a non-empty log: there is a valuation `σ` with `b.Holds S σ` and the instance, and `σ` agrees with the returned `m` on the columns the log lists, through the decoding the exact store uses. Private columns stay private. The empty log is a separate case, where `m` carries nothing. `searchP_witnessed` stays, as the projection. |
| I9 | What is not claimed | Discovery of every source answer (Q26), refutation, a bound on work, or anything where the exact store is not built. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| N1 | The indexed runner at a constant solver equals `searchPStages`, round for round | Required |
| N2 | The threshold lemma (I6): for `d`, `A`, `slice`, a store width and a model's radius, a stage from which `width A d ≤ 2 ^ j`, the radius is reached, and the credit bound of `witnessed_of_derivation` holds. `schedule_witnessed` follows from it unchanged | Required |
| N3 | **The run theorem.** For a refining program, a joint derivation at fuel `n` with a non-empty log, an exact leaf store and a model, and a branching bound common to the later terms: there is `J` such that every round `j ≥ J` of the indexed schedule (fuel `2 ^ j`, reference solver of radius `j`, credit and nodes `2 ^ j`) has a witnessed candidate on the derivation's branch, which holds under the derivation's valuation | Required |
| N4 | The stream (I7), stopping off: for every run longer than `J`, membership in `witnesses`, tagged with index and fuel | Required for U1.3 |
| N5 | The stream with stopping on: membership, or an earlier exhaustive snapshot with a covering candidate (which `searchP_exhaustive` makes witnessed) | Required for U1.3 |
| N6 | The returned model (I8) | Required for U1.4 |
| N7 | A certificate check for N6 on a branch with two models: with the result held fixed, the numbers of the other model are rejected where they disagree on a listed column, and the presence theorem alone accepts both | Required for U1.4, as the control |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| Z1 | **The acceptance test.** A query with a shallow solution outside the first box (say `x = 4` at radius 0 to 3) beside a recursive sibling whose frontier grows with program fuel | The indexed run reports the shallow witness, at the stage N3 allows or earlier, and no round is exhaustive |
| Z2 | The same stages with a reference solver of fixed radius 3 and a closer that can't supply the model | No witness at any stage; credit grows and the label stays unresolved. This is the runner that forgets to change the solver |
| Z3 | A branch whose exact store is not built (a pair-typed column) | Unresolved at every stage, with its refusal reason; more credit doesn't help |
| Z4 | Two stages with equal fuel and different radius | The stream distinguishes them by index |
| Z5 | Stopping on, on a finite query | The run ends at its first exhaustive round, and N5's second case holds |
| Z6 | `sib` of step K2 | Witnessed as before, now through the run theorem |
| Z7 | (U1.5) A generated `@[logic]` query with an atom and a recursive sibling, with `Refining`, goodness and typing from the generator | N3 applied with every hypothesis discharged from generated evidence, or a list of the hypotheses that had to be proved by hand |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit re-pinned; new modules on the migration list of `scripts/check-classical.sh`.
- [ ] U1.0: Z2, Z3. U1.1: N1, Z4. U1.2: N2, N3, Z1, Z6.
- [ ] U1.3: N4, N5, Z5. U1.4: N6, N7. U1.5: Z7.
- [ ] `doc/TRACE.md` gains section 50. `doc/reports/REPORT-U1.md` is added.

## Out of scope

- From a source answer to a derivation (Q26), and discharging the exact store and the branching bound for a fragment.
- A general delivery interface for uncapped fee policies (D14); the slice stays the default.
- Parallel rounds under the indexed schedule, beyond checking that nothing breaks.
- Capsules over constrained computations. They follow, and need N6.

## What to report back

In `doc/reports/REPORT-U1.md`: the status of each criterion and theorem; **design findings** against D40, D36, L19 and I1–I9, with evidence (this matters most). In particular: whether the index should replace the fuel as the tag of a presence claim; what the common branching bound costs a generated query, and how it could be weakened to visited prefixes; whether the staged solver should be a field of the schedule or a function of the index; how far N6 is from what a capsule needs to project private variables; and which hypotheses of N3 the generator could discharge. Don't edit `doc/DESIGN.md`; propose changes in the report.
