# Task brief: step K2 (local discovery, a solver that makes progress, the counters; and the open items of the V2 record)

17 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-81-95.md` §2 ("What the V2 examples establish") and §3, `doc/reports/REPORT-K1.md`, `doc/reports/REPORT-V2.md`, and `doc/DESIGN.md` D14, D25, D34, D38, D40, L19, Q18

## Goal and scope

Step K1 proved that credit reaches the leaf of a path (`delivery`, `delivery_stage`) and that, under `Progress`, a branch at the end of such a path is witnessed once the round answers it (`witnessed_on_path`). Two gaps remain between that and "running longer finds a witness" (L19, D40).

**The test solver fails `Progress`.** Run on `main` at `09eee4e` (Lean 4.25.0), with `combSolver` copied from `Cleap/Tests/ExactStore.lean`:

```lean
def x4 : List Atom := [.eq ⟨[1], -4⟩]                    -- the store x = 4
theorem x4_sat : ∃ ρ, Models ρ x4                        -- by the model [4]
theorem comb_unknown : combSolver x4 = .unknown := rfl   -- its box tries 0..3
theorem solve_x4 : ∀ f, (solve combSolver f x4).findSome? Leaf.modelOf = none
theorem not_progress : ¬ Progress combSolver             -- axioms: propext, Quot.sound
```

`solveW` passes no fuel to the solver, and an unknown ends the attempt, so more fuel repeats the same answer. This is a limit of the test solver, not a soundness defect.

**Nothing proves the round answers the branch.** `searchPStages_complete` starts from an exhaustive last round. `witnessed_on_path` assumes the credit path and that the answer is in the round. An infinite sibling can keep every round from being exhaustive while a shallow solution is found at once.

The brief has two independent halves. Half A (parts A0 to A6) is the K1 follow-up. Half B (parts R1 and R2) closes the items Astra found open in the V2 record. Parts, in stop order within each half:

- **A0** Pin `not_progress` beside the unknown-solver control.
- **A1** A reference solver with staged progress.
- **A2** Local discovery for a finite successful joint derivation.
- **A3** Delivery for any policy with a uniform charge cap; the sharper bound for a known path.
- **A4** The counters named apart; `p1_least` completed.
- **A5** The prefix of a pruned round: bind the level once, and measure.
- **A6** (Optional) Reuse of a checked result on an identical solver input.
- **R1** `Supp` gains a guard case.
- **R2** The requested V4 and T4, and T5's missing refusal.

`doc/TASK-B1.md` and `doc/TASK-P1.md` run before or beside this step. B1's part B1.5 changes the type of the `refused` field of a round's result; if it lands while you work in `BranchPrune.lean` or `BranchPar.lean`, merge it first. P1 owns the pair-valued form of T6.

You may edit `KicsLean/SolverProgress.lean`, `BranchDelivery.lean`, `BranchReserve.lean`, `BranchPrune.lean`, `BranchPar.lean`, `BranchParTasks.lean`, add modules beside them, edit the solver and policy tests, and for half B add modules under `Cleap/Bridge/` and edit `PairComplete.lean` (`Supp` only) and `ExtractRecTests.lean`. Don't change the statements of `Progress`, `delivery`, `delivery_stage`, `searchPStages_complete`, `searchP_spent_le` or `paired_ofF`.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above; half A before half B.**

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| W1 | What `Progress` is | A law of a solver with its driver, optional and sufficient (D40). The statement stays. A weaker law over the stores the compiler can produce may be added beside it, if a proof needs it. |
| W2 | The reference solver | It enumerates boxes of growing radius over the columns the store mentions, negative values included for unrestricted columns. The radius is an explicit input, taken from the stage or from resumable state. One solver step never stands for a whole enumeration: state what one unit of fuel buys. |
| W3 | Staged progress | For a store with a model, the radius `max |ρ x|` over its columns suffices. Prove the staged law: from the stage whose radius reaches it, with the fuel that radius costs, the driver returns a checked model. Refutation of unsatisfiable stores is not claimed. |
| W4 | Local discovery | For a finite successful joint derivation at fuel `n`, with a well-typed coherent valuation: its decisions survive refinement with fuel and certified pruning (a sound refutation can't drop a satisfiable branch), a breadth-first prefix of bounded size contains its path, and so from some stage on the round has a credit path to its branch and answers it. No exhaustive round is assumed. Bounded branching may be a hypothesis (Q20). |
| W5 | Thresholds | Along the path the store changes at each posted atom. The progress threshold is taken for the leaf's store, which is fixed for a fixed derivation. Say so in the statement; don't quantify one threshold per store over a changing sequence. |
| W6 | The combined theorem | Discovery, delivery and progress give: a witnessed candidate that covers the derivation's solution, from an explicit stage on. The witness shows the covering region is not empty. It need not be the derivation's own valuation. |
| W7 | Policies | Delivery is restated for any `FeePolicy` with a uniform cap on what a check may take (`reserve_fee_le_slice` gives the reserve its cap). A policy that may take the whole share has no delivery bound; pin one. |
| W8 | The sharper bound | For a known path, compute the requirement backwards: `r` becomes `k * (r + c)` at an edge with `k` children and cap `c`. Prove it sufficient, and compare with `delivery_stage`. |
| W9 | Counters | Three names: check attempts (what `calls` counts today), invocations of the solver, and fuel allocated. A failed store build is an attempt with no invocation. |
| W10 | The default | The slice stays the default. No staged switch to a reserve. If schedules are compared, interleave occasional reserve rounds with an unbounded run of ordinary rounds, and measure time to first witness and to certified closure apart. |
| W11 | Reuse (A6) | Only for an identical compiled solver input, column order included, with the same solver and allowance. Never reuse an unknown to suppress an attempt with more fuel. Check a stored model again, against the branch, before publishing it. No refund of saved fees. |
| W12 | `Supp.guard` | A guarded term's support is the roots its bindings read, alias targets included, with the support of the continuation. Operands of a unifier stay `NoAtom`. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| H1 | `¬ Progress combSolver`, and the unknown result at every budget on `x = 4` | Required, pinned |
| H2 | The reference solver is sound through the driver (it inherits `solve_models_iff`) and meets the staged law W3 | Required |
| H3 | The reference solver meets `Progress`, or a precise statement of why the staged law is the right one and `Progress` as stated is not met | Required |
| H4 | Local discovery (W4) | Required |
| H5 | The combined theorem (W6), for the reference solver with no progress hypothesis left | Required for A2 |
| H6 | An infinite sibling: a program with a shallow joint solution and a branch that never ends has no exhaustive round, and its solution is witnessed from an explicit stage | Required, as the example that separates H5 from `searchPStages_complete` |
| H7 | Delivery for capped policies (W7); a counterexample policy without a cap | Required for A3 |
| H8 | The backward bound is sufficient (W8); 34 against 44 for two binary edges, cap 5, target 1 | Required for A3 |
| H9 | Invocations ≤ attempts; an example with an attempt and no invocation | Required for A4 |
| H10 | The least credit at which the slice policy witnesses both candidates of `b6`, with every smaller credit checked or the interval proved | Required for A4 |
| H11 | `Supp.guard`, and one pairing with a guard inside a let-bound term | Required for R1 |
| H12 | V4 as asked: `sumTo` applied to a choice of two targets, paired from the rules | Required for R2 |
| H13 | T4 as asked: one theorem connecting the reader's term and the target of the same declaration, with no inlined copy; or the typed open source context it would need, described | Required for R2 |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| Y1 | The reference solver on `x = 4`, `x = -3`, and a store with two columns and a model outside the old box | Witnessed from the stage W3 predicts |
| Y2 | The benchmarks of REPORT-C3b with the reference solver | Same labels where the old solver decided; no row loses soundness |
| Y3 | `p1_least` with credit 12 added, and every credit below the least | At 11 the split is 6 and 5, leaving 1 and 0 after a slice of 5; at 12 both get 1 |
| Y4 | Probe entries, store builds and invocations of a pruned parallel round, across fork depths, with a wide frontier and with an exhausted prefix | Counted in a benchmark build, against the logical node count and a version that binds each level once. No speed-up is claimed |
| Y5 | (A6) Two choice children that leave the arithmetic problem unchanged | One invocation with reuse, two without; results equal |
| Y6 | `source%` on a recursion whose single scrutinee is a pair | Refused, with a pinned message (T5 as specified) |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit re-pinned.
- [ ] A0: H1. A1: H2, H3, Y1, Y2. A2: H4–H6.
- [ ] A3: H7, H8. A4: H9, H10, Y3. A5: Y4, with `gprefix` binding `glevel`'s result once.
- [ ] R1: H11. R2: H12, H13, Y6.
- [ ] `doc/reports/REPORT-V2.md` §1 is amended where F7, V4, T4 and T5 were recorded as done.
- [ ] `doc/TRACE.md` gains section 47. `doc/reports/REPORT-K2.md` is added.

## Out of scope

- A decision procedure for linear integer arithmetic, and eventual refutation.
- Changing the default fee policy or the default schedule.
- Mutual recursion and steps that allocate (Q25).
- The pair-valued T6 (`doc/TASK-P1.md`).

## What to report back

In `doc/reports/REPORT-K2.md`: the status of each criterion and theorem; **design findings** against D40, D14, L19 and W1–W12, with evidence (this matters most). In particular: what one unit of solver fuel buys in the reference solver, and whether the driver should pass fuel to a solver; which hypotheses local discovery needs beyond bounded branching; whether the backward bound should replace `delivery_stage` in the schedule's documentation; what Y4 measured; and whether H13 needs a typed open source context now. Don't edit `doc/DESIGN.md`; propose changes in the report.
