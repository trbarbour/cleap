# Task brief: step P3 (the product owner's remaining tables: a free pair root that iterates and is bounded)

18 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-V3-S4-P2.md` §3 and item 3 of its sequence, `doc/reports/REPORT-P2.md` (F2, F4, F5, F7), and `doc/DESIGN.md` D28, D41, D42, L14, L16, Q20, Q21, Q24

## Goal and scope

Since step P2 the product lift has one owner (`Cleap.Std.Prod`), which holds its typing and scope tables. A free pair root that returns a scalar (`firstFree`, `linkedFree`) is typed, good and conserving. It is not yet a `Refining` program, and it has no bound on alternatives, so it can't be iterated with the exactness theorem or passed to the run theorem. Both gaps have one cause: the owner has no approximation order and no bound lemmas for `Prod.L`.

This step adds them, and then writes down what a pair-valued result means before any instance for it is built.

Parts, in stop order:

- **P3.1** The approximation order and the monotonicity lemmas of narrowing, in the owner.
- **P3.2** The bound on alternatives, in the owner.
- **P3.3** `firstFree` and `linkedFree` iterate and run.
- **P3.4** The observation of a pair result, specified and tested at the source and on a small hand-built product. No instances.

Three tasks run beside this one:

- `doc/TASK-S5.md` edits `KicsLean/Derive.lean`, the lifter, `Connect.lean`, `Goodness.lean` and the walker's rules in `Typing.lean`;
- `doc/TASK-B3.md` edits `Cleap/Meta/Capability.lean`, `Cleap/Bridge/Statement.lean` and `T6Run.lean`;
- `doc/TASK-K3.md` edits `KicsLean/RefSolver.lean`.

You may edit `Cleap/Std/Prod.lean`, `Cleap/Std/HoleSW.lean`, `Cleap/Meta/MonoTac.lean`, `Alts.lean`, `Cleap/Bridge/PairTypingTests.lean`, `ProdDiamond.lean`, add modules under `Cleap/Std/` and `Cleap/Source/` (P3.4), and add tests. Don't change `checkLiftOwner`, the scope rule (a field is in scope only under a decision on its own parent), or the statements of the scoped conservation theorem.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| F1 | Where the tables live | In the owner (D42). Clients instantiate the evidence for their field types. Nothing outside `Cleap.Std.Prod` assumes a field's type depends on its position alone (Q21). |
| F2 | The order | A table like `Prod.L.SW`: the order on a pair is the order on its fields, with `cut` below everything, and narrowing a hole of a pair is monotone. The generator's monotonicity walk accepts a pair as scrutinee, argument or continuation argument, as the goodness walk does since P2. |
| F3 | The bound | Narrowing a hole of a pair has one alternative, the pair of two holes. The bound for a match on a pair is the maximum over the scrutinee's probes and the continuation's, not their sum (Q20). |
| F4 | Absence | A query the walks don't support has no generated proof. That is reported as missing evidence, never as a failure of refinement or boundedness. |
| F5 | A pair answer | Its meaning is the joint relation on observable values: a total instance is a pair of values obtained under **one** valuation that satisfies the branch; an open answer denotes all such pairs, with private roots hidden by an existential; named public variables sit in the same relation (D41). |
| F6 | Demand | Internal observation is demand-sensitive. A function that selects the first field of `(zero, failed)` obtains zero. A request for the total pair has no total answer there. |
| F7 | Simultaneous realisability | An instance of each field apart is not an instance of the pair. The second field is probed with the first field's decisions and log in force. Exposing the fields in either order gives the same total relation; work may differ. |
| F8 | No instances yet | `Semantics`, `Agrees` and `Completes` for `Prod.L` are not built in this step. P3.4 proves the joint instance lemma on one small hand-built product and records what the instances would need. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| I1 | The order on `Prod.L` is a preorder with `cut` least; the pair constructor and narrowing are monotone | Required for P3.1 |
| I2 | The bound lemmas for `Prod.L`, and `instLawfulAlts` for it | Required for P3.2 |
| I3 | `firstFree.R` and `linkedFree.R` (generated `Refining`), and `q.alts` for both | Required for P3.3 |
| I4 | For `linkedFree` (a constraint linking the two fields of a free pair, scalar result): the exact instances by `Refining.exact`, and the run theorem applied with every premise generated | Required for P3.3 |
| I5 | At the source: `Obs` of `(x, x)` for a shared bit is the diagonal; of two independent bits, all four pairs; of `(zero, failed)`, nothing total; `fst (zero, failed)` observes zero | Required for P3.4 |
| I6 | On a hand-built product term with fields guarded by `x = 0` and `x = 1` for one bit `x`: each field has an instance and the pair has none | Required for P3.4 |
| I7 | On a hand-built product with compatible fields: the joint instance lemma, and the same total relation whichever field is exposed first | Required for P3.4 |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| X1 | `#logic_alts firstFree`, `#logic_alts linkedFree` | A bound of 2, where today they report that the scrutinee type has no bound lemmas |
| X2 | `exact` for `linkedFree` | Supported; the instances are those of the linked relation |
| X3 | The diamond of P2, with the new tables used in one leg and the join | Builds; one set of declarations |
| X4 | A nested pair, and a pair-valued result | Still refused, each with its reason; the second names P3.4's specification as the missing semantics |
| X5 | The malformed-pair and consistent-alias examples of P1 | Unchanged |
| X6 | I6's term with the fields exposed in the other order | Still no total pair |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit re-pinned.
- [ ] P3.1: I1. P3.2: I2, X1. P3.3: I3, I4, X2, X3, X5.
- [ ] P3.4: I5–I7, X4, X6.
- [ ] `doc/TRACE.md` gains section 59. `doc/reports/REPORT-P3.md` is added.

## Out of scope

- Instances for pair-valued results, and `source` for them.
- Atoms on the fields of a pair. That is the joint step after this one and S5.
- Owners for `Bool`, lists and options; sums (Q21). The report may say what `Bool` would need.
- Weakening the scope rule to follow an alias.

## What to report back

In `doc/reports/REPORT-P3.md`: the status of each criterion and theorem; **design findings** against D41, D42, Q24 and F1–F8, with evidence (this matters most). In particular: whether the order and bound tables fit one pattern that a generator could emit for any single-constructor type; what `Completes` for a product would need for simultaneous realisability, concretely; whether the source semantics needs a notion of partial pair; and what a field atom on a pair would need from scope and from the store. Don't edit `doc/DESIGN.md`; propose changes in the report.
