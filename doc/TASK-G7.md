# Task brief: step G7 (mixed readers and graphs, generated against the hand targets)

20 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-R1-A1-G5-G6-V16-P15-E9-U1.md` (its section 2, on G5 and G6), `doc/reports/REPORT-G5.md`, `doc/reports/REPORT-G6.md`, and `doc/DESIGN.md` D41, D34

## Goal and scope

Two things are proved by hand and can't be requested: a public pair with a private scalar (`Cleap/Bridge/G5Pair.lean`), and a number input beside a pair input (`Cleap/Bridge/G6Mixed.lean`, `G6T2.lean`). The elaborator recognises the routes and refuses them by name. This step generates both, with the hand theorems as targets.

Parts, in stop order:

- **G7.1** The comparison harness: generated statements against the hand targets.
- **G7.2** One public pair and one private scalar: the reader and the graph.
- **G7.3** A number input and a pair input, in both binder orders.
- **G7.4** The projected result `(p.1, y)`.
- **G7.5** Permanent regressions for the extension's three conditions.

You may edit `Cleap/Bridge/GraphPair.lean`, `GraphGenPair.lean`, `Binder.lean`, the pair-source emitter's operand representation, and test modules. `doc/TASK-E10.md` and `doc/TASK-U2.md` edit the read step of the same generators; `doc/TASK-R2.md` adds a record written by the graph command. Merge `main` before review, and keep this step's changes to the readers and the route dispatch.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** Follow the integration rules of `doc/CHECKS.md` (20 December): `AuditAll` no longer pins totals, and a PR merges `main` only for a textual conflict or a need, not before review. Every command that emits a declaration has a registration test and an injected-failure test with a retry (step E9). Do not edit `doc/DESIGN.md`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| H1 | Targets | Before a route is accepted, its generated statements are compared with the hand targets, by statement (definitional equality after unfolding the generated abbreviations) and by dependencies. For both binder orders, and for a pair input with a number result as well as the converse. |
| H2 | Specific errors | A recognised route that fails keeps its own error. No fallback to another route or to closed claims. |
| H3 | One operand representation | Atom operands are identified by binder and path, for one or several public binders and for a private scalar, in one representation. Order and multiplicity are kept, a zero coefficient included. Arithmetic is simplified only by a separate proof, after totality is established. |
| H4 | Three conditions | Exact agreement on the public footprint; admissibility at the end; monotonicity of earlier observations. Three premises of the extension rule, stated apart. With only public earlier readers the first gives the third, by a lemma; the generator uses the lemma and doesn't merge the premises. |
| H5 | Independent inputs | Disjoint footprints, from the binders' laws. The joint realisation's decoded tuple doesn't depend on update order; no theorem claims the internal representations are equal. |
| H6 | The projected result | `G5Pair` returns `(y, y)` on purpose. `(p.1, y)` needs a result reader for a pair built from a projection and a private variable; it is G7.4, and it is refused by name until then. |
| H7 | Fragment | One private scalar. A second private unknown stays refused; G7.5's first test is stated against a hand rule so that it is ready. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| I1 | Generated soundness and coverage for `G5Pair`'s query, equal to the hand theorems | Required for G7.2 |
| I2 | The same for `G6Mixed` and `G6T2`, both orders | Required for G7.3 |
| I3 | The result reader of H6, and the graph for `(p.1, y)` under `p.1 ≤ y` | Required for G7.4 |
| I4 | H4's lemma | Required for G7.5 |

## Tests

| Id | Test |
| --- | --- |
| T1 | `G5Query`'s `not_witnessFirst` and `t3_refused`, moved to the permanent regression suite, unchanged. |
| T2 | A hand extension that keeps the public input and changes a private number an earlier reader observed: refused by the monotonicity premise alone (agreement holds). |
| T3 | A partial public input refined to a numeral by the extension: allowed by environment refinement, refused by the agreement premise. |
| T4 | Two inputs of one type with asymmetric data, in both orders: the permutation theorem, and the two graphs differ on a concrete pair. |
| T5 | An atom with a repeated operand and a zero coefficient across a public and a private binder: the posted operands are the source operands in order (V14's R3 check, on the new representation). |
| T6 | A recognised mixed request whose proof fails (a fixture): its own error (H2). |
| T7 | G4's, G5's and G6's tests, unchanged statements. |

## Acceptance criteria

1. The hand proofs in `G5Pair`, `G6Mixed` and `G6T2` are deleted, or kept as H1's references only, marked so.
2. A minimal importing client requests each new route through the public commands.
3. Axioms: at most `propext`, `Quot.sound`.

## Out of scope

Two private unknowns. A Boolean or sum-typed public input. Negative requests on these routes.

## What to report back

`doc/reports/REPORT-G7.md`. Design findings matter most: whether one operand representation served every route; what a second private unknown needs beyond T2; where a generated statement differed from its hand target and which was right. The trace entry is `doc/trace/G7.md` (it replaces the reservation of TRACE section 134; `doc/CHECKS.md`, integration rules).
