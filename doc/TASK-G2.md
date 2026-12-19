# Task brief: step G2 (the public claim as the one the user reads)

19 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-S11-V12-G1-P12-E6.md` (its section on G1, items 1 to 3, and step 3 of its order), `doc/reports/REPORT-G1.md`, and `doc/DESIGN.md` D43, D41, D36

## Goal and scope

Step G1 proved the public graph for a query with one public number root. Its statements are about valuations that agree on whole public subtrees, its command decides which variable is public by position, it asks for all its evidence at once, and a run that is cut reports nothing. This step turns the result into a statement about the user's named inputs and the observed result. It adds no new query shape.

Parts, in stop order:

- **G2.1** The corollary over decoded values.
- **G2.2** Public binders named in the interface.
- **G2.3** Three requests: graph, soundness, coverage.
- **G2.4** The closed claims derived from the open ones.
- **G2.5** A cut as an event.

You may edit `KicsLean/Graph.lean` (additions; no statement changes), `Cleap/Bridge/Graph.lean`, `Cleap/Bridge/GraphGen.lean`, G1's test modules, and the round's result type where G2.5 needs a flag. `doc/TASK-NEG3.md` starts when this step has merged. `doc/TASK-B8.md` and `doc/TASK-V11.md` edit `Cleap/Meta/PairGen.lean` and the pair source modules; `doc/TASK-S12.md` edits the pruned visit. Don't edit those.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** A change that adds generated declarations merges `main` and re-pins `Cleap/Bridge/AuditAll.lean` before review. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

By reading at `5b82050`: `GraphSound` and `GraphCovers` (`KicsLean/Graph.lean`) don't mention `q.sign`; `Result` has a `value` field with no default; `answersAt` admits only results with no gap. Proved on Lean 4.25.0, no axioms: a family of results that are all gapped satisfies `ResultsSound` whatever their `sat` says.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| A1 | Agreement | `Agree` and `CanonOn` stay as they are, as internal vocabulary. No statement of NEG2 or G1 is weakened. |
| A2 | The user's theorem | For each input numeral `x` and each total `v` the source body derives at `x`: a representing valuation that decodes the public root to `x`, with the late-round and stopping guarantees kept (not the bare existential). Conversely: every represented instance at a valuation that decodes the public root to `x` is in the source graph at `x`. Proved by choosing the canonical representative of `x` and applying `graphCovers_of_cmpAt`. |
| A3 | Out-of-arity children | Not mentioned in A2. A regression test uses two admissible valuations with the same numeral and different children past its arity: same source answers. |
| A4 | Naming | The query's interface names its public binders (an argument of `#logic_graph`, or an attribute on the binder; choose and record). The mapping from names to roots is derived. Position decides nothing. |
| A5 | An unused public variable | Accepted: an unconstrained input. The graph is constant in it. |
| A6 | Three requests | `#logic_graph q` forms the graph and its typing; soundness is a second request, needing no schedule fact; coverage a third, indexed by the schedule. A missing leaf-progress fact refuses the third only. |
| A7 | Open first | For this shape the closed capabilities (`q.snd`, `q.cmpF`) are derived from `q.sndAt` and `q.cmpAt` by the `let` rule, and the second pairing run goes. The closed-only route stays for every query without a graph. |
| A8 | Which derivation | Shown by the dependencies of the emitted closed claims or by the evidence record. Not by `rfl` between two proofs. |
| A9 | Partial bindings | `closed_iff_obs` relies on completing a partial number and on monotonicity. The step states this as a named premise of the derivation (for numbers: discharged), so that a later public type must discharge it or be refused. |
| A10 | Late rounds | The strength of `LateRep` is kept in A2 and in the coverage statement. `posCovers_of_graphCovers` keeps its present, weaker conclusion, and its doc comment says what it drops. |
| A11 | A cut | An event of the round: cause (fuel exhausted, or budget), stage, and a branch location where one is at hand; a round-level flag is enough. Not a `Result`. `Gap.cut` stays in the type for a value-bearing candidate and gets no producer here. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| B1 | A2, both directions, generated for `dblFree` and `succFree` | Required for G2.1 |
| B2 | The graph of a query is unchanged by renaming or reordering its private bindings | Required for G2.2 |
| B3 | A7: `q.sound` and `q.covered_at.…` from the open claims; A8's evidence | Required for G2.4 |
| B4 | A round with a cut carries the event; a round with a cut establishes no absence (no theorem concludes emptiness from it) | Required for G2.5 |

## Tests

| Id | Test |
| --- | --- |
| T1 | A3's two valuations. |
| T2 | `succFree` with its two `let`s in the other order: same named public binder, same graph. With the other binder named public: a different graph, and a theorem that they differ. |
| T3 | A constant body with a named public binder (A5). |
| T4 | Leaf progress removed: graph and soundness emitted, coverage refused by name. |
| T5 | A round with one witnessed sibling and one cut sibling: the witness is evidence, the flag is set, nothing negative follows. |
| T6 | The run with no nodes: no answers, a visible cut with its cause. |
| T7 | Fuel exhaustion against a budget cut: two different causes. |
| T8 | G1's mutant tests, unchanged. |

## Acceptance criteria

1. No statement in `KicsLean/Negation.lean`, `KicsLean/NegProjection.lean` or G1's part of `KicsLean/Graph.lean` changes.
2. Axioms: at most `propext`, `Quot.sound`.
3. The registration fixture covers each of the three requests.

## Out of scope

A public product, several public inputs, a Boolean pairing: they follow steps V11 and G2. Any negative request (NEG3).

## What to report back

`doc/reports/REPORT-G2.md`. Design findings matter most: whether A2 is the right statement for a user or still shows machinery; what naming needed from the surface; whether deriving closed from open lost any closed claim that the pairing had; where a cut's location was and wasn't available. `doc/TRACE.md` section 106 is reserved.
