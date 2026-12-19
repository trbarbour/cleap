# Task brief: step G1 (the public graph of a query)

19 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-NEG2-S10-V9-V10-E5-P10-P11.md` (its section on NEG2, and step 3 of its order), `doc/reports/REPORT-NEG2.md`, `doc/NEGATION.md`, and `doc/DESIGN.md` D43, D36

## Goal and scope

Every correctness statement so far is about a closed query: a set of results. Negation, and a capsule that hides some inputs, need more: which result goes with which public input. This step states and proves that for the positive search, with no negation in it. Units NEG3 and later of `doc/NEGATION.md` are to be built on it.

Parts, in stop order:

- **G1.1** The statement: a query with public inputs, and its graph.
- **G1.2** The closed statement derived from the graph.
- **G1.3** One query, generated evidence, the graph theorem.
- **G1.4** The mutant.
- **G1.5** The negation interface indexed by the same data.

New modules only, under `KicsLean/` (the statement) and `Cleap/Bridge/` (the query). `KicsLean/Negation.lean` and `KicsLean/NegProjection.lean` may gain lemmas; don't change a statement in them. No other brief edits these.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** A change that adds generated declarations merges `main` and re-pins `Cleap/Bridge/AuditAll.lean` before review. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

On Lean 4.25.0, no axioms:

```lean
theorem closed_same (r : Bool) : (∃ x : Bool, r = x) ↔ (∃ x : Bool, r = !x)
theorem graph_differs : ¬ ∀ x r : Bool, (r = x ↔ r = !x)
```

So a query that returns its free bit and one that returns the complement can't be told apart by any closed statement. And for the domain `A v := v.1 = v.2`: `A (false, false)`, `A (true, true)`, and not `A` of the merge that takes the first component from one and the second from the other. `glue_admissible` is safe because a typing context constrains each root alone.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| X1 | Public inputs | A declared list of roots of the query's context (an `Interface`). Polarity and the public inputs belong to the query, not to an answer. |
| X2 | The observation | The result observation is an explicit index of the relation: `Graph q ρ v`, for a public assignment `ρ` and an observed value `v`. It is not folded into the valuation. |
| X3 | The graph theorem | Soundness: every candidate whose branch holds at a valuation agreeing with `ρ` on the public roots represents only values `v` with `Graph q ρ v` in the source. Coverage: every such `v` is represented by a witnessed candidate at a valuation agreeing with `ρ`. Two statements. |
| X4 | Private paths | Choice identifiers and private roots don't appear in `Graph`. Two runs that differ only in them have the same graph. |
| X5 | Closed from graph | The existing closed claims follow by quantifying `ρ` away. Not the converse; G1.4 is why. |
| X6 | Merging | Any merge of two valuations is justified by `glue_admissible` at a typing context, or by a closure proof for the domain used. A lemma that merges inside an arbitrary domain isn't stated. |
| X7 | Stages | Readers of one success share a stage and a valuation. Answers of opposite sign may come from different stages; the interface doesn't force them to one. |
| X8 | Partial answers | Where elimination of a private variable is incomplete, the answer type carries an explicit gap. Unresolved and cut are never negative evidence. Stated in the types of G1.5; no search is built for it. |
| X9 | Independent source | `AnswersSound` for G1.5 is stated against `Graph`, which is defined from the source reading, not from the answers. `project_covers_self` is not used as a coverage certificate anywhere. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| Y1 | X3's two statements, for a query in the fragment of step V5 with one public number root | Required for G1.3 |
| Y2 | X5 | Required for G1.2 |
| Y3 | X4, as invariance of `Graph` under `Agree` | Required |
| Y4 | `EvidenceOn` at the public domain `Public A X`, with positive part `Graph`; its `AnswersSound` | Required for G1.5 |
| Y5 | The same for a Boolean public root, for the mutant | Required for G1.4 |

## Tests

| Id | Test |
| --- | --- |
| T1 | The query `fun x => x` over a free bit and its mutant `fun x => !x`: closed claims equal (a theorem); the graph theorem of one refuses the program of the other, in both directions. |
| T2 | A query with one public and one private root, where the private root is constrained by the public one: the graph mentions the public root only; changing the private root's choice path changes no statement. |
| T3 | A domain not closed under merging, in a scratch test: the merge lemma's premise can't be discharged. Pin the failure. |
| T4 | A cut run of T2's query: yields no negative answer (X8). |

## Acceptance criteria

1. No statement in `KicsLean/Negation.lean` or `KicsLean/NegProjection.lean` changes.
2. Axioms: at most `propext`, `Quot.sound`; no classical axiom in Y1 to Y4.
3. The audit covers the new generated declarations.

## Out of scope

Arithmetic complements (unit NEG3), duals, disequality, any negative search. Capsules. Changing the closed claims' names.

## What to report back

`doc/reports/REPORT-G1.md`. Design findings matter most: whether `Graph` is best indexed by a valuation on public roots or by decoded values; whether coverage at a fixed `ρ` needed a schedule fact the closed form didn't; what unit NEG3 should take as its interface. `doc/TRACE.md` section 102 is reserved.
