# Task brief: step M1 (the milestone: one bounded private query, through the public commands)

20 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-R1-A1-G5-G6-V16-P15-E9-U1.md` (its judgement, and step 2 of its order), and `doc/DESIGN.md` D41, D43, Q26

## Goal and scope

**Start this step when steps R2 and U2 have merged.**

Four lines of work now each have a generated result: positive graphs with a private witness (G5), readable graphs (U1, U2), negative requests (R1, R2) and absence under a private binding (A1). They meet only in hand proofs. This step makes them meet in one client.

> `bounded`: public `x : N`, `let y : N := free`, `atom!(x ≤ y) &> atom!(y ≤ 3) &> y`.

Parts, in stop order:

- **M1.0** What each command does on the query today, pinned.
- **M1.1** The positive side, generated: soundness and coverage at each `x`; the readable graph.
- **M1.2** At 2: two answers by two witnesses; 4 excluded, with no claim of absence.
- **M1.3** At 4: absence, certified by the joint contradiction.
- **M1.4** At 3: a singleton.
- **M1.5** No search budget.
- **M1.6** The client.

You may edit the generators where the query needs something small that the earlier steps left out, test modules and a new client module. A gap that needs a new rule, a new reader or a new law is reported and stopped at, not built here.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** Follow the integration rules of `doc/CHECKS.md` (20 December): `AuditAll` no longer pins totals, and a PR merges `main` only for a textual conflict or a need, not before review. Every command that emits a declaration has a registration test and an injected-failure test with a retry (step E9). Do not edit `doc/DESIGN.md`.

## What was checked before this brief

On Lean 4.25.0, for `G x v := ∃ y, x ≤ y ∧ y ≤ 3 ∧ v = y`: `G x v ↔ x ≤ v ∧ v ≤ 3`; `G 2 2`, `G 2 3`, `¬ G 2 4`, and some `v` has `G 2 v`; no `v` has `G 4 v`; `G 3 v ↔ v = 3`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| N1 | The client | One module that imports supported library modules only: the query, a declared rule table, and commands. No `Spec`, reply, certificate, reader or graph term by hand. Statements are shown by `#check` or `example … := q.thm`. |
| N2 | Positive | `bounded.soundAt`, `bounded.coversAt`, `bounded.graph_iff` (`x ≤ v ∧ v ≤ 3`), and both claims read through it. The witness depends on the answer (G5's order). |
| N3 | At 2 | Outputs 2 and 3 are covered, and a theorem that no one valuation of the domain at 2 represents both. A negative request for 4: excluded. The reply's scope is *this value excluded*; it must not say "no result", and the absence request at 2 is refused or answered "not absent" with a result exhibited. |
| N4 | At 4 | The absence request: certified, with the root rule for the private binding and the joint contradiction under it, as a tree the reply prints. The proof enumerates nothing. |
| N5 | At 3 | `graph 3 v ↔ v = 3`; 3 is covered; 2 and 4 are excluded. |
| N6 | No budget | With a search budget of zero: N4's certified absence is unchanged, since it comes from the source, and the report's cut is shown beside it. The positive coverage statements are unchanged as theorems; a run at that budget reports a cut and no answers, and nothing negative follows from it. |
| N7 | The value-exclusion rule | N3 needs a certified exclusion of one value, or an honest "excluded, by direct refutation". If R2's library has no rule whose scope is one value for this shape, the reply is the second, labelled independent, and the report says which rule would certify it. No rule is invented here. |
| N8 | Agreement | The readable graph, the positive claims and the negative replies are about one graph record (R2's). A test fails if the negative side is pointed at another query's record. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| F1 | N2's four generated statements | Required for M1.1 |
| F2 | N3: coverage of 2 and of 3 at input 2; no common witness | Required for M1.2 |
| F3 | N4: the certified absence at 4, with its tree | Required for M1.3 |
| F4 | N5 | Required for M1.4 |
| F5 | N6: the reply at 4 from a zero-budget run equals the reply from a full run in its outcome, and carries the cut | Required for M1.5 |

## Tests

| Id | Test |
| --- | --- |
| T1 | M1.0's pins, kept as the record of what was missing. |
| T2 | The mutant `atom!(x ≤ y) &> atom!(y ≤ 3) &> x` (returns the input): the readable graph differs (`v = x ∧ x ≤ 3`); `bounded`'s claims refuse it at input 2, output 3. |
| T3 | The mutant with a fresh second unknown returned: closed claims may hold; the public theorem fails at a concrete input and output. |
| T4 | The neighbour `y ≤ 4` at input 4: not absent; the absence request finds no certificate and the result 4 is exhibited. |
| T5 | N8's wrong-record test. |
| T6 | The three inputs through `#logic_neg_table`'s reply, verbatim in the report. |

## Acceptance criteria

1. The client builds alone and is at most a page.
2. Axioms: at most `propext`, `Quot.sound`; no classical axiom.
3. The report has the three-column table (generated, by hand, proposed) for this query, and lists every place the step stopped.
4. Registration, rollback and an importing client's view by name, for everything the client's commands emit.

## Out of scope

Two private unknowns. A generated negative search. Search-dependent answers. Mixed public inputs.

## What to report back

`doc/reports/REPORT-M1.md`. Design findings matter most: where the lines failed to meet and what each gap needs; what a reader of the client can't yet tell from it; the next query that would cross a boundary this one doesn't. The trace entry is `doc/trace/M1.md` (it replaces the reservation of TRACE section 133; `doc/CHECKS.md`, integration rules).
