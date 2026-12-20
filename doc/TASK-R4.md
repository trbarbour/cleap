# Task brief: step R4 (every supported selection; a computed result; a generated witness)

20 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-M2-R3-A3-U3-G8-P17-E11-I5-V18-CB2.md` (its section 1: M2 P1 and P2, inverse results, positive witnesses, cost), `doc/reports/REPORT-M2.md`, `doc/reports/REPORT-R3.md`, and `doc/DESIGN.md` D41, D43

## Goal and scope

Step M2's client supplies its own positive witness, uses a value rule that only inverts a returned private variable, and sits beside two pinned refusals of selections that are in fact supported.

Parts, in stop order:

- **R4.1** Every supported non-empty selection of public numbers.
- **R4.2** The single-number route on the general one.
- **R4.3** A value excluded by the image of a computed result.
- **R4.4** A witness generated from a selection law.
- **R4.5** One summary per chain of leading guards.
- **R4.6** One line per root.

You may edit `Cleap/Bridge/NegTable.lean`, `NegTableGen.lean`, `ValRule.lean`, `Binder.lean` (additions), `AbsSearch.lean` (R4.5 only) and M1's and M2's clients and tests. `doc/TASK-A4.md` changes the search and the checker for the extended library; R4.5 touches only the scan of leading atoms in the library the command uses today. Whichever is selected second for merging is refreshed then.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

By reading at `055c352`: `M2Client` defines `witness?` by hand and passes it to `Request.any`; `M1Tests` pins `second` and `twoPub` as refused by name; `#logic_neg_table` targets `Cleap.Bridge.ValRule.libAV`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| S1 | Selections | Every non-empty selection of public numbers the graph route supports is accepted by the negative command. `second` and `twoPub` become positive clients of both commands, with asymmetric values that would expose a swap. A refusal is kept only where a semantic reason is written beside it (L23). |
| S2 | Empty | An empty selection is a closed request, with its own entry point or its own refusal by name. It isn't a degenerate case of the public route. |
| S3 | Names and order | The public names are a selection in source order; diagnostics state the order; a duplicate or unknown name is refused. A caller who wants another order gets a proved reindexing, as step G3's permutation theorem, and never a silent one. |
| S4 | One route | `NegQuery.ofNumSel` serves the singleton too. The change of decoder (`holeB N.L` to `numB`) is justified relative to the domain: the two decoders agree on typed admissible valuations; total inputs read back; the two canonical realisations agree on the public interface; the public answer relations are equivalent. Global definitional equality of environments isn't required. The existing spelling of a single input is kept through an adapter if clients use it. |
| S5 | The image | A rule of scope *this value* for a computed result: a necessary condition on **every** preimage of the requested output. Injectivity alone isn't its premise: it gives at most one preimage, no computable inverse, and no proof that a candidate outside the image is impossible. |
| S6 | Two reasons | *Outside the image* and *a guard fails at the preimage* are two certificates with two printed explanations. |
| S7 | First cases | Successor (`y + 1`, by step U3's shift law) and a constant result (the mutant that returns `lo`). Anything else: refused by name; the readable equivalence remains available as an independent exclusion. |
| S8 | Witness | A witness function is generated only from a constructive selection law. For an interval: the lower endpoint, with a completeness lemma for the empty case (no witness iff the interval is empty). The one-point rule gives a membership predicate; it isn't a way of finding a member. |
| S9 | Three kinds | A supplied witness that is checked; a witness generated from a source-level law; a result discovered by a round, which names a candidate and proves its representation at the same public input and stage. Three constructors or three labels; a reply shows which. Eventual coverage is never offered as provenance. |
| S10 | Summary | The first false leading atom, or a summary per suffix, is computed once per chain of leading guards in one environment and reused across root requests. Source order, operand demand and the priority of explanations are unchanged. A summary isn't reused across a changed private assignment without an agreement lemma. |
| S11 | Roots | A listing shows one explanation per root: uniqueness in the law, or normalisation by root before display. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| A1 | S4's four statements | Required for R4.2 |
| A2 | S5's rule with its exclusion theorem, for successor and for a constant | Required for R4.3 |
| A3 | S8: the interval's witness function is sound, and returns nothing iff no result exists | Required for R4.4 |
| A4 | S10: the summarised scan returns what the present scan returns, explanation included | Required for R4.5 |

## Tests

| Id | Test |
| --- | --- |
| T1 | `second` and `twoPub` through both commands; a swapped selection of `twoPub` gives a different, proved graph at a concrete input. |
| T2 | A malformed root: bottom under one decoder, a partial number under the other; outside the typed admissible domain, and S4's agreement doesn't claim it. |
| T3 | The mutant returning `lo`: at `(1, 3)` the value 2 satisfies the bounds and is excluded as outside the image; at `(3, 1)` the value 3 is excluded, and the reply says which reason (S6). |
| T4 | `let y := free; guard (y = 0); return 1`: 1 is not excluded (R3's regression), now also against S5's rule. |
| T5 | `between` with no witness supplied: `any (1, 3)` answers with the generated witness 1, labelled generated; `any (3, 1)` certifies absence. A supplied wrong witness is refused. |
| T6 | Atom inspections for an all-true chain, a failure at the start and a failure at the end, before and after S10, in the report. |
| T7 | A selection with a duplicate name; an unknown name; an empty selection: three distinct messages. |
| T8 | M1's and M2's substantive tests, unchanged. |

## Acceptance criteria

1. `M2Client` no longer defines a witness by hand, and still builds alone within a page.
2. No classical axiom; axiom pins of R3, M1, M2 unchanged or explained.
3. The report's three-column table: generated, proved by hand, proposed.

## Out of scope

The extended certificate library behind the command (A4). A general inverse. Witnesses found by search.

## What to report back

`doc/reports/REPORT-R4.md`, and the entry `doc/trace/R4.md`. Design findings matter most: what S5's premise is as a class or structure, and what a third result shape would have to supply; whether S4 needed anything beyond the four statements; T6's counts.
