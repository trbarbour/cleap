# Task brief: step NEG4 (what a certified negative answer is; runs in claims; absence)

19 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-B8-V11-G2-NEG3-P13-S12-E7-V13.md` (its section on NEG3), `doc/reports/REPORT-NEG3.md`, `doc/NEGATION.md`, and `doc/DESIGN.md` D43

## Goal and scope

Step NEG3 fixed the three claims. Its display certifies less than its claims ask: an answer shown as certified for a negative request is valid against the graph, and negative soundness is about the declared evidence. This step closes that, ties run-specific claims to their run, and builds the absence request for the one case the next milestone needs.

Parts, in stop order:

- **NEG4.1** Evidence validity.
- **NEG4.2** The run in each run-specific claim.
- **NEG4.3** Exact decisions, named for what they give.
- **NEG4.4** Absence, licensed by a rule.
- **NEG4.5** From the runtime atom to the bounds procedure.

You may edit `KicsLean/Complement.lean` (additions; renames as N3 says), `Cleap/Bridge/NEG3Complement.lean`, `Cleap/Meta/NegClaim.lean` and new modules. `doc/TASK-G3.md` edits the graph modules; don't edit those.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** A change that adds generated declarations merges `main` and re-pins `Cleap/Bridge/AuditAll.lean` before review. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

On Lean 4.25.0 at `e2c234b`, no axioms. For NEG3's open specification, restated in a scratch file (domain and observations true, graph and `negEv` false), and the result `{ value := (), stage := 0, sat := fun _ => True, gap := none }`:

- `Valid openSpec false res` holds;
- the display with that one answer, no diagnostics and no remainder is well formed;
- `¬ NegSound display.run`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| N1 | Two validities | `Valid` keeps its statement and is described as *graph validity*. A second predicate, *evidence validity*: a full result, an allowed observation, and for a negative request `negEv` at every satisfying valuation of the domain (for a positive one, the graph, as now). |
| N2 | What a display certifies | A display built from evidence-valid answers yields `NegSound` of its run, and from that the existing graph guarantee (`Display.resultsSound`). A display of graph-valid answers is labelled as direct refutations of the graph, and yields no `NegSound`. Two display types, or one with the validity as a parameter; the label is in the type. |
| N3 | Upgrade | Graph validity gives evidence validity under `RefComplete`, through `public_of_mem`. One lemma. Not otherwise. |
| N4 | Satisfiability | Apart from both validities. A result whose `sat` is false is valid vacuously; a display that claims a witness carries one. |
| N5 | Run identity | A registered soundness or coverage row records its run. `#logic_neg_claims` prints the run with each such row. The strong implication is offered only when the soundness and coverage rows name one run; `RefComplete` stays a row of the specification. |
| N6 | Exactness | A structure packages `ExactSplit` with positive and negative soundness, and its theorem gives the graph or its negation pointwise, in `Prop`. `IsComplement.decides` is renamed to say that it takes a decision as a premise (`graph_or_answer_of_decidable`, or better). No statement claims a decider; for bounds the executable operation is `Lin.compl`. |
| N7 | Absence | A request on `Spec.noResult`. Its obligation: every allowed result at the fixed input is excluded, private alternatives accounted for. No statement requires an exhaustive snapshot; a snapshot with coverage and exclusion is one proof, an inversion or a checked contradiction another. |
| N8 | Licensed absence | Absence is declared evidence only through a rule of the absence specification. This step gives one rule: a guard whose atom is false at the public input, in front of any body. |
| N9 | Empty search | A run that covers the declared positive rules and is empty refutes nothing. Stated as a theorem on the open predicate. |
| N10 | The procedure's reach | Before `Lin.compl` certifies an answer about a runtime atom: a lemma from the runtime atom (`LinAtom`) and its decoder to `Lin`, meaning kept, with the natural-number domain kept when coefficients and constants are signed. Atoms outside the unary bounds are refused by the translation, by name. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| B1 | N2: evidence-valid display gives `NegSound`; then the graph guarantee | Required for NEG4.1 |
| B2 | N3 | Required for NEG4.1 |
| B3 | N6's theorem | Required for NEG4.3 |
| B4 | N8: for `atom!(1 ≤ x) &> body` with `x` public, at an input with `x = 0`, absence holds, for a body that contains a generator with no bound; the proof enumerates nothing | Required for NEG4.4 |
| B5 | N9 | Required for NEG4.4 |
| B6 | N10's lemma, both directions on the translated fragment | Required for NEG4.5 |

## Tests

| Id | Test |
| --- | --- |
| T1 | The example above, as theorems: graph-valid, not evidence-valid, its display not `NegSound`. |
| T2 | A successful upgrade for `x ≤ 3`. |
| T3 | A false residual: valid of both kinds, and no witness (N4). |
| T4 | `probeRun` registered for soundness and `negRun` for coverage of one specification: the strong implication is refused, naming both runs. With both rows from `negRun`: offered. |
| T5 | The same claim kind registered from two conflicting imports: refused, naming both. |
| T6 | The successor query: `(2, 4)` excluded, and absence at 2 refused, since `(2, 3)` is a result. |
| T7 | A signed atom whose naive translation would leave the naturals (`-x ≤ -1` against `x ≥ 1`; `x ≤ -1`): translated with meaning kept, or refused by name. |

## Acceptance criteria

1. No classical axiom in B1 to B6.
2. NEG3's theorems keep their statements, apart from N6's rename.
3. `doc/NEGATION.md` isn't edited; the report proposes its changes.

## Out of scope

A generated negative search. Elimination of private variables. General linear stores. Capability rows on a `@[logic]` query: they come with the first generated negative request.

## What to report back

`doc/reports/REPORT-NEG4.md`. Design findings matter most: whether one display type with a validity parameter reads better than two; what other absence rules the milestone's query will want; where the natural-number domain could be lost in N10. `doc/TRACE.md` section 114 is reserved.
