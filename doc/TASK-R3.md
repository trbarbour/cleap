# Task brief: step R3 (a request says which question it asks)

20 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-M1-R2-A2-U2-G7-P16-V17-E10-I4a.md` (its section on M1, the request table and F1, F3 to F5; R2 proposals 1, 2, 4 and the interface issue), `doc/reports/REPORT-M1.md`, `doc/reports/REPORT-R2-NEG.md`, and `doc/DESIGN.md` D41, D43

## Goal and scope

`Request` (`Cleap/Bridge/NegTable.lean`) has an input and a total output `v`, whatever is asked. M1's client passes 2 when it asks about absence at 2 and 4 when it asks at 4. That works while every rule proves absence. This step separates the two questions before the first rule that excludes one value exists, and adds that rule.

| Request | Decided positively by | Decided negatively by |
| --- | --- | --- |
| Is `v` an output at `x`? | Membership of the graph for this value | A refutation for this value, an absence proof specialised to it included |
| Is there any total output at `x`? | One total output with its membership | Exclusion of every total output, over all private realisations |

Parts, in stop order:

- **R3.1** Two requests, two reply types, one conversion.
- **R3.2** "Has a result", witnessed.
- **R3.3** Value exclusion by inversion.
- **R3.4** A checker's operations cohere.
- **R3.5** The converse decoding law for the number binder.
- **R3.6** The old checker retired; the visit bound.

You may edit `Cleap/Bridge/NegTable.lean`, `NegTableGen.lean`, `AbsSearch.lean`, `Binder.lean` (additions), M1's client and tests, R1's and R2's tests. `doc/TASK-A3.md` restructures the rule library in `AbsRules.lean`, `AbsCases.lean` and `AbsSearch.lean`'s library part; whichever is selected second for merging is refreshed then.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

By reading at `39ebc10`: `Request` has fields `input`, `v`, `obs : Total v`, `direct`, `listAll`. `TableChecker` has `check`, `exactAt`, `listAll` and `listExact` as independent fields; nothing relates `check` returning nothing to `listAll` being empty. In Lean: `(∃ y, y = 0 ∧ 1 = 1)` holds and `1 = 0` doesn't, so for `let y := free; guard (y = 0); return 1` the value 1 is a result though the guard fails with 1 substituted for `y`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| Q1 | Two constructors | `Request.value x v` and `Request.any x`, or a family indexed by the kind, with **distinct reply types**. An absence request has no output field. |
| Q2 | Conversion | From an answer to `any x` that proves absence, to an answer to `value x v` for each total `v`. One way only. No function builds an absence answer from a value answer. |
| Q3 | No hiding | With several enabled rules, a success about one value never ends a search that was asked about absence. The reply to `any x` is built only from rules whose scope is *no result*. |
| Q4 | Three things apart | A domain failure (the input isn't total, or isn't attainable), no certificate, and an operational cut are three outcomes for either request. |
| Q5 | Has a result | A reply to `any x` may be positive: a concrete total value with a proof of membership in the source graph. That is sufficient. If the reply says the value was found by a round, it also carries the representation in that round; schedule conditions sit on a separate coverage corollary. An existential in `Prop` isn't a reply. |
| Q6 | For `bounded` | The witness is `x` when `x ≤ 3`, through `graph_iff`. This decides existence at every input with no search. `bounded_val` relates a represented result to its private read where that helps; no unique private witness is required in general. |
| Q7 | Value exclusion | A rule of scope *this value*: invert any derivation of the requested output and show that every compatible environment violates a necessary guard. Its premise is a proved inverse relation for the result expression, or the checked readable equivalence. Substituting the output for a private variable is licensed only by a lemma that the result **is** that variable. |
| Q8 | Coherence | `TableChecker` gains a field relating its operations (when listing is exact and non-empty, the status isn't "no certificate found"), or the status function promotes a listed certificate of the requested scope. Choose; `libTableChecker` must satisfy it. |
| Q9 | One per root | Exact root membership is stated with uniqueness, or the display normalises by root. Duplicates aren't shown. |
| Q10 | Decoding | The converse decoding law for the standard number decoder (`numB`), from admissibility, lifted to a typed selection beside the realisation direction. M1's first-leading-number record uses it; no new route. |
| Q11 | Retire | `NamedChecker` and `onTable` go, after the label-swap and disabled-root tests run on the live path. The counterexample to filtering a global first success stays as a test of the live search. |
| Q12 | The bound | A theorem: the counted recursive visits of `admCertN` are bounded by the size of the source tree. Its doc comment says it bounds nothing else: `jointFalse` can rescan the leading guards at each suffix of a guard chain, and the bounds check counts as one visit. Atom inspections are measured separately in the report before anything is optimised. |
| Q13 | Records | One checked record interface for every route; the number route may construct its evidence differently behind it. An unsupported binder selection is refused by name. M1's agreement test `t5` stays. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| A1 | Q2's conversion, with its soundness | Required for R3.1 |
| A2 | Q5: a positive reply to `any x` is sound; for `bounded`, existence at `x` iff `x ≤ 3`, generated or three lines from `graph_iff` | Required for R3.2 |
| A3 | Q7's rule with its exclusion theorem, scope *this value* | Required for R3.3 |
| A4 | Q8 for `libTableChecker` | Required for R3.4 |
| A5 | Q10 | Required for R3.5 |
| A6 | Q12 | Required for R3.6 |

## Tests

| Id | Test |
| --- | --- |
| T1 | `bounded` at 2: `any 2` answers "has a result" with witness 2; `value 2 4` answers excluded, certified by Q7's rule; neither says "no result". At 4: `any 4` certifies absence; `value 4 4` is answered through Q2. |
| T2 | A table with a value-scope rule and an absence rule both enabled, where only the value rule applies: `any x` is unanswered or positive, never "certified" by the value rule (Q3). |
| T3 | `let y := free; guard (y = 0); return 1`: `value _ 1` is **not** excluded; a scratch rule that substitutes the output for `y` would exclude it, and is rejected by Q7's premise. Kept as a regression. |
| T4 | A generic checker whose single search always returns nothing and whose exact listing finds a certificate: with Q8, either it can't be constructed or the status is certified. |
| T5 | A listing with two trees of one root: one line displayed (Q9). |
| T6 | A non-total number input; an attainable input with an empty graph; a cut: three outcomes (Q4), for both requests. |
| T7 | R1's four faults and R2's tests on the live path, after Q11. |

## Acceptance criteria

1. M1's client has no dummy output value, and still builds alone within a page.
2. No classical axiom; axiom pins of R1, R2 and M1 unchanged or explained.
3. The report's three-column table: generated, proved by hand, proposed.

## Out of scope

A negative search. Search-dependent answers and branch references. New absence rules (A3).

## What to report back

`doc/reports/REPORT-R3.md`, and the entry `doc/trace/R3.md`. Design findings matter most: whether an indexed family or two types read better in a client; what Q7's inverse relation is for a result that isn't a variable; what the atom-inspection counts were.
