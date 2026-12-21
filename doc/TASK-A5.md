# Task brief: step A5 (negative evidence: the rule inventory, exactness per input, one library)

21 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-E12-G9-P18-A4-R4-M3-I6-V19.md` (section 5, A4), and `doc/DESIGN.md` D43

**Near the root:** none. The certificate libraries, the search, `#logic_neg_table` and their tests.

## Goal and scope

A4 built the root-directed search and proved the support-two lemma. Three things it left: nobody can read off which rules exist and where each is exact; a reply doesn't say where the search it ran is incomplete for this input; and two libraries stand side by side.

Parts, in stop order:

- **A5.1** The published inventory.
- **A5.2** Exactness at this input, in the reply.
- **A5.3** The older library retired.
- **A5.4** The private-result mismatch, minimised.
- **A5.5** The leading-atom summary shared within one proposal call.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| Z1 | The inventory | One generated table, checked against the constructors of the certificate type so that a new constructor without a row fails the build: for each rule its demand, how it changes the evidence, its condition of exactness, and for the joint guard **both** scopes. With one worked case of a disabled root beneath an enabled one. Printed by a command; the checked-in copy is compared with it. |
| Z2 | Exactness report | A reply to a negative or absence request lists the enabled searches that lack exactness at this input, with the checker used, derived from the same decisions that produce the status. "No refutation found" never reads as "satisfiable", also with three necessary rows (the support-two bound counts rows). |
| Z3 | Roots | Removing a root weakens the question; it is never reported as absence under the original table. A hint is a candidate, checked like any other. |
| Z4 | Retirement | The R3 compatibility tests move to the extended library. Then the older library and its checker go. Kept: the translation of old certificates, with a test that a translated certificate checks to the same verdict. Not claimed: that the translation is complete in the other direction, or that exactness transfers anywhere but at leaves. |
| Z5 | The mismatch | A4 reported a private-result case where the two routes disagree. Minimise it to one case split that returns either the public input or the private scrutinee. State which answer is right against the graph, fix the wrong route or record the limit with a typed reason. |
| Z6 | Sharing | The summary of leading atoms is computed once per proposal call. The checker's replay doesn't use it. A test compares replies with sharing on and off, as data. Wider sharing waits for the agreement proof named in D43. |

## Theorems

| # | Statement |
| --- | --- |
| H1 | For the translation: an accepted old certificate translates to an accepted new one for the same claim. |
| H2 | Z5's minimal case: the graph's verdict, proved. |

## Tests

| Id | Test |
| --- | --- |
| T1 | A scratch constructor without an inventory row: the build fails (injected, then removed). |
| T2 | An input with three necessary rows: the reply names the search as inexact here. An input within support two: no such line. |
| T3 | Z3: a table with a root removed. |
| T4 | Every R3 test on the extended library, replies compared as data with the old ones before removal. |
| T5 | Z5's case by both routes. |
| T6 | Z6 on and off. |

## Acceptance criteria

1. One certificate library after the step.
2. The rename rule of `doc/CHECKS.md` for every removed name.
3. Axioms: `propext`, `Quot.sound`. No `sorry`.

## Out of scope

A generated negative search. Residual disequality. A wider cache.

## What to report back

`doc/reports/REPORT-A5.md`, and the entry `doc/trace/A5.md`: the inventory; Z5's cause; what still depends on a removed name.
