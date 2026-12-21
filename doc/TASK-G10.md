# Task brief: step G10 (the shared choice, generated)

21 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-E12-G9-P18-A4-R4-M3-I6-V19.md` (section 3, G9), and `doc/DESIGN.md` D34, D41

**Near the root:** none expected; `Cleap/Meta/GraphGen.lean` and the binder modules of G9. `doc/TASK-M4.md` also edits `GraphGen.lean`: it owns the result laws, this step the binders. Land one, then refresh the other.

## Goal and scope

G9 generates the telescope for dependent bindings and the readable theorem for two witnesses. The graph of a shared choice (`let z := 0 ? 1; (z, z)`) is proved by hand. It is the case in which a binding consumes a choice root, and the one that tells call-time choice from its absence.

Parts, in stop order:

- **G10.1** A shared binary choice as a telescope entry.
- **G10.2** The generated readable graph, with the mixed-pair regression and the control.
- **G10.3** Completeness with one valuation.
- **G10.4** The guard-order lesson of pull request 273, as a rule with a test.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

In Lean, over `Nat × Nat`: with `S r := ∃ z, (z = 0 ∨ z = 1) ∧ r = (z, z)`, `¬ S (0, 1)` and `¬ S (1, 0)`; with `I r := ∃ a b, (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) ∧ r = (a, b)`, `I (0, 1)`. So the two graphs differ exactly at the mixed pairs.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| Y1 | One environment, one valuation | A deterministic dependent binding consumes no new root. A shared choice consumes one, once, however often the bound variable is read. |
| Y2 | The entry | A telescope entry for a choice carries its root, its two alternatives as readable terms, and the footprint of what it may read. Later entries and the result read the bound variable, never the alternatives. |
| Y3 | The graph | Equivalent to `∃ z, (z = a ∨ z = b) ∧ r = f z`, generated for `(z, z)` with numerals and for one case where an alternative reads a public variable. |
| Y4 | Regression and control | Generated theorem: `(0, 1)` and `(1, 0)` aren't in the graph of the shared source. Control: the source with two independent choices has both. Each also by request, with a checked reason for the exclusions. |
| Y5 | Completeness | The proof carries one valuation of the root from the witness to both reads. A proof that picks the valuation per read doesn't typecheck against the statement; a mutant generator that duplicates the root is caught by Y4. |
| Y6 | Public observations | Total, as G9: bottom and a pair of bottoms aren't identified, and nothing in this step relies on a partial public pair. |
| Y7 | Guards before extraction | In metaprogram code, a shape is checked by a reader that returns the components as data (an option or a typed reason); no extraction that can panic sits in a Boolean conjunction beside its guard. A test of a refusal checks the reason, so that a default returned after a panic can't pass it. Search the binder and graph modules for the pattern and list what was changed. |
| Y8 | Scope | Binary choice of first-order values bound by `let`, read any number of times. n-ary choice by iteration if it falls out; otherwise reported. |

## Theorems

| # | Statement |
| --- | --- |
| H1 | Generated readable graph for the shared choice (Y3). |
| H2 | Generated exclusion of both mixed pairs; generated membership for the control. |
| H3 | Coverage and correctness by the public assembler, for the shared source. |

## Tests

| Id | Test |
| --- | --- |
| T1 | Y4, by theorem and by request. |
| T2 | The bound variable read three times, and zero times (the choice still consumes its root; the result doesn't depend on it). |
| T3 | A dependent binding after the choice (`let w := z + 1`): no new root (Y1), checked on the table of roots. |
| T4 | The mutant of Y5. |
| T5 | Y7: each changed site with a refusal test on its reason. |
| T6 | G9's clients unchanged. |

## Acceptance criteria

1. The hand proof of G9's shared-choice graph is replaced by the generated one, or kept only as a cross-check that states the same proposition.
2. Axioms: `propext`, `Quot.sound`. No `sorry`.

## Out of scope

Choice under a lambda. Partial public observations. Choices of function values (`doc/TASK-V20.md`).

## What to report back

`doc/reports/REPORT-G10.md`, and the entry `doc/trace/G10.md`: what the telescope needed to change; Y7's list.
