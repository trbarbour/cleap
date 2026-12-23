# Task brief: step V27 (what a unit runs, and how often)

23 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/reports/REPORT-V26.md` (section 3), [the review of the Lean work](REVIEW-LEAN-THROUGH-399.md) (section 2) and `doc/DESIGN.md` L20, D34, Q25

**Near the root:** none, if the lemma stays in `Cleap/Bridge/`. The validator changes only in V27.3.

## Goal and scope

A proved obligation lifts refusal G3 for `List.filter`'s class. The kernel accepts such a theorem also for a unit whose matcher runs its first arm twice, because no value differs. And a trusted function that keeps a site and says that its call never runs isn't caught by the validator. What is missing is a statement about execution, tied to a semantics that has steps.

Parts, in stop order:

- **V27.1** A semantics of the class's term that records its runs.
- **V27.2** The lemma for the class: what the obligation asserts about runs is what this semantics does.
- **V27.3** The comparison of the arm, made by the validator itself (the proposal of REPORT-V26 section 3).

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Read in `V24Decide.lean` and REPORT-V26; nothing was run. The class's term is `Tm [] [] .list`, `decideArm` compares the arm written from it with the unit's, and the sites come from the validator's own reading.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| H1 | What is recorded | The runs, as a list of events. An event is a site and its identity of the moment. A site can run several times or never, and a shared value runs once however often it is read |
| H2 | Whose semantics | One evaluator for the term language, with the events as a second result. Forgetting them gives the present value, by a theorem. No second semantics |
| H3 | The lemma | For the class: on every path, the events are among the sites that the obligation calls live, each as often as it says, and none is a site that it calls dead. By induction on the term, or on the evaluator |
| H4 | How far it reaches | From the term to its events. From the term to the emitted arm it is still the comparison that carries it, and the report says so. A compiled program's cost isn't meant |
| H5 | Trust | After V27.3 the class hands over a term and the writer of its arm. The validator compares expressions. The writer is trusted in place of the whole decision, and the list of what is trusted gets no longer |
| H6 | A term that is read again | If a later rule computes on a term, its quotation is compared with the checked one first, and the table and the sites are the checked ones |
| H7 | Other classes | None is added. A class without its lemma is refused |

## Tests

| Id | Test |
| --- | --- |
| T1 | The two mutants of REPORT-V26 that aren't caught (a site listed but dropped from the statement; a site kept and called dead): both refused after V27.3 |
| T2 | A matcher that runs an arm twice with the same value: the events differ and the values don't |
| T3 | A site that is really dead on one path and live on another |
| T4 | A shared recursive result that is read twice: one event. The same call written twice: two |
| T5 | The four units that have the exception keep it, and no other gets it |

## Acceptance criteria

1. No verdict on a unit of the tree changes.
2. Axioms at most `propext` and `Quot.sound`.

## Out of scope

The rule for recursion over a list; events of a whole program (step C6 has them for a source language of its own, and the two shouldn't be made one before both exist).

## What to report back

`doc/reports/REPORT-V27.md`, `doc/trace/V27.md`: the list of what is trusted, before and after.
