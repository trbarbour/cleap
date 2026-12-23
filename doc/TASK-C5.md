# Task brief: step C5 (what a count counts)

23 December 2026 · Drafted by Claude for Timothy Barbour · Follows [the review of CA2](REVIEW-CA2.md) (section 4) and `doc/DESIGN.md` D23, D24, D33, Q22, L18

**Near the root:** none. New `KicsLean/CountDerivations.lean` and tests. If a proof needs a change in `Search.lean`, stop and report it.

## Goal and scope

The review asks for a claim in Lean that promises counts, before anything is changed. There is one: a counted capsule (`KicsLean/CapsuleCount.lean`) reports how often a value occurs among the answers of an exhaustive search. Its overview says that the search reports each decision path once. That sentence is supported by tests and by no theorem.

Parts, in stop order:

- **C5.1** The answers of one round have different decision maps.
- **C5.2** For a round that is exhaustive, answers and derivations correspond one to one.
- **C5.3** The count of a counted capsule is the number of derivations of that value.
- **C5.4** A note on Q22, with no code.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Read on `main` at `f07fa1de`:

- `CountedBag.count` is a fold over `groundAnswers`, which has an entry for each reported answer.
- `Derivation t d D x` (`KicsLean/Levels.lean`) says that the map `D` is on level `d` and gives the value `x`. `searchAt_levels` proves one direction: a derivation within the budget is reported. No theorem says that every report has a derivation *and* that no two reports have the same one.
- `searchRounds` drops an answer of a later round that an earlier one had. It doesn't compare within a round, and rightly so if C5.1 holds.
- The tests pin 1, 2, 1, 2, 4 for the five programs of Q22. CA2's independent meaning in Agda gives the same five.

This is a gap in what is proved. **No wrong count is known.** Not run: any proof.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| K1 | What is distinct | The decision maps, and not the values: `0 ⁇ 0` has two answers. Two maps of siblings give different alternatives to one choice that was open. That is the invariant to carry through the search |
| K2 | Its hypotheses | Find the weakest that suffices (L24). A choice whose list of alternatives repeats a number would break it; if programs must be good for this, or free of variables, the statement says so, and a counterexample shows the need |
| K3 | “One to one” | A map from positions in the list of answers to derivations and one back, with both inverse laws, as data where a client would use it (L13). A `Perm` between the list of answers and a list of derivations without repeats is as good if it is simpler; choose one |
| K4 | Budget | The correspondence is claimed for a round without a cut only. For a cut round: each answer has a derivation, and no two the same |
| K5 | The public claim | C5.3 is stated on `CountedBag.count`, through the gate, as the user sees it. The overview of `CapsuleCount.lean` then names the theorem |
| K6 | What stays open | That a derivation of the target is what a user means by a way to get a value. That is Q22. C5.4 writes CA2's judgement as a candidate for the source side, with the five programs, and the two questions that the review leaves to CA4 |

## Tests

| Id | Test |
| --- | --- |
| T1 | Two mutants of the search: one that merges answers with equal values, one that reports an answer twice. The theorem's statement is false for each, shown on `0 ⁇ 0` and on a constant |
| T2 | The five programs: count and number of derivations, by the theorem and not by evaluation of both sides |
| T3 | The counterexample of K2 |
| T4 | A cut round of a program with four answers: two are reported, and nothing is said of the others |

## Acceptance criteria

1. Axioms at most `propext` and `Quot.sound`. No change to `Search.lean`, `Capsule.lean` or any answer.
2. If C5.1 is false for programs that pass the gate, the counterexample is the result of the step and comes back at once.

## Out of scope

Counts with unknowns or constraints; the source semantics of Q22 in Lean; order of answers.

## What to report back

`doc/reports/REPORT-C5.md`, `doc/trace/C5.md`: the hypotheses that were needed, and the note of C5.4.
