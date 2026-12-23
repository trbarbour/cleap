# Task brief: step I22 (the road to `Equality`: cut `Search` out of it, then convert)

23 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/reports/REPORT-I20.md` (section 5), [the review of the Lean work](REVIEW-LEAN-THROUGH-399.md) (section 5) and `doc/DESIGN.md` L25, L26

**Near the root:** I22.1 touches `KicsLean/Meaning.lean` and `Search.lean`, and I22.3 the files under them. Each of these parts lands alone.

## Goal and scope

`Meaning` imports `Search` for one abbreviation. So an edit of the search rebuilds the meaning, the equality of answers, and what stands on them, though none of it uses the search.

Parts, in stop order:

- **I22.1** `Program` below `Search`, `Meaning` without `Search`, and true import lines for the files that got `Search` through it.
- **I22.2** The examples that run a search in the kernel move out of seven library files into client files.
- **I22.3** `Lifted`, then `Meaning`, then `Equality` as Lean modules.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Read from the import lines of `main` at `52d9e921`, by a script over the graph (nothing compiled):

| | |
| --- | --- |
| Modules of 769 that an edit of `Search` reaches | 659 |
| The same, with `Meaning` importing `Lifted`, `Order` and `Nth` in its place, before any import is added back | 585 |
| Files that import `Search` themselves | 5 |
| Files that import `Meaning` | six: `Answers`, `Equality`, `Numerals`, `WellScoped`, the root `KicsLean`, and `Cleap/Bridge/ChoicePick` |
| A second path from `Meaning` to `Search` | none |

The 74 modules between the two figures are an upper limit: some use `Search` and will name it. Step I20 compiled `Meaning` and `Equality` without `Search` in a scratch copy. Not run: anything else without it.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| N1 | Where `Program` goes | Into the lowest file whose subject it fits, or a file of its own. Its name and type don't change |
| N2 | Import lines | A file names what it uses. No file imports `Search` for a client's sake |
| N3 | Predicates whose meaning is the body (`Sat`, `InScope`, `Coherent`) | Public, with the body exposed. The module's text says which reductions a client may rely on. A transparent specification is a sound interface |
| N4 | Everything else | The body is hidden. A use in a proof gets a law; helpers stay private |
| N5 | All bodies at once | Step I20 withheld one body at a time, and that can't show that all can go together. The test is the real clients, elaborated from a clean build against the combined interface |
| N6 | Moved examples | Each keeps its name, statement and proof. The file it left mentions where it went. A test that runs in the kernel is a client and imports what it runs |
| N7 | `Search` itself | Not converted. Its fifty laws wait for a client that asks for the boundary |

## Tests

| Id | Test |
| --- | --- |
| T1 | Modules reached by three edits, before and after each part: a private proof, a public law, and a private body of `Search`. Counted from a real rebuild, with the time to the last required check |
| T2 | `Meaning` and `Equality` don't reach `Search`: a check over the import graph, with a planted import as its control |
| T3 | Every constant of the library, compared by name, type and axioms with `main`: moved ones are listed, none is lost |
| T4 | For each converted file, a client that proves something by the laws alone, and one that is refused when it unfolds a hidden body |

## Acceptance criteria

1. No statement changes and no axiom is added.
2. The report gives the three edits' figures apart, and doesn't claim a saving that legacy clients prevent.

## Out of scope

A header for `Search`; `Accumulated`, `Grounding` and what is above; dividing the audit.

## What to report back

`doc/reports/REPORT-I22.md`, `doc/trace/I22.md`: T1's table, and which of the 74 modules named `Search` again.
