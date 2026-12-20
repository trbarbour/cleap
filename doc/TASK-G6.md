# Task brief: step G6 (one representation of a public binder)

19 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-G3-NEG4-G4-V14-V15-P14-E8.md` (its decisions on G3.4 and G4.5, and step 3 of its order), `doc/reports/REPORT-G3.md` (F3), `doc/reports/REPORT-G4.md` (section 4), and `doc/DESIGN.md` D43, D41

## Goal and scope

**Start this step when step G5 has merged.**

The graph commands have two routes: several named number inputs (`NumPub`, `Cleap/Bridge/GraphGen.lean`), and one leading public pair (`Cleap/Bridge/GraphGenPair.lean`), each with its own elaborator per command. A query with a number and a pair among its inputs is refused. This step gives both routes one representation. It doesn't yet accept mixed inputs.

Parts, in stop order:

- **G6.1** The typed binder: footprint, decoder, realiser, composition.
- **G6.2** The number and pair routes as instances.
- **G6.3** The pair readers out of the examples.
- **G6.4** Errors: a recognised request never falls through.
- **G6.5** One mixed query, if the laws allow it. **Wanted, not required.**

You may edit the graph modules and generators, and move the reusable part of `PairEnvJoint`, `PairEnvKit` and `PairEnvEmit` to library modules (updating `Audit/Inventory.lean`'s classification). `doc/TASK-U1.md` edits the commands' messages; whichever merges second merges `main` first.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** A change that adds generated declarations merges `main` and re-pins `Cleap/Bridge/AuditAll.lean` before review. Do not edit `doc/DESIGN.md`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| U1 | The interface of a binder | For a type: an *interface footprint* (the roots agreement is asked on; for a pair, its root and its field paths), a *decoder* that respects agreement on the footprint, a *realiser* with its decoding law (and the domain membership it gives), and the *conditions for composing* with other binders (disjoint footprints). |
| U2 | What stays | `Sel`, `OpenAt`, `Fixed` and their theorems. Names and allocation roots stay beside the selection, not in it. |
| U3 | Instances | `NumPub` and the pair's data are proved to be instances; the existing generated statements are derived, with unchanged statements. |
| U4 | Readers | A pair reader used by a library generator lives in a library module. No library module imports an example. |
| U5 | Two elaborators | Allowed while migrating. A request an elaborator recognises and can't prove gives that proof's error. `throwUnsupportedSyntax` is only for a request the elaborator doesn't recognise. If the migration ends with one elaborator, better. |
| U6 | No silent fallback | A failed graph request doesn't emit or advertise closed claims. A capability whose prerequisite was rolled back isn't listed by `#logic_claims`. |
| U7 | Mixed inputs | Still refused by name, unless G6.5 is reached; then exactly one query, with asymmetric test data. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| D1 | U1's laws as a structure or class, with the number and pair instances | Required for G6.1, G6.2 |
| D2 | Soundness and coverage of a selection of typed binders from the laws, with G3's and G4's theorems as corollaries | Required for G6.2 |
| D3 | For G6.5: a number input and a pair input in one query | Wanted |

## Tests

| Id | Test |
| --- | --- |
| T1 | The two elaborators' modules imported in both orders: same results, same messages. |
| T2 | A number binder with a pair result, and a pair binder with a number result. |
| T3 | A recognised pair request whose proof fails (a fixture): the proof's error, not "unsupported" and not the other route's message. |
| T4 | A graph request that fails after `#logic_pair_source` succeeded: `#logic_claims` lists no graph capability; a successful sibling claim stays (step E8's distinction). |
| T5 | G3's, G4's and G5's tests, unchanged statements. |

## Acceptance criteria

1. The module inventory classifies no library module with the examples because of an import.
2. Axioms: at most `propext`, `Quot.sound`.
3. Registration and injected-failure tests cover every elaborator that remains.

## Out of scope

Mixed inputs beyond G6.5. A third binder type. A Boolean public input.

## What to report back

`doc/reports/REPORT-G6.md`. Design findings matter most: whether the composition condition is only disjointness; what a sum-typed binder would need; whether one elaborator was reached and what stopped it otherwise. `doc/TRACE.md` section 124 is reserved.
