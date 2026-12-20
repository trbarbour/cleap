# Task brief: step V18 (a validator guided by the emitted record)

20 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-M1-R2-A2-U2-G7-P16-V17-E10-I4a.md` (its section on V17), `doc/reports/REPORT-V17.md`, and `doc/DESIGN.md` Q25

## Goal and scope

The lift emits a record of each function's uses and each closure's capture. Production still decides by its older checks (`sharedRecSupply`, `recCallFault`), which refuse conservatively. This step builds the check that could replace them, runs it beside them, and replaces nothing yet.

Parts, in stop order:

- **V18.1** The validator.
- **V18.2** In parallel with the present checks; differences listed.
- **V18.3** The emitting declaration as the key of a record.
- **V18.4** Standalone lambdas from the emitter.

You may edit `Cleap/Bridge/Regions.lean`, `Cleap/Bridge/V10Tests.lean`, the emission command, the lifter where it emits, and `Cleap/Meta/PairTarget.lean` (the parallel run only). No other brief edits these.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| R1 | What is matched | Each occurrence in the lifted body, once, before inlining: its literal base and digit, its receiver, the enclosing unit or lambda, and the recursive context that consumes it. Against the record. |
| R2 | Parallel | On every supported lift the validator and the present checks both run. A disagreement is reported with both verdicts; production's verdict stands. |
| R3 | When refusals may go | Only when the validator shows both: it accepts every intended shape the present checks accept, and it refuses `mutTwo`, `mutConst`, a digit alias and a swapped receiver. This step shows it or says what is missing; it retires nothing. |
| R4 | Hand-written levels | Out of the validator's scope; they keep their own route. An absent record means provenance is unavailable for this route, and no message says more. |
| R5 | The key | A record is found by the declaration that emitted it. A name locates a record and doesn't show the body corresponds: on consumption the link to the **current** declaration is verified (the body's hash or a checked equation, as step V17's link). |
| R6 | Equal histories | `addC` and `addTwo` have equal histories and are different declarations. No lookup goes by history. |
| R7 | Lambdas | A closure's body is emitted by the lifter as a standalone lambda with a checked tie to the original body, and walked independently. A definitional equality alone isn't the tie: it can erase the distinction the history check observes. |
| R8 | Two captures | Captured data and captured supply are recorded apart. A closure can share its captured argument and still receive a fresh supply at each application. |
| R9 | Three claims | Denotation, exposed sites and history stay three claims. `sameHistory_of_sameUses` concludes history with empty origins; nested identities after instantiation and actual origins keep their own checks (`OriginsIn`). |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| E1 | Soundness of the validator: an accepted body's uses are the record's, up to V17's renaming | Required for V18.1 |
| E2 | R7's tie for the closures of V15's to V17's fixtures | Required for V18.4 |

## Tests

| Id | Test |
| --- | --- |
| T1 | R3's four refusals, by the validator alone. |
| T2 | Every supported lift in the tree: validator against present checks; the list of disagreements, pinned per module. |
| T3 | A stale record: the declaration's body changed after emission. Refused on consumption. |
| T4 | Two modules that each emit a record under one declaration name, imported together: refused. A failure injected after emission: nothing remains; retry. |
| T5 | A closure that shares its captured argument, applied twice: one captured datum, two supplies (R8). |
| T6 | V17's nested relabelling counterexample and its permutation results with folded uses: unchanged. |

## Acceptance criteria

1. No production verdict changes.
2. No statement of V13 to V17 is weakened.
3. Axioms unchanged.

## Out of scope

Retiring a production check. Two recursive calls in the model. Origins in the keys walk.

## What to report back

`doc/reports/REPORT-V18.md`, and the entry `doc/trace/V18.md`: T2's list and what each disagreement means; what R3 still lacks; the cost of R5's verification.
