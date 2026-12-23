# Task brief: step P24 (keys for one guarded value read twice)

23 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/reports/REPORT-P23.md` section 8, `doc/REVIEW-I13-I14-I15-V24-P23-A9-G14-M8.md` (section 4), and `doc/DESIGN.md` D41

**Near the root:** yes: `Cleap/Meta/Keys.lean`. One pull request. **After stage A of step I17.**

## Goal and scope

`let y := atom!(1 ≤ k) &> k; add y y` reads one guard twice. It posts one atom, once. Step P23 proves the keys of such a program where a choice is present, and without one the second attempt isn’t made. A larger class of programs gets key proofs by trying it.

- **P24.1** The second attempt without a choice.
- **P24.2** The controls.

You may edit `Keys.lean` and its tests, and new `Cleap/Bridge/P24*.lean`.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Read: `evalKeysShared` runs the plain walk, and if that fails for an ordinary reason and the goal mentions `choice2`, the walk by sides. The proposal is to drop the second condition. `P18Tests` uses `sharedAtom` as its program without a key proof. **Not run:** the attempt without the condition; how long it takes on goals that have no proof.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| K1 | What is shown | That the guard’s posts agree because they are one binding’s. The theorem is about a sharing that the program has. Nothing here introduces one. |
| K2 | The fallback’s order | As it is: plain walk, state restored, second walk; the first error is reported if both fail for ordinary reasons; a fault or a limit in the second is never hidden. |
| K3 | When it is tried | When the goal has a shared binding with a guard in it, seen from the goal, not for every failure. Measure what the attempt costs where it fails. |
| K4 | The old negative test | `sharedAtom` becomes a positive one. `P18Tests` gets another refused program that is unsupported for a reason of its own, named in the pin. |

## Tests

| Id | Test |
| --- | --- |
| T1 | `sharedAtom` and two programs like it, one with the guarded value read three times, one with a guard inside a guard: key proofs. |
| T2 | **Two guards with the same text, allocated separately,** each read once: their keys are two. The proof doesn’t identify them, and a mutant that gives them one key and different atoms has none. |
| T3 | The four programs of step P23 and the hand proof `readAgain`: as they were. |
| T4 | An injected fault in the second walk is reported as a fault, and a retry succeeds. |
| T5 | The pins of all programs: only gains, or each loss explained. |

## Out of scope

Keys across runs, and any change to what a program allocates.

## What to report back

`doc/reports/REPORT-P24.md`, `doc/trace/P24.md`: programs gained by kind, the cost of failed attempts, and what is refused still.
