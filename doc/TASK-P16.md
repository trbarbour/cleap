# Task brief: step P16 (continuation hypotheses over future frames)

20 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-R1-A1-G5-G6-V16-P15-E9-U1.md` (its section 5, on P15), `doc/reports/REPORT-P15.md`, `doc/reports/REPORT-P14.md` (F3), and `doc/DESIGN.md` Q24, L19

## Goal and scope

A continuation's key hypothesis is stated at the frame where it was introduced. After a sharing step extends the frame, the hypothesis no longer applies, and the body gets no keys. Step P15 proved the missing law by hand for one group (`rec1_G_keys_ext`, `Cleap/Bridge/P15Tests.lean`) and rescued the example by changing the order of discovery. This step makes the law the generator's.

Parts, in stop order:

- **P16.1** The generalised hypothesis in the internal induction.
- **P16.2** The old client theorems derived.
- **P16.3** Both orders; a second extension.
- **P16.4** The re-post law, recorded with its scope.

You may edit `Cleap/Meta/Keys.lean`, the keys part of `Cleap/Meta/Connect.lean`, `KicsLean/KeyShape.lean` (additions), `Cleap/Bridge/P15Tests.lean` and `Cleap/Bridge/P15Inventory.lean` (the pin only; `doc/TASK-E10.md` changes its label, and whichever merges second merges `main` first).

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** Follow the integration rules of `doc/CHECKS.md` (20 December): `AuditAll` no longer pins totals, and a PR merges `main` only for a textual conflict or a need, not before review. Every command that emits a declaration has a registration test and an injected-failure test with a retry (step E9). Do not edit `doc/DESIGN.md`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| Q1 | The hypothesis | In the induction over a recursive group, a continuation's key hypothesis is quantified over every frame that extends the starting one compatibly: `∀ K', K ⊆ K' → Compat K' … → KeyS σ K' R' (k as)`. |
| Q2 | Clients | The theorem a client sees is stated at its starting frame, derived by instantiating `K' := K`. Generated signatures outside the group induction don't change unless the report shows a client that needs the general form. |
| Q3 | No inference | The general hypothesis is proved, not inferred from the old fixed-frame one. A test shows a continuation that has the old property and not the new. |
| Q4 | Order | Sharing the recursive call first stays, as an optimisation of search. Correctness no longer depends on it: both orders succeed. |
| Q5 | Re-post | Making a value known copies part of its posts along the chosen valuation path and then uses the continuation. Recorded as a lemma with a doc comment giving its scope: it justifies the composition without a fresh producer per copied guard; it says nothing about the cost of replay; it doesn't permit merging two producers that were allocated independently and look alike. |
| Q6 | Controls | `twinOne` and `twinTwo` stay, unchanged. |
| Q7 | K4 | Open. The inventory's classes say why proof generation stopped; they establish consistency of no program. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| K1 | Generated key consistency for `rec1`'s group with discovery in either order | Required for P16.1 |
| K2 | `rec1_G_keys_ext`, generated or derived from the generated induction; the hand proof removed or kept as reference | Required for P16.2 |
| K3 | Q5's lemma | Required for P16.4 |

## Tests

| Id | Test |
| --- | --- |
| T1 | `rec1` with the recursive call discovered first, and last (an option of the walk, set in a fixture only). |
| T2 | A continuation used after two successive extensions of the frame. |
| T3 | Q3's continuation: old hypothesis provable, new one not; the generator reports "no keys" for it, in the *missing proof* class, with that reason. |
| T4 | `twinOne`, `twinTwo`, and the raw term with one key and two payloads: unchanged. |
| T5 | The inventory before and after, by class, with the revision. |

## Acceptance criteria

1. No statement of P12 to P15 that a client uses changes.
2. Pins move only by counts, each explained.
3. The option of T1 is test-only, under step E9's text check.

## Out of scope

Lists and polymorphic groups (a coordinated project of its own: one parameterised list function with typing, monotonicity, legality, goodness and keys comes first). A proof of the lifter invariant. Reading origins emitted with the lift.

## What to report back

`doc/reports/REPORT-P16.md`: what `Compat` had to say; which inventory entries moved and why; whether any client needed the general form. The trace entry is `doc/trace/P16.md` (it replaces the reservation of TRACE section 136; `doc/CHECKS.md`, integration rules).
