# Task brief: step P17 (parameter hypotheses where a group needs them; key facts kept local)

20 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-M1-R2-A2-U2-G7-P16-V17-E10-I4a.md` (its section on P16, and its integration policy on I1 and I2), `doc/reports/REPORT-P16.md`, and `doc/DESIGN.md` Q24, D29, L19

## Goal and scope

Step P16 generalised a continuation's key hypothesis over future frames, inside a recursive group. A captured parameter still carries a fixed-frame hypothesis, and such a program is reported without keys. Separately, the inventory of programs without keys is still one global pinned list, which every merge changes.

Parts, in stop order:

- **P17.1** The proof form recorded.
- **P17.2** A captured parameter's hypothesis, generalised locally.
- **P17.3** The inventory as local facts, with the classification recomputed.

You may edit `Cleap/Meta/Keys.lean`, the keys part of `Cleap/Meta/Connect.lean`, `KicsLean/KeyShape.lean` (additions), `Cleap/Bridge/P15Tests.lean`, `Cleap/Bridge/P15Inventory.lean`, and the coverage tool where it reads key facts.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| S1 | Proof form | For each generated key proof the record says which form succeeded: fixed frame, future frames, or the fallback. Where the frame already occupies the region the future-frame obligation is vacuous; that is recorded too. |
| S2 | Three failures | A generator fault, a resource limit, and the known fixed-parameter limit are three reasons in the *missing proof* class, with different messages. |
| S3 | Local generalisation | When a group needs a captured parameter's hypothesis at a later frame, the stronger premise is carried through the capture, inside the group. The generator checks that every caller can supply it. The public fuel wrapper stays the compatibility boundary and is derived where possible. |
| S4 | No promotion | A fixed-frame function isn't given the stronger statement because it occurs in a group. A paired example is kept: the older proof succeeds and the stronger premise is unavailable. |
| S5 | A free region | Tests include a frame extension at a region that is really free, beside both discovery orders. |
| S6 | Local facts | Each module records, per declaration, the reason it has no keys when the reason is local (*inapplicable*, or *missing proof* with its cause). The *dependent* class is not recorded: it is recomputed by the check from the callees' facts, since a callee gaining keys changes a caller's class without editing the caller's module. |
| S7 | Pins | Per module, under the integration rules. The global list goes; the totals are printed, never pinned. |
| S8 | What a count means | A change in the totals is reported with its causes (a repaired binder, an added fixture, a new theorem). It measures nothing about how many programs needed a given rule. K4 stays open. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| G1 | Generated key consistency for one group with a captured parameter used after a frame extension | Required for P17.2 |

## Tests

| Id | Test |
| --- | --- |
| T1 | S4's paired example. |
| T2 | S5's free region; both discovery orders; a second extension. |
| T3 | An injected generator fault and a resource limit (fixtures): two messages, neither the fixed-parameter one (S2). |
| T4 | A callee that gains keys in one module: the caller's class changes in the check's output with no edit to the caller's module or its pin (S6). |
| T5 | Two branches that each add a declaration without keys to different modules: their pins merge without conflict (a scripted merge in the test). |
| T6 | `twinOne`, `twinTwo`, and the raw term with one key and two payloads: unchanged. |

## Acceptance criteria

1. No statement of P12 to P16 that a client uses changes.
2. No checked-in text states the number of programs without keys.
3. The coverage tool's check of key facts is non-vacuous: a fixture with a wrong local reason fails.

## Out of scope

Lists and polymorphic groups. A proof of the lifter invariant.

## What to report back

`doc/reports/REPORT-P17.md`, and the entry `doc/trace/P17.md`: which programs gained keys and by which form; what S3's check on callers found; the classes after the change, with causes.
