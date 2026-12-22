# Task brief: step P23 (key proofs through a guard inside a side of a choice)

22 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-I12-V23-P22-G13-M7-A8.md` (section 2, M7 P4), `doc/reports/REPORT-M7.md` F11, and `doc/DESIGN.md` D34, D43

**Near the root:** yes: `Cleap/Meta/Keys.lean`. One pull request, **after I14.1**. If `Keys.lean` can stay as it is and the rule be added from below, better.

## Goal and scope

A maximum guards each side of a choice. Its graph, its answers and its exclusions exist. Its key proof doesn't: the walk that writes it stops at such a guard. A claim that needs keys can't be made for the natural programs of this kind.

Parts, in stop order:

- **P23.1** The walk goes through a guard in a side of a choice.
- **P23.2** The mutants.

You may edit `Keys.lean`, `Cleap/Meta/PairGen.lean` if the rule is registered there, and new `Cleap/Bridge/P23*.lean`.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Read: `Audit/pins/keys/` has "missing proof: the walk fails at `KicsLean.linAtom`" for `M7Max.maxF`, `M7Max.exchanged`, `M7Max.max3` and `M4Tests.maxLo`. The runtime has the lemmas such a proof would use: `KeyS.choice` (each side under its own decision), `KeyS.guard_fresh`, `KeyS.guard_known'` (`KicsLean/KeyShape.lean`). **Not diagnosed:** at which goal the walk stops, and whether the reason is the key, the payload or the frame. That is the first thing to find.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| K1 | The context | Inside a side, the frame of what is known is that of the choice, extended by that side's decision and nothing from the other side. |
| K2 | One choice, read again | A choice bound above and read inside a side keeps its identity: the side that was taken is known there. |
| K3 | A guard's key | From the allocation, as elsewhere. Two sides may post different atoms at keys that differ by their sites. The same key with two payloads on one path is an error, and on two paths is not. |
| K4 | No theorem is assumed | If a lemma is missing, state it in `KeyShape.lean`'s terms and prove it downstream first. Moving it to the runtime is another change. |
| K5 | The report | The key column stays apart from the graph's and the answers', which stand without it. |

## Tests

| Id | Test |
| --- | --- |
| T1 | `maxF`, `exchanged`, `max3` and `maxLo` have generated key proofs. The pins change from "missing proof" for these and for no program for the worse. |
| T2 | One guard changed in `maxF`: the old proof doesn't check at the new program. |
| T3 | The sides exchanged with their guards left behind: likewise, and the message says where. |
| T4 | A shared choice read in both sides; a guard above the choice and one inside at the same variable. |
| T5 | A program with one key and two payloads on one path is still refused. |

## Acceptance criteria

1. T1 to T5. Axioms: `propext`, `Quot.sound`.
2. The time of the key walk over the tree, before and after.
3. For each program newly served, what claims it has now that it hadn't.

## Out of scope

Guards inside a function handed to a callee. New runtime forms.

## What to report back

`doc/reports/REPORT-P23.md`, `doc/trace/P23.md`: the programs that still have no key proof, grouped by reason.
