# Task brief: step P14 (keys for a guarded value passed into a call)

19 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-B8-V11-G2-NEG3-P13-S12-E7-V13.md` (its section on P13), `doc/reports/REPORT-P13.md` (F1, F2), and `doc/DESIGN.md` Q24, L19

## Goal and scope

`let g := atom!(1 ≤ x) &> x; post1 g` and `(g, post1 g)` get no generated key consistency: a call's key lemma asks its argument to be in the frame, and the walk never applies `KeyS.bind`, which would put the argument's posts there. Step P13 pinned both as "no keys". This step gives the walk the rule.

Parts, in stop order:

- **P14.1** The rule at the binding.
- **P14.2** The two pinned cases, now positive.
- **P14.3** The controls.

You may edit `Cleap/Meta/Keys.lean`, the keys part of `Cleap/Meta/Connect.lean`, `KicsLean/KeyShape.lean` (additions) and `Cleap/Bridge/P12Tests.lean`. The legality tactic lives in `Cleap/Meta/MonoTac.lean` (the P13 brief named another file); this step doesn't change it.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** A change that adds generated declarations merges `main` and re-pins `Cleap/Bridge/AuditAll.lean` before review. Do not edit `doc/DESIGN.md`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| Y1 | Where | `KeyS.bind` is applied at the binding that introduces a guarded argument. The producer is proved consistent once; the frame is extended by its posts; each consumer is checked under that frame, with fresh regions for its own work. |
| Y2 | Which disjointness | Between the producer's allocation region and the callee's **new** sites. Not between the two whole footprints: that would refuse the sharing being proved. From the site literals (`Disj`). |
| Y3 | One origin | A value bound once and read twice has one origin; its payload at a fixed valuation is one. Two evaluations of the same producer syntax are two origins and get disjoint regions. The same guard syntax in two invocations with different environments is not one origin. |
| Y4 | The generator's argument | The doc comment of the walk's rule states Y3 as the reason the rule is sound, and names where the origin comes from (the binding; step V13's identity when available). |
| Y5 | K4 | The lifter invariant stays open. The report adds this case to the known ones. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| F1 | Generated `keyCons` for the scalar and the pair case above | Required for P14.2 |
| F2 | A raw-term statement of Y1's rule, proved without the tactic | Required for P14.1 |

## Tests

| Id | Test |
| --- | --- |
| T1 | P13's two pins flip from "no keys" to generated keys. |
| T2 | A callee that reads its one parameter twice. |
| T3 | Two independent evaluations of the producer, each passed to a call: keys by disjoint regions. |
| T4 | The raw term with one key and two payloads: still refused. |
| T5 | The left field fails before the right is probed: unchanged from P13. |

## Acceptance criteria

1. No statement of P12 or P13 changes.
2. The owner scan and the contract check pass.

## Out of scope

A proof of the lifter invariant. Higher-order callees.

## What to report back

`doc/reports/REPORT-P14.md`: whether the walk needed the origin as data or could read it from the term; any generated program that still has no keys. `doc/TRACE.md` section 118 is reserved.
