# Step CA36A: which single guard is enough (30 December)

Source: `doc/TASK-AGDA-CA36.md`, CA36A and its acceptance (PR 1571). Report `doc/reports/REPORT-CA36A.md`. Starting commit `001d8780`. New files only, under `agda/clients/CA36A/`, `agda/test/refused/CA36A/` and `agda/ca36a/`, and the step's own lines in `agda/caf3/inventory/CA36A.tsv`. The modules import `Kics`, the study's shared modules and landed steps only.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Every eligible exclusion, the landed name decision for the rest | `select`, `without` | `guarded`, `Works`; `FirstOnly` |
| Soundness and completeness for that presentation class | `Selected`, `Refusal` | their types, `one-copy`; `OneLeftOut` |
| Names first, then the route that already succeeds | `from-plan` | `same-route`, `as-before` |
| The smallest refusal that depends on the order, or invariance | `Same` | `refused-alike`, `up-to-0`, `up-to-1`, `one-exclusion`; `order`, `sweep` |
| Contradictory requests, copies and little fuel | `Caller.ask` | `kept`; `contradictory`, `guarded-away`, `copies`, `little-fuel` |
| Unsupported apart from complete with no rows | `Promise` | `no-rows`, `still-refused`; `RefusedIsEmpty` |
| Beside the brief: any single guard, also an unwritten one | `Wider.decide` | its type; `Others` |
