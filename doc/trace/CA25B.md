# Step CA25B: two kinds of evidence on one report (26 December)

Source: `doc/TASK-AGDA-CA25.md`, CA25B (PR 927). Starting commit `a5558f9c4fc1f028983c2952829f9404ea8a0f84`. Report `doc/reports/REPORT-CA25B.md`. New files only, under `agda/clients/CA25B/`, `agda/test/refused/CA25B/` and `agda/ca25b/`, with their lines in `agda/caf3/inventory/CA25B.tsv`. No earlier study, shared module, generator, `check.sh`, CI or pin is changed. Nothing of CA25A is used.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Hold the shorter solver and its report fixed | `Right.sum's-better`, for one `Report` | Its type; `Controls.on-one` |
| Prove or refute that each known verdict is preserved | Proved: `sum's-better`, `better`, `better-one`, `better-alone` | Agda; refused `OtherWay` |
| Decided keys in the inclusion argument | `fewer-open`, for any decisions | `decided-keys`, `decided-by` |
| Repeated keys | The premise `Once`; `once-sum`, `once-draws` | `as-met-is-worse`; refused `RepeatedKey` |
| Exhibit strict improvement | `improves`, `not-reached` | Agda, by `refl` |
| Preserve the unknown reason where both are unknown | `same-reason`, `keeps-reason` | `both-unknown`, `reason-by-theorem` |
| An answer-only draw that still cuts behind a reachable guard | CA20F's `carried` | `still-cut`, `still-cut-settled` |
| CA20F and CA23Q | `better`; `better-one`, by CA23Q's `same-ask` | Agda |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA25B/{Right,Controls}` | Verified core | None |
| `test/refused/CA25B/*` | Refused | None |

## Decisions, and what was rejected

**One relation with three cases** says everything at once: the status that stays, the improvement and the reason. Three separate theorems would leave open that there is no fourth case.

**The proof decides an open key** instead of removing it from the longer list. CA22L's two lemmas about a decision are enough then, and no list with an element taken out is needed.

**The report is arbitrary.** The soundness of either evidence would give the same status where both are known, but only for reports of a search, and it says nothing about when one is known.

**No compiled comparison.** CA20F's has both kinds of evidence on the same grid.

## Left open

Nothing of the brief.
