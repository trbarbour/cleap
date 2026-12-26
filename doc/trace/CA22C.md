# Step CA22C: which checkpoints a limited observer can tell apart (26 December)

Source: the brief CA22C in `doc/TASK-AGDA-CA22.md`. Base `cf83846ae29528ce7e2e739ab03a8aba67974fe8`. Report `doc/reports/REPORT-CA22C.md`. New files only: `agda/clients/CA22C/`, `agda/test/refused/CA22C/`, `agda/ca22c/roots.txt`, `agda/caf3/inventory/CA22C.tsv`, the report and this page. It imports landed modules only.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. A caller who sees only exhaustion, with q requested transitions in total | `Observing.statuses` and `quotas qs ≤ q`; `Plan` and `watched` for adaptive callers and other charges | The types |
| R2. The exact criterion, by truncating what is left at q + 1 | `Criterion.alike-lists`, `told-by-lists`, `alike`, `told-apart` | The proofs; an independent trial of 46,416 cases beforehand |
| R3. Whether answer demand stops a probe early | `alike` holds for every request and every fair charge | `Controls.stops-early`, `what-is-paid` |
| R4. Arbitrary histories against the single full-demand probe | `Criterion.single`, `steps-show` | `Controls.one-request`, `step-by-step`; `OneRequest` refused |
| R5. q = 0, a final failure, a gap, an early success | `Controls.nothing-allowed`, `in-a-gap`, `gap-too-long`, `stops-early` | By computing |
| R6. A caller who sees the next answer too | `Controls.replies` | `with-answers`, `last-answer`; `WithAnswers` refused |
| R7. The exact restoration contract is unchanged | No landed file is touched; `CA20J.Remaining` and `Checkpoint` are used as they are | The inventory gate |
| R8. A faulty variant that is detected | `Controls.one-less`, `for-nothing`, `told-the-cost` | By computing; `OneLess` refused |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA22C/{Observing,Criterion,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `test/refused/CA22C/*` | Refused, outside both | The core's | None |

No module declares a primitive or binds a builtin.

## Decisions, and what was rejected

**The charge is a parameter (R1, R3).** Two theorems, one for quotas and one for transitions made, would have had the same proof. The two inequalities of `Fair` are all that it uses, and `for-nothing` shows that the lower one is needed.

**Adaptive callers as a tree of requests (R1).** A caller may be a program that decides after each status. A list is the special case `fixed`. Lists alone would leave open whether deciding helps.

**The budget cuts a quota, and the caller isn't told (R1).** With transitions made as the charge, what is left of the budget shows how early a request stopped. That is an observation of its own (`told-the-cost`).

**A look with quota 0 at the start of `steps` (R4).** Without it an empty list shows no status, and for q = 0 nothing could be told apart.

**What is left, not what was spent, is compared.** The criterion is about the end of the search. `left-is` gives the connection to CA20J's number.

## Left open

The exact criterion for a caller who sees answers within a budget.
