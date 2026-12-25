# Step CA19C: narrowable answers from the runtime's search (25 December)

Source: `doc/TASK-AGDA-CA19.md`, CA19C (PR 653). Report `doc/reports/REPORT-CA19C.md`. Starting commit `c353322ba229bb862f5ac0eda121e833d5f614bd`. New files only, under `agda/clients/CA19C/`, `agda/test/refused/CA19C/` and `agda/ca19c/`, and `agda/caf3/inventory/CA19C.tsv`. It imports landed modules only: CA13H, CA15B, CA15D, CA18C and the shared core. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. `searched` and `whole` composed for a common context | `Linked.from-runtime`, `as-specified` | `left-is-cut`, `all-the-fuel` |
| R2. Each success position has the region that its completions come from | `Noted.regions`, `Positions.region-at` | `region-beside`, `arises`, `one-position`, `has-position` |
| R3. Expand and filter agrees in order with narrow and read out | `one-way`, `with-regions` | `twins-rows`, `refused-region` |
| R4. The extra evidence is named | `Success`, `noted` | `runtime-noted`, `same-answers`, `same-status` |
| R5. A bare list isn't enough | `no-rebuilding` | `same-outcome`, `told-apart`; `OutcomeAlone` refused |
| R6. Left cut with right success | `cut-left` | `left-is-cut`; `CutAsComplete` refused |
| R7. Identical visible values | `twins` | `one-for-all`; `OneForAll` refused |
| R8. A wholly contradicted region; two filters | `then-more` | `refused-region`, `two-filters` |
| R9. Resumption by `resumed` | `Resumed.in-place` | `in-its-place` |
| R10. In place against appended | `path-by-path`, `same-bag` | `put-behind`; `PutBehind` refused |
| R11. The search's own first decisions | `Agree` in `runtime-noted` | `begun-right`, `unread-start`; `ForgottenStart` refused |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA19C/{Noted,Linked,Positions,Resumed,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `test/refused/CA19C/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**The program notes what it reads (R4).** Regions from CA15B's account need the whole search a second time. A changed runtime would be a shared change. The noted program needs neither, and its link is proved with the landed `searched`.

**A position is a value with its place in the list (R2).** A value alone doesn't name a success, since two can be equal. A number would need an index into the list and says no more.

**`no-rebuilding` is about functions of the whole outcome (R5).** To show that one particular way fails would leave the others open.

**The bag theorem is about successes with regions (R10).** For values alone it would be weaker: equal values from different regions could be exchanged.
