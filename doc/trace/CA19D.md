# Step CA19D: alternatives with hidden local bits (25 December)

Source: `doc/TASK-AGDA-CA19.md`, CA19D (PR 653). Report `doc/reports/REPORT-CA19D.md`. Starting commit `c353322ba229bb862f5ac0eda121e833d5f614bd`. New files only, under `agda/clients/CA19D/`, `agda/test/refused/CA19D/` and `agda/ca19d/`, and `agda/caf3/inventory/CA19D.tsv`. It imports landed modules only: CA13H, CA15B, CA15D, CA18C and the shared core. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. Two alternatives share a visible context and have different numbers of local bits | `Spec.Branch`, `Spec.Search`, `Hide.account` | `zero-two-counts`, `five` |
| R2. CA15D's fresh extension and supported hiding | `Hide.extended`, `hide`, `drops` | `removal`, `as-before`, `extended-lists` |
| R3. Visible refinement and projection commute, by explicit reindexing | `Spec.skip`, `lifted` | `hide-restrict`, `hidden-narrow`, `removal-restrict`, `removed-narrow`; `NotMoved` refused |
| R4. Existence, tagged completions and visible rows are compared | `hidden-means`, `told-means`; `whole`; `hidden-rows`, `removed-rows` | `zero-two-counts`, `follows-counts` |
| R5. Where multiplicity changes | `Counts.left-open`, `copies` | `uniform`, `hidden-lists`, `factor-stays`; `SameCount` refused |
| R6. Zero against two locals; an unconstrained one | `free₀`, `free₂` | `zero-two-counts`, `factors` |
| R7. A local constrained by a visible bit | `follows₁`, `follows₂`, `forces₁` | `follows-counts`, `still-known` |
| R8. A contradictory alternative | `no-way` | `contradictory` |
| R9. No condition mentions a hidden bit | The type of `restrict`; `Hide.lowered` | `hidden-name`, `no-meaning`; `HiddenBit`, `OtherBranch` refused |
| R10. The renaming mutated to alias two alternatives' locals, with a separating client | `Apart.apart`, `joint`; the mutant `Controls.aliased` | `both-fit`, `both-at-once`, `same-rows-more-pairs`; `Aliased` refused |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA19D/{Spec,Hide,Commute,Counts,Whole,Apart,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `test/refused/CA19D/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**The number of local bits is in the type of a row (R1).** One large context for all alternatives would need padding. The padding would be open, and would double rows that the alternative knows nothing of.

**Hiding and removing are two operations (R2, R5).** Hiding alone keeps multiplicity, and removing changes it. In one operation the loss would have no place.

**The commutation is an equation between answers (R3).** An equation between lists of rows would have been enough for reading out. The stronger one also lets a client narrow, hide and narrow again in any order.

**The factor is read from the solved alternative (R5).** To count the completions of each visible row would list them. The number of open entries is the same for all rows, and nothing is listed.

**The alias control has a client that holds both alternatives (R10).** In separate stores two alternatives never see each other's names, so the mutant would do no harm there.
