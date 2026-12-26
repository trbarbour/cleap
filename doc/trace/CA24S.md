# Step CA24S: clauses with the same common bit are one cut (26 December)

Source: `doc/TASK-AGDA-CA24.md`, CA24S (PR 866). Report `doc/reports/REPORT-CA24S.md`. Starting commit `1a3e0bd6cbe0023c9643edd2017d1b1e7b539e9e`, a main that contains CA23I (PR 845). New files only, under `agda/clients/CA24S/`, `agda/test/refused/CA24S/` and `agda/ca24s/`, and `agda/caf3/inventory/CA24S.tsv`. It imports landed modules only: CA13H, CA15B, CA15C, CA15D, CA18C, CA18H, CA19D, CA20E, CA21I, CA23I and the shared core. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. Repeated common tests are joined before the cases are made | `Groups.names`, `demands`, `groups` | `same-literal`, `many-clauses`; `CasePerClause` refused |
| R2. Disjoint and complete against CA23I's tagged count | `once-or-never`, `same-count`, `same-tags`, `exact` | `all-small`, `by-fuel`; `SignForgotten` refused |
| R3. Shared private bits, opposite literals, presets, contradictory demands | The controls | `shared-bit`, `opposite`, `preset-own`, `preset-common`, `contradiction`; `ContradictionCounted` refused |
| R4. Cases by different common keys against the number of clauses | `group-number` | `no-more-cases`, `names-once`; `case-numbers` |
| R5. No equality of lists from a proof about lengths | The theorems speak of numbers | `not-same-list`; `SameOrder` refused |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA24S/{Groups,Exact,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `test/refused/CA24S/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**One cut for each name, not for each literal (R1).** Opposite literals of one name need no cut of their own, since its two sides settle both.

**The proof is about one total row (R2).** An induction over the clauses, as in CA23I, doesn't fit, because a group takes clauses from all over the list.

**CA23I's theorem is used, not repeated (R2).** A case has no clause left, so CA23I's theorem for an answer without a clause gives each case's number.
