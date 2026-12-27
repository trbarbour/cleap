# Step CA25S: clauses by free classes, not by names (26 December)

Source: `doc/TASK-AGDA-CA25.md`, CA25S (PR 927). Report `doc/reports/REPORT-CA25S.md`. Starting commit `89dd143eadc037bc80fc0351739eb2619116ef57`, which contains CA24K and CA24S. New files only, under `agda/clients/CA25S/`, `agda/test/refused/CA25S/` and `agda/ca25s/`, and `agda/caf3/inventory/CA25S.tsv`. It imports landed modules only: CA13H, CA15B, CA15C, CA15D, CA18C, CA18H, CA19D, CA20E, CA21I, CA23I, CA24S and the shared core. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. Common literals split by free classes under the caller's solved conditions | `Classes.solved`, `free-form`, `free-groups` | `free-form-val`, `free-form-settled`, `names-open`, `any-bits`; `one-class`; `NamesForClasses` refused |
| R2. Polarity through complement links | `Classes.put-in` | `same-clauses`; `sign`, `not-unturned`; `SignForgotten` refused |
| R3. Known classes discharged | `Classes.if-fails` | `same-clauses`; `known`, `end-known`; `KnownAsked` refused |
| R4. The number for each tag, with contradictions and no clauses | `Classes.count`, `by-tag` | `same-count`, `same-tags`, `exact`; `contradiction`, `no-clauses`, `by-fuel`, `all-small`; `ContradictionOneCase` refused |
| R5. Cases built against grouping by name on an equality chain | `Controls.on-chain` | `no-more-cases`, `free-number`; `chains` |
| R6. A control that forgets a sign | `Controls.unturned` | `sign-matters`, `not-unturned`; `SignForgotten` refused |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA25S/*` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `test/refused/CA25S/*` | Refused, outside it | The core's | None |

## Decisions, and what was rejected

**The clauses are rewritten, and the grouping is CA24S's (R1).** A second grouping by classes would repeat the proof that the cases are disjoint and complete.

**The store knows the path and the alternative, too, and not only the caller's conditions (R1).** The names that the caller sees are always defined by bits of the path. Without those definitions x and z could be one bit unnoticed.

**What the caller sees is a definition in the store, and not an equation told to it (R1).** By its type a store can't contradict itself, so nothing needs solving before the first condition.

**A known literal is settled before the cases, and not inside each one (R3).** Its private literal then stands once in the base.

**CA24K's `classes` isn't used (R1).** It gives the number of classes that a selection shows, and here the names themselves and their signs are needed.
