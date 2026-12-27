# Step CA26K: the minimum state for more fuel (26 December)

Source: `doc/TASK-AGDA-CA26.md`, CA26K (PR 975), and Tim's request of 26 December, 22:43 UTC. Starting commit `aa683e364f5bcb4fb99c9f21cb377e7c0590e88b`. Report `doc/reports/REPORT-CA26K.md`. New files only, under `agda/clients/CA26K/`, `agda/test/refused/CA26K/` and `agda/ca26k/`, with their lines in `agda/caf3/inventory/CA26K.tsv`. Shared modules, earlier studies, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| CA24G's generated change | `Remember.found`, CA11H's `result tied`, through `CA24G.Change.change-answers` | Agda, for all inputs |
| Two states of one query with equal counts and different replies to one grant | `Controls.none-yet`, `one-more`; for every rule `number-and-grant`; refused `SameGrant` | Agda, `refl`; Agda's error |
| Sufficiency of the count with an absolute limit | `Remember.count-enough` | Agda, for all inputs |
| An invariant that covers exactly the delivered prefix | `Remember.Received`, `read-all`, `received-later` | The same |
| A status-only change | `Controls.status-only`, `status-too` | `refl` |
| A partially read prefix | `Remember.read-part`; `Controls.partly`, `rest`, `fuel-alone` | Agda; `refl` |
| The minimum state for a delta | `Remember.any-memory`, `grant-memory`, `fuel-enough` | Agda, for all inputs |
| What must be known to validate it | `Remember.valid`, `valid-right`, `valid-all`, `not-too-many`; `Controls.number-is-no-check`; refused `LostRow` | Agda; Agda's error |
| No CA25M import | The imports of both modules | The base doesn't contain it |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA26K/{Remember,Controls}` | Verified core | None |
| `test/refused/CA26K/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**"Minimum" is said of every memory.** A theorem about pairs of numbers would leave open whether a cleverer state does with less. `any-memory` and `grant-memory` take any type and any way to compute the reply.

**The fuel is needed up to `b + c` only.** Beyond that no reply changes, so "the fuel is needed" without this bound would be false.

**The reply is a specification.** It drops rows from the whole list, so that the theorems are about the state and not about an algorithm.

## Left open

Queries whose answers aren't a front. How few bits confirm a delivered prefix.
