# Step CA24E: the start of the fee enumerator (26 December)

Source: `doc/TASK-AGDA-CA24.md`, CA24E (PR 866), and Tim's request of 26 December, 14:48 UTC. Starting commit `01be3ec847ba15075c2f918e327ed5881e20bc81`. Report `doc/reports/REPORT-CA24E.md`. New files only, under `agda/clients/CA24E/`, `agda/test/refused/CA24E/` and `agda/ca24e/`, with their lines in `agda/caf3/inventory/CA24E.tsv`. Shared modules, earlier studies, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The two-adjustment argument, against `CA23M.Direct` | `Bound.paid-two-below`, on its own `paid-for` and `most` | Agda, for all inputs |
| A private equivalent that returns the number of tests | `Counted.paymentsᶜ` | Agda |
| Erasure | `Counted.erased` | The same |
| At most three tests | `Bound.at-most-three` | The same |
| Tightness on 121, 120, 60, 100 | `Controls.tight`, `two-wrong`; refused `TwoTests` | `refl`; Agda's error |
| Target zero, a cut-off difference, no twos | `Controls.nothing-owed`, `cut-off` | `refl` |
| The final rejection for too many ones | `Controls.too-many-ones`; `Counted.steps-bound`; refused `FreeRejection` | `refl`; Agda; Agda's error |
| Operations apart from bit cost | Report, section 2 | By argument |
| A negative control with a passing neighbour | `Controls.from-the-top`, `same-list`, `top-wrong` | Agda |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA24E/{Counted,Bound,Controls}` | Verified core | None |
| `test/refused/CA24E/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**Tests and steps are counted apart.** The bound of three is about the start only. One number for both would mix it with the length of the list.

**The bound doesn't use the order theorem of CA23M.** It needs only `paid-for` and the three bounds of the start.

## Left open

The same bound for other weights. CA13D's interval for a coin worth 2 or more has three attempts by construction, for the same reason.
