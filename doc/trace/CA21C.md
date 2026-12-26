# Step CA21C: one number, counted by either store and replayed on either (26 December)

Source: the brief CA21C in `doc/TASK-AGDA-CA21.md`. Base `c48309a1e6ad5744a1ea54d5d133a3edde6903cf`. Report `doc/reports/REPORT-CA21C.md`. New files only: `agda/clients/CA21C/`, `agda/test/refused/CA21C/`, `agda/ca21c/roots.txt`, `agda/caf3/inventory/CA21C.tsv`, the report and this page. It imports landed modules only.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. CA20J's one number between either source and target store | `Either.either-way`, with the source's own count `spent-in` | All later replies, by answers and status |
| R2. The replay page corresponds to what was delivered | `same-page`, `replay-reply` | `Controls.no-answers-yet`, `seven-and-seven` |
| R3. Certified origins at equal absolute positions | `origins-replayed`, `origins-after`, `from-page` | `one-origin`, `two-origins`; `OtherPage` refused |
| R4. The exact compatibility condition | `Compatible.portable` with `alike` and `counted`; `Right` with `right-ports` and `ports-right` | `not-right`, `not-portable` |
| R5. T = 0, no answers yet, equal values across pages, exhaustion | `from-nothing`, `no-answers-yet`, `seven-and-seven`, `at-the-end` | By computing the session |
| R6. A changed charging policy | `rounds-free`, a smaller charge; CA17B's search, a larger one | `FreeRounds` and `OldNumber` refused |
| R7. No equality of session representations | `Reader` has the state as an abstract type; no statement here compares states of two readers | The types |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA21C/{Compatible,Either,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `test/refused/CA21C/*` | Refused, outside both | The core's | None |

`Compatible` rests on CA19J's `Runs`, CA20J's `Remaining` and `Checkpoint`, and CA20K's `Readers`. `Either` adds CA11J's store modules, CA19I's `Stores` and CA20K's `Stores`. `Controls` adds CA17D's `Machine` and CA20K's search with other costs. Through CA18A they depend on `CA18A.Hidden`, which reads two private names. This step adds no such reading.

## Decisions, and what was rejected

**The condition in two halves (R4).** One is about the target (the same replies from the beginning), and one about the source and its rule (the number brings the source itself back). So a new target and a new counting rule can be judged apart. A single condition on the pair would have to be proved again for each pair.

**A necessary condition, not only a sufficient one (R4).** CA20K says that a changed cost can invalidate a checkpoint. `counts-right` says which rules survive: the transitions spent, and after the end any number that is at least the whole search.

**The status is needed for the converse.** It comes from CA20J's `same-spent`. A client that reads only answers could do with less after the last answer.

**The central theorem from the planning round's probe.** `either-way` is the probe's statement. Here it is a case of `right-ports`.

**No counter that runs.** The brief asks for K's specification. CA21A studies the counter.

## Left open

Whether a search with another charge, such as CA17B's, always goes on rightly from its own number. `Controls.old-and-new` shows one case. An untrusted number is CA21D.
