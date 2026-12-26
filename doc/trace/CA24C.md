# Step CA24C: two sessions compared across the stores (26 December)

Source: the brief CA24C in `doc/TASK-AGDA-CA24.md` (PR 866). Base `01be3ec847ba15075c2f918e327ed5881e20bc81`. Report `doc/reports/REPORT-CA24C.md`. New files only: `agda/clients/CA24C/`, `agda/test/refused/CA24C/`, `agda/ca24c/roots.txt`, `agda/caf3/inventory/CA24C.tsv`, the report and this page. It imports landed modules only.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. CA23C's bounded observations, for either store | `Observed.notes`, `replies-in`, `watched-in`, by the store's own requests | `Exact.notes-alike`, `replies-alike`, `watched-alike` |
| R2. Sessions from independent histories, trees and stores | `no-difference`, `told-apart`, for any two sessions | The proofs; `same-place`, `same-number` for one search |
| R3. A finite distinguishing schedule, where answers can be compared | `search-difference`, `First-difference.one-page` | Its type; `Controls.least-budget` |
| R4. The least distinguishing budget | `First-difference.none-with-less`, for every caller | The proof; `Controls.other-answer`, `silent-steps` |
| R5. Idle requests, the end at zero, silent steps, equal answers with other origins | `Controls` | By computing; `ValuesOnly` refused |
| R6. Precisely which store invariant is needed | `Twins.listed`: none beyond what each trie has | The proof; `Controls.lost-decision`; `LostDecision` refused |
| R7. The deciding reader's budget, apart from the number of pages | `watched-in` takes a budget of transitions and any `Plan` | `Controls.looking-on`; `one-page` with `none-with-less` |
| R8. A faulty schedule is detected | `Controls.stops-early` | `WholePage` refused |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA24C/{Observed,Twins,Exact,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `test/refused/CA24C/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**A session of the list beside each session (R2, R6).** The brief allows reachable sessions only, whose histories give CA11J's `Alike`. Writing the decisions of a trie as a list takes 80 lines, and removes the restriction.

**The store's own requests (R1).** The notes could be defined by the machine's steps. Made with requests, they are what a caller can really have.

**One page (R3, R7).** Up to the least budget b the notes agree but for the last entry. That entry shows in the page for b answers within b transitions: as a longer list, another last answer, or the status.

**The cost again by hand.** CA20K's lemma that both stores count alike for one request is private, and its public form speaks of whole histories. `rest-alike` proves it for one request, by CA17D's simulation.

## Left open

Nothing.
