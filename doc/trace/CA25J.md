# Step CA25J: little memory and safe moves in one client (26 December)

Source: the brief CA25J in `doc/TASK-AGDA-CA25.md` (PR 927). Base `a5558f9c4fc1f028983c2952829f9404ea8a0f84`. Report `doc/reports/REPORT-CA25J.md`. New files only: `agda/clients/CA25J/`, `agda/test/refused/CA25J/`, `agda/ca25j/`, `agda/caf3/inventory/CA25J.tsv`, the report and this page. It imports landed modules only.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. CA24B's check and CA24A's move policy in one client | `Frugal.walk`, `frugal`, `safely` | `Right.forgotten`, `same-event` |
| R2. Agreement with the counted version after every event, with the credit left | `same-client`, `same-seen`, `same-charges` | The proofs; `run.py` part 1 |
| R3. Replies after a resumption | `one-search` | The proof; `Controls.exact-credit`, `second-move` |
| R4. Interrupted validation | `frugal` on a replay | `Controls.interrupted` |
| R5. Decline at one short, exact credit | CA24A's `declines while-able` | `Controls.one-short`, `exact-credit` |
| R6. Zero work | `granted` is zero | `Controls.nothing-to-do` |
| R7. An overrun by one is charged what was made | `Walked.ran-out` | `walk-is`; `Controls.overrun`, `its-neighbour`; `ChargedTheGrant` refused |
| R8. Peak and paused memory on both stores, wide frontier and long list of answers | `Program`, the driver's pauses | `agda/ca25j/recorded/`; `run.py` part 4 |
| R9. Attempts to switch can't refresh the credit | A move keeps the credit | `never-more`, `accounts`; `Wrong.refreshing` detected; `CreditBack` refused |
| R10. No answer is kept | The type `Walked`; the walks drop each | `AnswersKept` refused; `run.py` part 4 |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA25J/{Frugal,Right,Wrong,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA25J/Program` | Support | The same | It reads and prints text |
| `ca25j/Main` | Driver | `--cubical-compatible` | Four postulates, for input and output |
| `test/refused/CA25J/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**A walk that gives back the rest (R7).** CA24B's result has no room for a count. Three ways were weighed. To charge the grant is wrong. To count upwards beside the walk adds work and a second number that must be proved right. The rest of the grant is there anyway when the walk stops.

**Prove the walk equal to the request, not to CA24B's walk first (R2).** With the count, `stretch-is` is too weak to start from. `forgotten` then says that CA24B's walk is this one, so nothing was changed on the way.

**CA23D's events, client and outputs as they are (R1).** Then the statement is an equation between two functions of the same type, and CA24A's theorems carry over by substitution.

**`while-able`, and not only "ready" (R5).** CA24A shows that a move of a client that can't finish its replay takes nothing from it.

## Left open

See the report, sections 6 and 7.
