# Step CA24A: decline a move that the credit doesn't cover (26 December)

Source: the brief CA24A in `doc/TASK-AGDA-CA24.md` and `doc/REVIEW-AGDA-CA23.md` (both in #866). Base `01be3ec847ba15075c2f918e327ed5881e20bc81`. Report `doc/reports/REPORT-CA24A.md`. New files only: `agda/clients/CA24A/`, `agda/test/refused/CA24A/`, `agda/ca24a/`, `agda/caf3/inventory/CA24A.tsv`, the report and this file.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. A private wrapper of CA23D | `Declining.guarded`, over `CA23D.Limited.step` | Imports; CA23D is unchanged |
| R2. A move is refused before a ready session is discarded, if the credit is below its present number | `Declining.declines` | `Right.when-declined`, `when-moved`; `SessionLost`, `StaleNumber` refused |
| R3. Conservation of the credit | | `Right.accounts`, `never-more` |
| R4. Equal to deleting the declined moves from the history | `Right.accepted` | `Right.as-accepted`, `seen-as`, `charged-as` |
| R5. The next page is unchanged after a declined move | | `Right.next-page`, `no-change` |
| R6. Both stores | | Theorems for every store; `Controls` for four pairs; `run.py` |
| R7. Exact credit, one short, same store again, a new page, the nine-step overrun | `Controls.exact-credit`, `one-short`, `same-store`, `new-page`, `overrun` | By `refl` |
| R8. Declined and invalid kept apart | Two constructors, `declined` and `passed no-such-number` | `DeclinedIsInvalid` refused; `Controls.overrun`, `its-neighbour` |
| R9. Actual replay transitions counted | | GHC's count in `run.py check`, part 3 |
| R10. The guard declines no more than it must (added) | | `Right.would-be-lost`, `comes-back` |
| R11. A client that can come to its number stays so (added) | The rule `while-able` | `Right.still-able`, `decides`; `Controls.second-move` |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA24A/{Declining,Compared,Right,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA24A/Program` | Executable support | `--safe --cubical-compatible` | Characters and strings, and those of `CA23D.Program` |
| `ca24a/Main` | Driver | `--cubical-compatible` | Input and output, its only postulate |
| `test/refused/CA24A/*` | Refused, outside both | The core's | None |

`Declining` and `Compared` import no proof. `run.py` uses the trees and the list of transitions of `ca23d/run.py`.

## Manual checks

`python3 agda/ca24a/run.py check` and `measure`, by hand in the shell of `agda/toolchain.nix`. `agda/ca24a/recorded/` has the measurements. No threshold for time or memory is in any check.

## Decisions, and what was rejected

**A guard around the client, not a new client (R1).** So R3 and R4 follow from CA23D's theorems on the accepted events, and no induction over the search is repeated.

**Two rules (R2, R11).** The brief's rule protects a ready session only. By it a second move during the replay can lose the client (`Controls.second-move`). `while-able` agrees with it on ready sessions and closes the gap. Both are kept, since the brief asks for the first.

**A replay that the credit doesn't cover may move.** Declining there too would protect nothing, and a caller might prefer to stop on another store.

**A move to the same store is treated as any other.** Making it free would need a client that knows that the two sessions are equal. It is of no use to a ready client.

**`declined` shows the number and the credit (R8).** The caller can then say how much is lacking.

## Left open

Whether the shared session should have a limit (Tim's decision, not proposed now). The same guard for the stored format is CA24O.
