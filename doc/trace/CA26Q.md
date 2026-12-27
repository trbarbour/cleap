# Step CA26Q: one credit for many searches, with a reservation for each (26 December)

Source: the brief CA26Q in `doc/TASK-AGDA-CA26.md` (#975), after CA25I (#941), CA25J (#936) and CA25T (#957). Base `d4b040b4e08da41f331411834f5893cb8300a5ec`. Report `doc/reports/REPORT-CA26Q.md`. New files only: `agda/clients/CA26Q/`, `agda/test/refused/CA26Q/`, `agda/ca26q/`, `agda/caf3/inventory/CA26Q.tsv`, the report and this file.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. Bounded replay across openings, as in CA25I | `Desk.Desk`, `serve` | `Right.accounts`, `never-more`; `run.py check`, parts 1 and 4 |
| R2. CA25J's walk, which keeps no answer | `Desk.Serving.told-at` calls `CA25J.Frugal.safely` | `Right.as-alone`; `agda/ca26q/recorded/` |
| R3. Guarded moves, by the rule `while-able` | The same | `Right.as-alone`; `Controls.other-order`, `moves` |
| R4. Say whether an accepted move reserves credit | It does: `Desk.aside-for`, `funded`; report, section 2 | `Right.accounts` counts what is set aside |
| R5. One opening that spends another's credit | `Policy.sharing`, for comparison | `Controls.weaker` and `stronger`, all pairs of stores; `SharedPromise` refused; `run.py check`, part 2 |
| R6. The invariant of the reservation | | `Right.never-out`, `will-decide`, `untouched`, `kept-for-it` |
| R7. A bound on active slots | `Desk`, `no-slot` | `Right.never-more`; `Controls.slots`; `NameAgain` refused |
| R8. A separate bound on commands | `Desk.serve`, `out-of-commands` | `Right.few-lines`; `Controls.no-input` |
| R9. Texts judged as by Saved | `Desk.Serving.judged` | `Right.as-saved`; `run.py check`, part 1 |
| R10. Pages stay right | | `Right.pages-right` |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA26Q/{Desk,Right,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA26Q/Program` | Executable support | `--safe --cubical-compatible` | Characters and strings, and those of `CA25I.Program` |
| `ca26q/Main` | Driver | `--cubical-compatible` | Input and output, its only postulate |
| `test/refused/CA26Q/*` | Refused, outside both | The core's | None |

`Desk` imports no proof. `run.py` uses the commands and callers of `ca25i/run.py`, and through it the second implementation of the text.

## Manual checks

`python3 agda/ca26q/run.py check` and `measure`, by hand in the shell of `agda/toolchain.nix`. `agda/ca26q/recorded/` has the measurements. No threshold for time or memory is in any check.

## Decisions, and what was rejected

**Reserve, and refuse what can't be reserved (R4).** A guard over a shared credit is right only at its moment. It was built as well (`sharing`), as the weaker promise.

**The reservation is what is missing, and no second number (R4).** A stored amount could differ from the need, and an invariant would have to keep them together. The state of a search already says how many transitions are missing.

**An opening reserves too (R6).** Otherwise a text could be opened that never comes to its number, and `will-decide` would need a condition.

**CA25J's client unchanged (R2, R3).** It gets the free credit and its own part as its credit. So its theorems hold for one event at the desk, and the guard's rule needs no change.

**Names that aren't used again (R7).** The slots are used again. If names were places, as in CA25I, an old name could come to mean another search.

**No slot, no look at the text (R7, R9).** So an attempt without a slot costs no input.

**Every command counts (R8).** A bound that counts only useful ones would leave useless ones free.

**Matching instead of a waiting sum (R2).** `funded` and `leaving-with` match the state of the search. A sum that waits would keep its old session alive, as in CA25I's first version.

## Left open

Whether a public interface should have a desk, and which numbers fit. Nothing here proposes it.
