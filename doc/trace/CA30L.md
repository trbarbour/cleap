# Step CA30L: sums of what is owed, kept from command to command (27 December)

Source: the brief CA30L in `doc/TASK-AGDA-CA30.md` (#1203) and the review of CA29K in `doc/REVIEW-AGDA-CA29.md`, over CA29K (#1184), CA27Q (#1077) and CA26Q. Base `087b1f369ed54d39dcb70968ec6951830119a4de`. Report `doc/reports/REPORT-CA30L.md`. New files only: `agda/clients/CA30L/`, `agda/test/refused/CA30L/`, `agda/ca30l/`, `agda/caf3/inventory/CA30L.tsv`, the report and this file.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. The room owed for the last frames is kept incrementally | `Kept.before-it`, `after-it` | `Right.step-right`, `as-scanned`; `run.py check`, part 1 |
| R2. So are the replays set aside | the second number of `Kept.Sums` | the same |
| R3. Agreement with a full scan at every command | | `Right.books-right`; `run.py check`, part 1 |
| R4. Refused openings | `after-it`, by what the desk says | `Right.step-right`; `Controls.refused-texts` |
| R5. Rollback | `Kept.settle`, `as-before` | `Right.as-scanned`; `Controls.grows-short`, `withheld-opening`; `Unreturned` refused |
| R6. Final delivery | `Kept.delivering` | `Right.books-right`, `ends-at-zero`; `Controls.turns`, `room-ends` |
| R7. Growth by one symbol with exactly the old sum left | `Kept.judged` compares with the new sum | `Controls.grows`, `grows-short`; `Unnoticed`, `OldSum` refused |
| R8. The desk's behaviour is unchanged | | `Right.same-lines`; `run.py check`, part 1 |
| R9. Finding a slot is counted apart from the accounting | | `run.py check`, part 3 |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA30L/{Kept,Compared,Right,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA30L/Program` | Executable support | `--safe --cubical-compatible` | Characters and strings, and those of `CA29K.Program` |
| `ca30l/Main` | Driver | `--cubical-compatible` | Input and output, its only postulate |
| `test/refused/CA30L/*` | Refused, outside both | The core's | None |

`Kept` imports no proof. CA30M isn't used. `Right` uses `R.aside`, the sum that CA26Q's theorems are about, and no theorem of CA26Q, CA27Q or CA29K. The model in `run.py` takes what one command does from the model of `ca29k/run.py`, and computes the sums from all searches.

## Manual checks

`python3 agda/ca30l/run.py check` and `measure`, by hand in the shell of `agda/toolchain.nix`. `agda/ca30l/recorded/` has the measurements. No time is a threshold.

## Decisions, and what was rejected

**One rule for pages, replays and moves (R1).** A replay or a move doesn't change the room owed, so its part needn't be worked out. That would save two parts for each, and need one more theorem and one more case. The simple rule was kept.

**The part isn't stored with each search.** Then no part would be worked out before a command. But the table is CA26Q's, and there would be one more number for each search that could be wrong.

**The sums are subtracted from, not only added to.** Subtraction of natural numbers stops at zero, and would hide a mistake. `step-right` proves that the part taken out is always in the sum.

**A new desk type, and not a wrapper around CA29K's `serve-one` (R8).** That one scans in every command.

**Nothing at the end uses the sums.** The last frames are made from the table, as at CA29K's desk. `delivering` is there so that the sums can be compared with a scan down to zero, and the client's way `a` prints them.

## Left open

The desk isn't offered in Saved. A name is still found by going through the table.
