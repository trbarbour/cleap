# Step CA27Q: reserved replays, a shared allowance for new work, and the texts at the cap (27 December)

Source: the brief CA27Q in `doc/TASK-AGDA-CA27.md` (#1016), after CA26H (#984) and CA26Q (#1014), and the notes on CA26Q in `doc/REVIEW-AGDA-CA26.md`. Base `73dbf3ae2cf5d35c39f2c5f4be0ad9861edc186f`. Report `doc/reports/REPORT-CA27Q.md`. New files only: `agda/clients/CA27Q/`, `agda/test/refused/CA27Q/`, `agda/ca27q/`, `agda/caf3/inventory/CA27Q.tsv`, the report and this file.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. Reserved replays together with a shared allowance for new work | `Shared.page-for`, `settle`, around `CA26Q.Desk` | `Right.one-desk`, `quotas-cover`; `run.py check`, part 1 |
| R2. Both balances | `Shared.settle`, `pass` | `Right.balances`, `limits`; `run.py check`, part 4 |
| R3. The final checkpoint can be had at the command cap | `Shared.at-the-cap`, `closing` | `Right.at-cap`, `cap-right`, `text-again`; `NoReservation` and `EndNotTold` refused; `run.py check`, part 2 |
| R4. Competing slots, invalid overrun, an exhausted allowance at exact quota, a declined move, a replay by the last command | | `Controls.competing`, `overrun`, `overrun-before`, `exact`, `exact-end`, `declined-move`, `last-replay`, `after-page` |
| R5. Exactly when progress is promised | | `Right.will-decide`, `kept-for-it`, `progress`, `progress-needs`, `cap-right`; `PromisedPages` refused; section 3 of the report |
| R6. Commands, slots, input and page work are bounded together | `Shared.serve` | `Right.limits` |
| R7. The text format and partial R4 stay | Nothing of Saved is changed | `Right.pages-right`, `text-again` |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA27Q/{Shared,Right,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA27Q/Program` | Executable support | `--safe --cubical-compatible` | Characters and strings, and those of `CA26Q.Program` |
| `ca27q/Main` | Driver | `--cubical-compatible` | Input and output, its only postulate |
| `test/refused/CA27Q/*` | Refused, outside both | The core's | None |

`Shared` imports no proof. `run.py` uses the callers and the second implementation of the text through `ca26q/run.py`.

## Manual checks

`python3 agda/ca27q/run.py check` and `measure`, by hand in the shell of `agda/toolchain.nix`. `agda/ca27q/recorded/` has the measurements. No time is a threshold. One check compares the live data with that of CA26Q's desk.

## Decisions, and what was rejected

**The cap settles every open search (R3).** The other ways that were weighed:

- *Keep the last command for a text.* The caller would have to count. With several searches one command isn't enough, and a replay that isn't finished has no text.
- *Give the text of a replaying search without the replay.* After a move that is right, but after an opening the number may be wrong, and nobody has seen it yet. The text would claim more than is known.
- *Send a text with every page.* It costs output on each line, and still leaves out openings and moves.

What the cap replays was set aside for just that, so the credit covers it without a new number.

**A caller that is done isn't settled (R3).** It can ask for its texts, and gets them either way: by a command, or because there is none left.

**The desk of CA26Q is used, not copied (R1, R2).** So its theorems hold for the credit, the input and the slots, and only the allowance is new.

**The allowance isn't reserved (R5).** A replay's need is known, and a page's isn't. Its quota would be set aside also for pages that end early. An allowance for each search is CA26H.

**Policies.** The proofs are for the reservation. Sharing stays as a control that shows why the cap needs it.

**The number before a page is matched on.** If it waited, it would hold the table and the old session during the page: 113 MB instead of 0.5.

## Left open

The size of the output isn't bounded (CA27I, for one opening). Nothing here is proposed for a public interface.
