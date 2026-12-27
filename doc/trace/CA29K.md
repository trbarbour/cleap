# Step CA29K: a room for a desk of saved searches (27 December)

Source: the brief CA29K in `doc/TASK-AGDA-CA29.md` (#1148) and the reviews of CA27Q and CA28R in `doc/REVIEW-AGDA-CA28.md`, over CA27Q (#1077), CA28R (#1102) and CA27I (#1024). Base `b19ded70933e805712f383c5b68402905aaaf960`. Report `doc/reports/REPORT-CA29K.md`. New files only: `agda/clients/CA29K/`, `agda/test/refused/CA29K/`, `agda/ca29k/`, `agda/caf3/inventory/CA29K.tsv`, the report and this file.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. CA27Q's desk and CA28R's accounting of output together | `Room.serve-one`, over `CA27Q.Shared` as it is | `Right.took`, `sent-if-fits`, `agrees`; `run.py check`, parts 1 and 2 |
| R2. Room for the last frame of every open search, also with a wrong number | `Room.for-one`, `owed` | `Right.last-frames`, `within-room`; `Controls.competing`, `overrun`; `FirstCome` refused |
| R3. The text grows with its number | `Room.taken` looks at the table after the command | `Controls.grows`, `grows-short`; `GrowsPast` refused |
| R4. A global bound on symbols | `Room.serve` | `Right.limits`; `run.py check`, part 1 |
| R5. Replays and new work are conserved | `Room.settle`, `charged` | `Right.balances`, `limits`; `run.py check`, part 5 |
| R6. A withheld page stays charged | `Room.charged` | `Right.number-goes-on`, `balances`; `Controls.tries`; `PaidBack` refused |
| R7. Recovery at the cap for every search that was admitted | `Room.closing` | `Right.recovered`, `last-frames`; `run.py check`, part 3 |
| R8. An opening too small even for a refusal | `Room.start` | `Right.limits`; `Controls.small-rooms` |
| R9. Two competing slots, and a move as the last command | | `Controls.competing`, `competing-short`, `final-move`, `final-move-short` |
| R10. The work at the cap is bounded | Replays are reserved (CA26Q), and the room is owed | `Right.cap-bounded`; `run.py check`, part 5 |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA29K/{Room,Frames,Compared,Right,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA29K/Program` | Executable support | `--safe --cubical-compatible` | Characters and strings, and those of `CA27Q.Program` |
| `ca29k/Main` | Driver | `--cubical-compatible` | Input and output, its only postulate |
| `test/refused/CA29K/*` | Refused, outside both | The core's | None |

`Room` imports no proof. Everything used is in the base. The model in `run.py` is a new one. It is compared with the model of `ca27q/run.py` where there is much room, and uses `ca25i/run.py` for the searches and for a part of the callers.

## Manual checks

`python3 agda/ca29k/run.py check` and `measure`, by hand in the shell of `agda/toolchain.nix`. `agda/ca29k/recorded/` has the measurements. No time is a threshold. One check bounds live data, 10 MB, or 150 MB while a page of 50,000 is made.

## Decisions, and what was rejected

**What is owed is computed from the table, not stored (R2, R3).** So there is no second number that could be wrong, as with CA26Q's reservations. It costs the writing of each open search's text twice for a command. A stored sum would be faster with many slots, and needs a proof that it stays the sum.

**The larger of both last frames is kept (R2).** Which of them comes isn't known before the replay. With the frames here it is always the text. The proofs are for every way of writing, so they can't use that.

**A page or an opening that is withheld is undone, and nothing else (R6).** An opening has to be, since its last frame may not fit. A replay or a move can't owe more than before, and to undo a replay would keep the session from before it during the whole walk. To undo a closing or an asked text has no use.

**The input that an opening read stays charged,** also if it is withheld. The text was looked at.

**When no notice fits, the last frames come at once (R7),** and not only at the end of the commands. Every further command would need a notice, and none fits.

**A caller that says it is done gets no last frames,** as at CA27Q's desk.

**One notice without a reason,** as in CA28R. A command only has to leave room for these two symbols, whatever it is.

## Left open

The desk isn't offered in Saved. Nothing is promised about fairness between searches, for commands, new work or room. Only the last frame is each search's own.
