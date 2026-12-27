# Step CA28I: pages that may be vetoed after inspection (27 December)

Source: the brief CA28I in `doc/TASK-AGDA-CA28.md` (#1037), over CA26H (#984). Base `7d2ed620e4f2d8f172b2ced959d7d703ca1903de`. Report `doc/reports/REPORT-CA28I.md`. New files only: `agda/clients/CA28I/`, `agda/test/refused/CA28I/`, `agda/ca28i/`, `agda/caf3/inventory/CA28I.tsv`, the report and this file.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. Pages may be vetoed after inspection, by a private Boolean admission function | `Veto.Admission`, `tried`, `handle` | `run.py check`, part 1 |
| R2. The checkpoint from before the page is kept on a veto | `Veto.tried` | `Right.veto-keeps`; `AnswerLost` refused |
| R3. The new transitions that were attempted are deducted | `Veto.tried` | `Right.attempted-is`, `sent-or-lost`; `PaidBack` refused; `run.py check`, part 4 |
| R4. A global bound on the work | `Veto.see` | `Right.never-more`, `both-accounts`, `few-vetoes` |
| R5. Exact resume after any sequence of vetoes | | `Right.resumed`, `same-text`, `one-search`, `as-if-none`; `FreeVeto` refused; `run.py check`, parts 2 and 3 |
| R6. A veto after a yield, exact quota, nothing left, a vetoed last page | | `Controls.after-a-yield`, `exact-quota`, `one-more`, `one-less`, `none-left`, `final-page`, `final-again` |
| R7. The same as CA26H without a veto | | `Right.always` |
| R8. No wire format, and no pending interface of Saved | Only landed modules are imported | The imports of `Veto` |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA28I/{Veto,Compared,Right,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA28I/Program` | Executable support | `--safe --cubical-compatible` | Characters and strings, and those of `CA26H.Program` |
| `ca28i/Main` | Driver | `--cubical-compatible` | Input and output, its only postulate |
| `test/refused/CA28I/*` | Refused, outside both | The core's | None |

`Veto` imports no proof. `run.py` uses the coin searches and the second implementation of the text through `ca26h/run.py`. CA27I, which rolls back a page that has no room, isn't in main. Nothing here uses it.

## Manual checks

`python3 agda/ca28i/run.py check` and `measure`, by hand in the shell of `agda/toolchain.nix`. `agda/ca28i/recorded/` has the measurements. No time is a threshold. One check compares the live data with that of CA26H's opening.

## Decisions, and what was rejected

**The old search is kept while a page is judged (R2).** Keeping only its number and replaying after a veto needs no memory. But it spends the credit for replays, and with too little credit the search would be lost by a veto.

**The caller is told nothing but `vetoed` (R1).** The work is on the line's charge. A caller that wants to know more lets the page pass.

**The caller is a function of all that it was told (R4, R5).** So the theorems cover callers that adapt their quotas or admission after a veto.

**Work and moves aren't judged (R1).** They show no answers. One clause for each event keeps the old session out of a replay.

**`resumed` is stated against CA24O's opening on the admitted events,** and not against CA26H's with a smaller allowance. The quotas that were left are part of the history, so no second allowance has to be guessed.

## Left open

Vetoes that cost nothing aren't bounded in number. Nothing here is proposed for a public interface.
