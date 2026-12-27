# Step CA28R: output room and ordinary work together (27 December)

Source: the brief CA28R in `doc/TASK-AGDA-CA28.md` (#1037), over CA27I (#1024), CA26H (#984) and `Saved.Funded` (#1026). Base `7d2ed620e4f2d8f172b2ced959d7d703ca1903de`. Report `doc/reports/REPORT-CA28R.md`. New files only: `agda/clients/CA28R/`, `agda/test/refused/CA28R/`, `agda/ca28r/`, `agda/caf3/inventory/CA28R.tsv`, the report and this file.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. Room and ordinary work over the offered funded API | `Session.open-session`, `handle` | `Right.recovered`, `agrees`, `judged-first`; `run.py check`, parts 1 and 2 |
| R2. A withheld page preserves delivery | `Session.settle` | `Right.held-page`, `one-search`, `position-told`; `PassedBy` refused; `run.py check`, part 3 |
| R3. It consumes the work that was attempted | `Session.settle` | `Right.held-page`, `tried-is`, `both-accounts`; `PaidBack` and `FreeTry` refused; `run.py check`, part 5 |
| R4. The size of the text to store changes | CA27I's reserved room | `Right.within-room`; `Controls.digit`, `digit-short` |
| R5. A declined move | `Session.named` | `Controls.declined-move`, `declined-short` |
| R6. Refusals are framed, and count | `Frames.closing`, `Session.Whole` | `Right.all-within`; `Controls.refusals`; `run.py check`, part 4 |
| R7. Repeated tries | `Session.settle` | `Right.few-tries`, `few-notices`, `after-tries`; `Controls.repeated`; `run.py check`, part 5 |
| R8. Peak live data, small and large pages | | `agda/ca28r/recorded/`; `run.py check`, `memory` |
| R9. The shared desk stays apart | One search in `Session` | The imports of `Session` |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA28R/{Session,Frames,Compared,Right,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA28R/Program` | Executable support | `--safe --cubical-compatible` | Characters and strings, and those of `CA27I.Program` |
| `ca28r/Main` | Driver | `--cubical-compatible` | Input and output, its only postulate |
| `test/refused/CA28R/*` | Refused, outside both | The core's | None |

`Session` imports no proof. `run.py` uses the model of `ca27i/run.py` for the search, the credit and the way replies are written, and adds the allowance and the frames of refusals. CA28I, pages that a caller may veto, isn't in main. Nothing here uses it.

## Manual checks

`python3 agda/ca28r/run.py check` and `measure`, by hand in the shell of `agda/toolchain.nix`. `agda/ca28r/recorded/` has the measurements. No time is a threshold. Two checks compare live data: a replay with `Saved.Funded`'s, and 60 withheld pages with one.

## Decisions, and what was rejected

**The state is CA27I's with a number beside it (R1).** So each event can be compared with one of CA27I's, and its theorems hold for it. CA26H's state has the same number beside a search without a room, and would have needed the proofs about the room again.

**A withheld page is charged in full (R3).** To charge nothing leaves work without a bound (`Compared.refunding`). To keep the answers for the next try would need no work twice, but memory for as long as the caller waits, and it would be a second place where answers are.

**One notice for all replies (R2, R7).** A notice with the reason or the work in it is longer, and that room would have to be kept for each event. The people who read `see` are told both charges.

**`out-of-pages` is a page with another status (R6),** and not a reply of another form. So the allowance never changes whether a page fits.

**Work and moves are charged no new transitions by their clause (R1),** without looking at the reply. A number computed from the old search could keep that search during a replay.

## Left open

A session with all three numbers isn't offered beside `Saved.Funded`, and the desk with shared numbers has no limit on its output.
