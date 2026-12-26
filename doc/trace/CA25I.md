# Step CA25I: one budget for all openings of saved searches (26 December)

Source: the brief CA25I in `doc/TASK-AGDA-CA25.md` (#927). Base `a5558f9c4fc1f028983c2952829f9404ea8a0f84`. Report `doc/reports/REPORT-CA25I.md`. New files only: `agda/clients/CA25I/`, `agda/test/refused/CA25I/`, `agda/ca25i/`, `agda/caf3/inventory/CA25I.tsv`, the report and this file.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. A private series of openings from Saved's header and CA23D | `Desk.serve-one`, over `Saved.Header.admit` and `CA23D.Limited.step` | Imports; neither is changed. No import of CA24O |
| R2. One credit across successful, abandoned and refused attempts | The credit is in the `Desk`, and `Held` has none | `Right.accounts`; `Controls.repeated-overrun`, `side-by-side` |
| R3. A bound on all replay, the same text opened again included | | `Right.never-more`, for every `Caller`; GHC's count in `run.py check`, part 3 |
| R4. The length of a text kept apart from the input of all | `limit` in the command, `input` in the desk; `too-long`, `out-of-input` | `Right.read-within`, `as-saved`; `Controls.two-limits`; `InputPerText` refused |
| R5. Repeated overrun | | `Controls.repeated-overrun` |
| R6. A syntactic refusal, then a number in range | | `Controls.refusals-first`; `Right.page-right` |
| R7. A session kept while another is opened | Places | `Right.others-kept`, `opening-keeps`, `sound-after`; `Controls.side-by-side` |
| R8. Detect a balance that is copied and spent twice | `Compared.serve-anew`, wrong on purpose | `CreditCopied` refused; `run.py check`, part 3 |
| R9. The hypothesis of one owner after the other is stated | `Caller` and `serve`; report, section 4 | `Controls.spent-twice` shows what happens without it |
| R10. No change to the format | | `Saved` is unchanged; the texts are those of `Saved.Header.save` |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA25I/{Desk,Compared,Right,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA25I/Program` | Executable support | `--safe --cubical-compatible` | Characters and strings, and those of `CA23D.Program` and `Saved.Program` |
| `ca25i/Main` | Driver | `--cubical-compatible` | Input and output, its only postulate |
| `test/refused/CA25I/*` | Refused, outside both | The core's | None |

`Desk` and `Compared` import no proof. `run.py` uses the second implementation of the text in `saved/run.py` and the counting of `ca23d/run.py`.

## Manual checks

`python3 agda/ca25i/run.py check` and `measure`, by hand in the shell of `agda/toolchain.nix`. `agda/ca25i/recorded/` has the measurements. No threshold for time or memory is in any check.

## Decisions, and what was rejected

**The balance lives in the desk (R2).** A credit in each session, taken from a common purse at the opening and given back at the end, was rejected: a caller who never closes would keep credit locked, and one who closes twice could get it back twice. Here a session borrows the whole balance for one event only.

**A caller gives commands and never holds the desk (R9).** Agda has no linear types, so a balance that a caller can hold can also be copied. A run-time stamp on each desk was rejected: a copy has the same stamp, so only something outside the program could tell.

**Any number of sessions side by side (R7).** One active session would have been enough for the bound, not for the test that the brief asks for.

**Symbols are charged for refused texts too (R4).** Otherwise a caller could have any number of bad texts read. A text that is too long is charged the symbols up to the limit, since the check stops there.

**The desk takes its table apart before a search works (added after the first measurement).** To look up and put back afterwards keeps the old session alive during the replay, 165 MB in place of 0.5 (report, section 6). `Right.finds` relates the two.

**No limit on the number of openings.** With no input left an opening reads at most one symbol, but it is still answered. The number of open sessions, and so the memory, isn't limited either. Report, section 7.

## Left open

Whether a public interface should have such a desk, and with what allowances. That is Tim's decision, and isn't proposed now.
