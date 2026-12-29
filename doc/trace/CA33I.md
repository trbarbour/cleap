# Step CA33I: one saved plan with several places (29 December)

Source: `doc/TASK-AGDA-CA33.md`, CA33I (PR 1378). Report `doc/reports/REPORT-CA33I.md`. Starting commit `5a3df3da925f27308e7ec899c02aec2e32423e3e`. New files only, under `agda/clients/CA33I/`, `agda/test/refused/CA33I/` and `agda/ca33i/`, and `agda/caf3/inventory/CA33I.tsv`. The step imports landed modules only. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. One private plan and run header with several of CA32T's places | `Together.Header`, `Spot`, `format`; `text-of-rows` | `by-hand`; engine `b` against the account's writer |
| R2. Restore each in another process, the selected row and then its suffix | `opened` | `rows-come-back`; `by-number`; engine `m` in a new process |
| R3. The same as independent full texts, for one interpretation, fuel and list of decisions | `opened` beside CA32I's `restore` | `together-as-alone`; engines `m` and `i` |
| R4. Refuse a header that isn't the expected one | `compared` | `another-version`, `another-plan`, `together-as-alone`; `other-headers`; `OtherHeader` refused |
| R5. Refuse truncated counts and extra data | `Whole.alone`, `if-written` | `cut-off`, `continued`; `counts`; `CountTooSmall` refused |
| R6. A different reachable place is not a syntax error | `Unfit` apart from `Maybe` for each place | `reachable`; `one-missing`, `another-place`; `MissingIsNoFault`, `NoSuchReason` refused |
| R7. Bytes, parsing and time to the first row, against single texts and selecting again | `Program`, engines `b`, `a`, `m`, `f`, `i`, `p` | `recorded.txt`, `times.txt` |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA33I/{Whole,Together,Right,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA33I/Program` | Executable support | `--safe --cubical-compatible` | Characters, strings |
| `ca33i/Main` | Isolated driver | `--cubical-compatible`, one postulate for input and output | IO |
| `test/refused/CA33I/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**Whole texts were compared first (R1).** The brief asks for this before a format is proposed. 64 single texts of a plan with 32 blocks have 22 times the symbols of the shared one, so a format is worth having.

**A version of its own (R1, R4).** With CA32I's number 1, a text could be one of both kinds by chance. With 2 neither reader takes the other's text, and that is proved.

**Missing places are no reason to refuse a text (R6).** One list with a refusal in each position, as single texts give it, would repeat what is wrong with the header for each place, and would say nothing at all for a text without a place.

**The proof about reading is made once for any format (R5).** `Whole` is CA32I's argument with the format as a parameter. CA32I's own file has it for one type, and landed files stay as they are.

**A number without a row leaves no place (R1).** The process that writes knows it has no row. A mark for it in the text would have to be told from a place that the other process doesn't find.

**The whole text is checked before the first row (R5, R7).** A reader that gives the first place early would accept a text whose end is damaged. Its cost for one row is in the report.
