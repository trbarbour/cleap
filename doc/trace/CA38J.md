# Step CA38J: reading back what was displayed (1 January)

Source: `doc/TASK-AGDA-CA38.md` (PR 1701), CA38J. Report `doc/reports/REPORT-CA38J.md`. Base `ee6f58ca95016c5ff6ebb078d4919f7ee78657e3`. New files only, under `agda/clients/CA38J/`, `agda/test/refused/CA38J/` and `agda/ca38j/`, and the step's own `agda/caf3/inventory/CA38J.tsv`. `Saved`, CA36I, CA37T, the guide, the pins, `check.sh` and CI are unchanged. Nothing comes from an open branch, and nothing from CA38I.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A private parser of complete page lines, with number and status | `Lines.read-line`, `read-all` | `Controls.a-transcript`; part 1 of `run.py` |
| Round trip | `LinesRight.line-back`, `all-back` | Part 1 |
| Rejection of malformed complete lines | `only-printed`, `refused-else`, `all-accounted` | `refused-lines`; `LeadingZero` refused; part 2 |
| The actual printed grammar, or the precise string boundary | `Printed.said-is`, from `Printed.Strings` | `numbered`, `appended`, `listed`; `StringsByComputation` refused; part 4 |
| A final partial line without discarding earlier ones | `cut-anywhere`, `earlier-kept` | `cut-in-the-number`, `cut-at-the-end`; `WithoutItsEnd` refused |
| Truncation at every character | `cut-anywhere` | Part 1 |
| A repeated line | `all-back` | `two-times`; part 3 |
| A changed layout | `either-layout` | `in-new` |
| Another search of the same shape | `all-back` | Section 4 of the report |
| What syntactic validation can't establish | Section 4 of the report | Parts 2 and 3 |

## Audit of the roots

`Lines` and `LinesRight` are verified core. `Printed`, `Desk` and `Controls` are executable support, since `Saved.Driver` reaches `Agda.Builtin.Strict`. All have the options `--safe --cubical-compatible`. `ca38j/Main.agda` is a driver with one postulate, for input and output, and `run.py` checks that no proof of this step is compiled into it. The files under `test/refused/CA38J/` must fail, and no root imports them. `Controls` has the closed computations, and only refused files import it.

## Decisions, and what was rejected

**Guess, print and compare.** A strict grammar would need a proof for each way to be malformed. Here one comparison refuses them all, and the proof is a few lines.

**The facts about strings are a record, and no postulate.** Who uses `said-is` has to give them, so they are in its type.

**Character codes and no injectivity.** Agda's primitive for it is in a module that the audit doesn't list as trusted. A wider trust list isn't this study's to decide, and the codes say as much.

**All lines of the program and not only pages.** A transcript has texts and remarks between the pages. Skipping whatever isn't a page would hide a damaged page line.

**A malformed line stops the reader.** Going on after it would give a transcript with a hole.

## Left open

Nothing for Tim. CA38T can use the number that doesn't grow as a check against repeated lines.
