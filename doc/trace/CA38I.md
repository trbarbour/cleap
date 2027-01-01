# Step CA38I: a restart between pages (1 January)

Source: `doc/TASK-AGDA-CA38.md` (PR 1701), CA38I. Report `doc/reports/REPORT-CA38I.md`. Base `ee6f58ca95016c5ff6ebb078d4919f7ee78657e3`. New files only, under `agda/clients/CA38I/`, `agda/test/refused/CA38I/` and `agda/ca38i/`, and the step's own `agda/caf3/inventory/CA38I.tsv`. `Saved`, CA36I, CA36J, CA37I, CA37J, CA37T, the guide, the pins, `check.sh` and CI are unchanged. Nothing comes from an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| CA37T's theorem for any prefix of complete pages of one command | `Through.cut-short`, `Between.interrupted`, `right`, `one-search` | `Controls.three-lines`; parts 1 and 2 of `run.py` |
| The shorter history | `Through.shorter`, `Between.after-part` | `its-text`; `TextOfTheWhole` refused |
| The cumulative transition number | `interrupted`, `one-search` | `one-line`, `its-text`; part 1 |
| Every boundary | The theorem has any split of the lines | Part 1, after each character |
| A page without rows | No premise excludes it | `three-lines`; 399 boundaries in part 1 |
| An interrupted first page | `stopped` with no page seen | `one-line`; 252 boundaries in part 1 |
| An old but valid text of the same search | `Belongs.of-this-search`, for any number | `older`, `later-one`; part 1 |
| A mistyped number isn't safe | `Controls.not-safe` | `WrongNumber` refused; part 3 |
| Surviving evidence stated | `Resume.Survivor`, `Belongs`; section 2 of the report | `AnotherLayout` refused |
| The fixed row display rule kept | No layout is added, and nothing is adopted | |

## Audit of the roots

`Through`, `Resume` and `Between` are verified core. `Desk` and `Controls` are executable support, since `Saved.Driver` reaches `Agda.Builtin.Strict`. All have the options `--safe --cubical-compatible`. `ca38i/Main.agda` is a driver with one postulate, for input and output, and `run.py` checks that no proof of this step is compiled into it. The files under `test/refused/CA38I/` must fail, and no root imports them. `Controls` has the closed computations, and only refused files import it.

## Decisions, and what was rejected

**An interrupted command is explained as another command, and not as a new kind of state.** So CA37T's theorem is used as it is. A new invariant for states in the middle of a command would have repeated its proof.

**The prefix is a prefix of lines, and not of pages.** Calls show lines too, and a stop between a call and a page is the "interrupted first page".

**A restart without a text.** CA37T makes the text of a number again, and takes only the layout from the text it is given. Saying the layout is then enough. A text stays the better evidence: it also notices another query.

**The theorem is about all lines on the screen,** and not about the state only. So the number that the user reads is the one in the theorem.

## Left open

Nothing for Tim. CA38J has to close the step from characters to lines.
