# Step CA38T: going on from the transcript (1 January)

Source: `doc/TASK-AGDA-CA38.md` (PR 1701), CA38T. Report `doc/reports/REPORT-CA38T.md`. Base `689920221274b8282102c3add399abfbc0aca290`, which has CA38I and CA38J. New files only, under `agda/clients/CA38T/`, `agda/test/refused/CA38T/` and `agda/ca38t/`, and the step's own `agda/caf3/inventory/CA38T.tsv`. `Saved`, CA36I, CA37T, CA38I, CA38J, the guide, the pins, `check.sh` and CI are unchanged. Nothing comes from an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The last complete page from the actual transcript | `Recover.recover`, `Recorded.recovers`, `Displayed.as-displayed` | `Controls.a-stop`; `PartOfANumber` refused; part 1 of `run.py` |
| A single owner | `Recorded.History` has one command after the other | Parts 1 and 2 |
| Invoke the restart theorem | `History.stopped` has CA38I's `resume`; the proof uses `Between.part-is` and `mirrors-one` | `then-on`; parts 1 and 2 |
| Displayed rows across interrupted commands | `Recorded.its-rows`, `its-end` | Parts 1 and 2, against an account from the bounds |
| Which same-search premises must be supplied | `Checked.text-tells`, `another-search` | `other-query`, `of-one`, `of-another`, `no-such-finder`; part 4 |
| Which layout premises must be supplied | `Recorded.Begins`, `Checked.named-right` | `OtherLayout` refused; `other-layout`, `in-old`, `in-new`; part 4 |
| No shared persistence changes | New files only | The inventory gate |
| Smallest negative control and passing neighbour | `two-times` beside `in-old`; `changed-number` beside `other-digit` | `RepeatedPage` refused; part 3 |

## Audit of the roots

`Recover`, `Growing`, `Recorded` and `Checked` are verified core. `Desk`, `Displayed` and `Controls` are executable support, since `Saved.Driver` reaches `Agda.Builtin.Strict`. All have the options `--safe --cubical-compatible`. `ca38t/Main.agda` is a driver with one postulate, for input and output, and `run.py` checks that no proof is compiled into it. The files under `test/refused/CA38T/` must fail, and no root imports them. `Controls` has the closed computations, and only refused files import it.

## Decisions, and what was rejected

**Texts are evidence and not input.** `recover` could pass the last text to CA38I's `resume`. But the text that belongs to a query, a first limit, a layout and a number can be computed, so each text in the transcript is compared with it. Then a text confirms what the caller supplied, and the restart needs only the layout and the number.

**A number is compared with the rows, and not only with the number before it.** A page needs a transition for each row (`Growing.no-more-rows`). The test costs as little as "the number grew", and refuses more.

**A complete line that can't be read stops everything.** Going on with the lines before it would be right for a true transcript, but there is no such line in one (`recovers`). So the file was changed, and the user should see that.

**An own `History` and not CA38I's `Journey`.** If a later release begins a search and is stopped before its first line, `Journey` goes on in the old layout. Here the layout is that of the transcript, also while it is empty.

**The layout from the first text.** All texts of an accepted transcript name the same one.

**The program doesn't shorten the file.** It says by how much. To change a stored file is persistence, which this study leaves alone.

## Left open

Nothing for Tim. A text after each page, or a check number in a page line, would close the open end of section 4. Both change what is displayed, and by Tim's rule that stays as it is.
