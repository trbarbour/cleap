# Step CA36T: one meaning of the rows through many stops (30 December)

Source: `doc/TASK-AGDA-CA36.md` (PR 1571), CA36T, after CA36I and CA36J. Report `doc/reports/REPORT-CA36T.md`. Base `36afec8374f7b6b662b882248d63123eb1c74846`, which has both. New files only, under `agda/clients/CA36T/`, `agda/test/refused/CA36T/` and `agda/ca36t/`, and the step's own `agda/caf3/inventory/CA36T.tsv`. `Saved`, CA36I, CA36J, the guide, the pins, `check.sh` and CI are unchanged. Nothing comes from an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A fresh main with I and J | The base above | Both heads are its ancestors |
| The schema through many stops | `Histories.History`, a policy for each process | Part 1 of `run.py` |
| Accepted histories share one interpretation | `one-meaning` | `Controls.history`, `reads`; part 1 |
| A mismatch publishes no page | `no-page` | `in-the-middle`; `ChangedMiddle` refused; part 1 |
| A changed middle process | Any policy in `then-by`; `keeper-goes-on` | `another-middle`; three changed copies in part 1 |
| Resumption with the original display | `original-goes-on` | `original-again`, `ends`; part 1 |
| Legacy texts, as CA36I requires | `moved` | `from-before`; `WrongAnswer` refused; 156 cases in part 1 |
| A migration proposal separate from adoption | Section 6 of the report | New files only |

## Audit of the roots

`Histories` is verified core. `Controls` is executable support, since `Saved.Driver` reaches `Agda.Builtin.Strict`. Both have the options `--safe --cubical-compatible`. `ca36t/Main.agda` is a driver with one postulate, for input and output. The files under `test/refused/CA36T/` must fail, and no root imports them. `Controls` has the closed computations, and only refused files import it.

## Decisions, and what was rejected

**A step of a history asks for a layout in the answer and a text to store, and for nothing else.** CA36J's `Kept` also asks for the limit and the calls. `a-text-tells` derives them, so a user has less to check.

**`History` lists the layout that each process used.** With one layout as a parameter, `one-meaning` would say nothing: that they are all the same would be put in. Here it is proved.

**The reader has only the last text and the screen** (`read-with`). It gets no policy, so it can't know more than a user does.

**`moved` stands at the beginning only.** After it every text has an envelope. A second move isn't possible, because no program here gives a text without one.

**Changed programs are compiled from changed sources.** A setting of one program would have been quicker, but wouldn't show that a program that was really changed behaves in this way.

## Left open

Whether the layer is offered to applications: section 6 of the report, for Tim.
