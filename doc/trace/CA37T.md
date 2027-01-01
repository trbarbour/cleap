# Step CA37T: one owner through changing releases and restarts (1 January)

Source: `doc/TASK-AGDA-CA37.md` (PR 1637), CA37T. Report `doc/reports/REPORT-CA37T.md`. Base `464081702d59badc3065e2cc0e5b19bd8c7f4da6`, which has CA37I and CA37J. New files only, under `agda/clients/CA37T/`, `agda/test/refused/CA37T/` and `agda/ca37t/`, and the step's own `agda/caf3/inventory/CA37T.tsv`. `Saved`, CA36I, CA36J, CA37I, CA37J, the guide, the pins, `check.sh` and CI are unchanged. Nothing comes from an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The layout migration joined with the local owner | `Owner.Release`, `perform`, with CA37I's `hand-over` and CA37J's state | Part 1 of `run.py` |
| One reading across successful stops | `fine`, `one-reading` | `Controls.the-log`; part 1 |
| Unchanged state on failed migration | `failed-as-is` | `rolled-back`, `brought-along`; `BareToStrict` refused; 2,299 cases in part 1 |
| A stale but valid text | `if-latest`; `restarted` for any text of the search | `rolled-back`, `older-is`; part 1 |
| Rollback to a different renderer | `by-old`, `same-layout-after` | `rolled-back`; `OldReleaseReadsNew` refused; part 1 |
| Recovery without duplicated rows | `restart`, `restarted` | `goes-on`; `AnotherQuery` refused; parts 1 and 2 |
| Separate processes | `Desk` begins with a text and a number | Parts 1 to 3 |
| What a restart can't notice | Section 4 of the report | `wrong-number`, `another-layout`; part 3 |

## Audit of the roots

`Owner` and `OwnerRight` are verified core. `Desk` and `Controls` are executable support, since `Saved.Driver` reaches `Agda.Builtin.Strict`. All have the options `--safe --cubical-compatible`. `ca37t/Main.agda` is a driver with one postulate, for input and output. The files under `test/refused/CA37T/` must fail, and no root imports them. `Controls` has the closed computations, and only refused files import it.

## Decisions, and what was rejected

**A restart takes the number from the screen.** Going on from the last text seen repeats a page whose text was lost. Storing the text before the page is shown would leave out a page that nobody saw. The number stands in the same line as the end of the page, so it is right in both cases.

**The text is made again, and not searched for.** A text is a function of query, program, first limit and number. So an application doesn't have to keep more than one.

**The release belongs to the command, and not to the state.** Then a failed release changes nothing by its type, and the next one can be any other.

**The old release is a case of its own.** It knows no envelope, so a policy can't describe it. It gets its text only from `hand-over`.

**No check digits for the number.** They would change what the landed client prints. An application reads the number from the page it stored.

## Left open

Nothing for Tim. The row label stays a study ("Later, keep the rule", 31 December).
