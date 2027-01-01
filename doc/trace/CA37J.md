# Step CA37J: an owner that keeps the latest text (31 December)

Source: `doc/TASK-AGDA-CA37.md` (PR 1637), CA37J. Report `doc/reports/REPORT-CA37J.md`. Base `d9903a84b871aaf2d4d1d959928b16f54725d6b1`. New files only, under `agda/clients/CA37J/`, `agda/test/refused/CA37J/` and `agda/ca37j/`, and the step's own `agda/caf3/inventory/CA37J.tsv`. `Saved`, CA35I, CA36J, CA36T, the guide, the pins, `check.sh` and CI are unchanged. Nothing comes from an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| One local owner with the latest text and the calls | `Owner.Held`, `perform` | Part 1 of `run.py` |
| Its successful commands form a history of CA36J | `always-a-history` | `Controls.the-log`; part 1 |
| A refusal leaves the state usable | `refused-as-is`, `whole-screen` | `a-day`; 3,763 cases in part 1 |
| A page with no rows, a call that returns no page | No premise in `fine` excludes them | `a-day`; part 1 |
| Stale input | `older-refused` | `OlderText` refused; part 1 |
| The same number two times | `equal-is-latest` | `a-day`; parts 1 and 3 |
| Mistakes that a stateless reader can't detect | `twice`, `then-double`, `lost-between` | `one-reply`; `SeenTwice` refused; part 2 |
| State and replay cost, compared with keeping texts by hand | Sections 2 and 5 of the report; `number-in-text` | Part 4 |
| Crash recovery excluded | Section 6 of the report; the header of `Owner` | |

## Audit of the roots

`Owner`, `OwnerRight` and `ByHand` are verified core. `Desk` and `Controls` are executable support, since `Saved.Driver` reaches `Agda.Builtin.Strict`. All have the options `--safe --cubical-compatible`. `ca37j/Main.agda` is a driver with one postulate, for input and output, and imports no proof. The files under `test/refused/CA37J/` must fail, and no root imports them. `Controls` has the closed computations, and only refused files import it.

## Decisions, and what was rejected

**The theorem is about everything the user saw,** and not only about the replies that went on. Otherwise a user would still have to know which lines to leave out.

**The owner compares texts, and not numbers.** A number that didn't grow can be right, and a larger one can be the text of a page that nobody saw.

**A user may name the text, but doesn't have to.** Without it a command can't be wrong about the text. With it, a lost reply is noticed.

**The calls can be given.** Always taking as many as needed would be simpler, but a user couldn't limit the cost, and "too few" couldn't happen.

**`Done` is a data type and not a pair.** Agda takes a pair apart where it is used, and the compiled program would run the search again for each part.

**The owner replays.** It could keep the running search, about five times faster here. Then the state would be more than a text, and what is stored couldn't be compared with it. Left for a study of its own.

## Left open

Nothing for Tim.
