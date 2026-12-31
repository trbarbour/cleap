# Step CA37I: row layouts across releases, forward and back (31 December)

Source: `doc/TASK-AGDA-CA37.md` (PR 1637), CA37I. Report `doc/reports/REPORT-CA37I.md`. Base `d9903a84b871aaf2d4d1d959928b16f54725d6b1`. New files only, under `agda/clients/CA37I/`, `agda/test/refused/CA37I/` and `agda/ca37i/`, and the step's own `agda/caf3/inventory/CA37I.tsv`. `Saved`, CA35I, CA36I, CA36J, CA36T, the guide, the pins, `check.sh` and CI are unchanged. Nothing comes from an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| An adapter for one landed client, CA36I and CA36T unchanged | `Adapter`, for `CA35I.Program` | Parts 1 to 3 of `run.py` |
| Untagged, tagged and refusal policies across three versions | Release 1, `release-2`, `release-3`, `strict-2`, `strict-3` | `Controls`, part 4; the table |
| When a return to a legacy renderer preserves the display | `handed-right`, `back-and-on`, `one-reading` | `there-and-back-again`; part 1 |
| Stripping alone can be unsafe | `stripping`, `any-mixture` | `read-wrong`; `ReadMixed` refused; part 2 |
| Old texts of unknown layout | `strict-3` refuses them; `CA36I.EnvelopeRight.nothing-tells` | `Dishonest` refused; part 1 |
| A failed intermediate process | A step of `Life` needs a text to store | `strict-refuses`, `three-fails`; 1,446 cases in part 1 |
| Equal fields that hide a swap, and a later unequal pair | `right-before`, `right-after` | `hides`; part 2 |
| A compatibility table | Section 4 of the report | Part 3 prints it |
| A minimal adoption proposal, no shared edits | Section 6 of the report | New files only |

## Audit of the roots

`Handing`, `Releases` and `Mixing` are verified core. `Adapter` and `Controls` are executable support, since `Saved.Driver` reaches `Agda.Builtin.Strict`. All have the options `--safe --cubical-compatible`. `ca37i/Main.agda` is a driver with one postulate, for input and output. The files under `test/refused/CA37I/` must fail, and no root imports them. `Controls` has the closed computations, and only refused files import it.

## Decisions, and what was rejected

**A `Life` begins with a history of CA36T or with the landed client.** So all that CA36T proves is taken over, and only the steps of the landed client are new. A new description from the start would have repeated CA36T.

**The check is on the way back, and not in the landed client.** The landed client can't be changed any more once it is an old release. It refuses every envelope, so a text can only reach it through a step outside.

**`hand-over` compares layouts, not rows.** A finer check could look at the screen and let a text go if all rows so far look the same in both layouts. That would only put off the damage to the next row, as `2,2` and `4,1` show.

**The two conditions are equivalences.** "Can be wrong" would need only one example. With equivalences the control in `run.py` can compare each single case.

**`Handing` is a module of its own,** so that no proof is compiled into the program.

## Left open

Nothing for Tim. Tim has decided to keep the rule about rows for now.
