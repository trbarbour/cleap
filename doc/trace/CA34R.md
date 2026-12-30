# Step CA34R: no test on numbers narrows the interval for four blocks (29 December)

Source: `doc/TASK-AGDA-CA34.md`, CA34R (PR 1439), and Tim's request of 29 December, 18:35 UTC. Base `d6949955981e449561bedf41a63a8f6e466423f3`, with CA34E and CA34F. Report `doc/reports/REPORT-CA34R.md`. New files only, under `agda/clients/CA34R/`, `agda/test/refused/CA34R/` and `agda/ca34r/`, with their lines in `agda/caf3/inventory/CA34R.tsv`. CA33E, CA34E, CA34F, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The positive filter and the zero test on CA33E's interval | `Zero.left-over`, with CA34F's `candidates` | `inside`, `already-out` |
| Only proved restrictions | `Right.sound` | `run.py`; refused `AnySets` |
| Parity ambiguity is preserved | `Right.ends` | `parity`; refused `ZeroDropped` |
| Comparison with enumeration and the original 8,000 families | | `run.py`, section `blocks of CA33E` |
| Saved fourth solves, even if none | `Right.same-question`, `still-asked`: none | `run.py`: 66 and 66; refused `NotOne` |
| Overhead | Stated as a number of tests, not timed | Report, section 1 |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA34R/{Zero,Room,Ends,Right,Controls}` | Verified core | None |
| `test/refused/CA34R/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**A theorem in place of a timing.** The tests can't save a solve, so any time they take is a loss. Rejected: a client with the filter, whose only result would be how much slower it is.

**The test for 0 is proved to pass also when all four share something.** Otherwise a numerical test could rule out 0 and save a question. This is the new part of the step. Rejected: to leave the test out because CA34E's bound holds when nothing is shared, which says nothing about the other case.

**`Room` and `Ends` know no bits,** as CA34E's `Four`. Bits appear in `Right`, where CA34E's exclusive or is shown to be CA34F's sum.

**Some helpers about lists are written again,** since they are private in CA34E's `Four` and earlier studies stay as they are. Rejected: a change to CA34E.

## Left open

Families of five blocks. Whether blocks with the same ten numbers reach every power of 2 in the interval.
