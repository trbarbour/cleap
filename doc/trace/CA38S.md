# Step CA38S: all evidence about one block, in CA37R's client (1 January)

Source: `doc/TASK-AGDA-CA38.md`, CA38S (PR 1701). Starting commit `f697371cd8ec08bffc8e7313ce6dae9a54e5ce0b`, which has CA38E and CA38F. Report `doc/reports/REPORT-CA38S.md`. New files only, under `agda/clients/CA38S/`, `agda/test/refused/CA38S/` and `agda/ca38s/`, with their lines in `agda/caf3/inventory/CA38S.tsv`. All older files are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The bounded evidence stream with the pivot theorem | `Client.certificates`, `Gather.gather` | `Right.gather-good`, `evidence-safe` |
| CA37R's lower limit | `Client.limits-with` | `Right.safe`, `within`, `more-evidence` |
| The same key can't contribute twice, even after resumption | `Gather.gather` keeps the place and the book | `Right.one-entry-each`, `in-two-turns`; `Gather.seen-again`; `TwiceOver` is refused |
| The 1,114, family 311 and fresh dense cases | `run.py` | `recorded.txt` |
| Net work against first hit and direct counting | `run.py`, `compared_ways`, `work`, `measured` | `recorded.txt`, `times.txt`, `raw.csv` |
| The option to keep tightening | A budget of 0 for certificates pays the fours; direct counting goes on from the limits | `Right.enough-ends`, `change-ends`; `Controls.later` |
| Smallest negative control and a passing neighbour | `test/refused/CA38S/` | Refusal check |
| Old files intact | | `gate.py inventory` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA38S/{Gather,Client,Right,Controls}` | Verified core | None |
| `clients/CA38S/Program` | Executable support | `Agda.Builtin.Char`, `Agda.Builtin.String` |
| `ca38s/Main` | Driver | `Agda.Builtin.IO` |
| `test/refused/CA38S/*` | Refused | None |

## Decisions, and what was rejected

**The book and the place are kept between turns, not the stream.** The stream is made from the state again, which doesn't change while evidence is gathered. So to go on is the same as never to have stopped, and a caller who loses the place gets the same total.

**The best pivot goes in when the limits are read.** To add to the old limit in each turn would count a five again. The type has no place for a running total.

**With an entry no four is paid.** This is CA37R's rule, so the two can be compared. With one certificate the results are equal.

**CA37R's modules are used, not copied.** `at-least-with`, `raised` and the direct count are the landed ones. Only the phases are new, since CA37R's keep one five.

## Left open

Nothing in the brief. Whether evidence and fours should take turns isn't studied.
