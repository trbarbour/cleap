# Step CA37S: a queue for each region, and limits that never get wider (1 January)

Source: `doc/TASK-AGDA-CA37.md`, CA37S (PR 1637), and Tim's request of 31 December, 20:19 UTC. Base `4a43aff6a16dac057b5784f3416a0d97ffea5d02`, which has CA37D, CA37H and CA37L. Report `doc/reports/REPORT-CA37S.md`. New files only, under `agda/clients/CA37S/`, `agda/test/refused/CA37S/` and `agda/ca37s/`, with their lines in `agda/caf3/inventory/CA37S.tsv`. Earlier steps, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Independent regional queues | `Queues.Queue`, `after-answer`; `Stay.elsewhere`, `renewed-right` | `only-the-one-asked`, `both-kept`; refused `KeptTooLong`; `recorded.txt`, queues made |
| Across a proved split | `Queues.regions-now`; `Fair.in-one-before`; CA36D's `exactly-once` | `before-the-split`, `at-the-split`, `none-of-the-whole`; refused `StillOne`; `run.py` counts splits between probes |
| Intersect every published interval with the previous one | `Client.look`; `Published.same-published`, `never-wider` | `after-both`; refused `LooksOnce`; `run.py`, `published_right` |
| Safety | `Published.published-around`; `Right.same-state` with CA37D's `no-repeat` | `run.py` checks the number of each union |
| Fairness under stated credit assumptions | `Fair.soon-served`, `its-turn-comes` | `run.py` checks whose turn it is |
| Agreement with fresh checks at the same ledger | `Right.always-well`, `same-state`; `Published.well-limits` | `run.py`: the lines of both clients are the same |
| Compare delayed work | CA37H's `Pace`; `Client.settled` | `its-pace`; `recorded.txt`, settled; `times.txt`, live data |
| Compare lost interim information | `run.py`, `compared` and `known` | `after-two`, `only-after-three`; `recorded.txt` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA37S/{Queues,Client,Stay,Right,Published,Fair,Controls}` | Verified core | None |
| `clients/CA37S/Program` | Executable support | Char, String, Strict |
| `ca37s/Main.agda` | Outside both classes: input and output | IO |
| `test/refused/CA37S/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**The queues say what a fresh reading says, and no more.** So the client's state is CA37D's, and all its theorems hold without new proofs. Rejected: queues with a state of their own, such as a credit for each region. They would have to be joined with the ledger again, and after a split be divided.

**A queue is found again by its list of members.** After a split no list is the same, so the parts get new queues without a rule for splits. Rejected: a number for each region, which needs a rule for who keeps it.

**If a pair was known to be empty before it was asked, the regions are read again all the same.** That never happens in a run. But so the theorem about an answer needs no assumption about the ledger.

**The next question is looked for again if the client's two counters change.** They are part of what a question is worth, and only the client's own rounds change them. The limits are kept.

**What is published is beside the client, not in it.** If it were the client's own limits, the client could stop earlier than CA37D's, and the two would no longer do the same.

**Only who is in which queue is settled at a pace.** CA37H found that settling the limits too costs up to 26 times the time.

**The fairness proof keeps a second account** of what was paid since the region began to wait. Members take their payments along at a split, so no part has more than its whole had.

## Left open

- To carry CA35S's test of the whole ledger from look to look, as CA36S does with CA36H.
- To change a region's limits by the answer alone, without reading the region again.
