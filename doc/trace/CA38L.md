# Step CA38L: the global verdict carried beside the queues (1 January)

Source: `doc/TASK-AGDA-CA38.md`, CA38L (PR 1701), and Tim's request of 1 January, 19:07 UTC. Base `ee6f58ca95016c5ff6ebb078d4919f7ee78657e3`. Report `doc/reports/REPORT-CA38L.md`. New files only, under `agda/clients/CA38L/`, `agda/test/refused/CA38L/` and `agda/ca38l/`, with their lines in `agda/caf3/inventory/CA38L.tsv`. All shared files are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| CA37S and CA36H together, in a private caller | `Client.Carrying` | `run.py`, `compared` |
| Agreement with a fresh global reading at the same ledger | `Right.Fresh-at` | `Right.fresh-after-each`, `Blocks.blocks-fresh` |
| And with a fresh regional one | `Right.Without`: everything that CA37S's client publishes | `Right.publishes-the-same`, `Blocks.reading` |
| An empty bridge | The test isn't told | `Controls.bridge`, `over-the-bridge`; `BridgeMissed` is refused |
| A changed next request | `carry` reads the ledger and the client's own limits only | `Right.another-request`; `Controls.another-question` |
| Published intersections stay | `seen` cuts with all that was published before | `Right.never-wider`; `Blocks.published-around`; `Controls.both-looks` |
| The premise of fairness for rotation | The head of `Served` | `Served.its-turn-comes-too` |
| Frequent, rare and end-only observations | `run.py`, `LOOKS` and `WAYS` | `recorded.txt`, `times.txt` |
| Live data, and the time for the global verdict | `run.py`, `measured`; a client without the test as the baseline | `times.txt` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA38L/{Client,Right,Served,Blocks,Simpler,Controls}` | Verified core | None |
| `clients/CA38L/Program` | Executable support | `Char`, `String` for requests; `Strict` for the order of work |
| `ca38l/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA38L/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**CA37S's client is used as it is, and what is carried stands beside it.** So all that is proved of its state, queues and payments holds here through one equation. Rejected: a field for it in CA37S's state. Every theorem there would need a new proof.

**The test is brought forward by looks, not by solves.** CA36H's theorem allows any ledger in between. Rejected: a step after each solve. It would do work that nobody may ask for.

**Nothing is done for a split.** What is carried are pairs, triples and groups of four of the whole family, and no region is named in it.

**A record never holds a whole client in a field's type.** Agda ran out of memory on such records. They take the client as a parameter now (`Without`, `Around-it`, `Reads`).

## Left open

- Whether the test may be left out. `Simpler` proves that this is safe, and that nothing is lost while the test has no number. That nothing is lost when it has one is compared, not proved.
- Whether a caller that is offered by name has this step. That is a later design round's question.
