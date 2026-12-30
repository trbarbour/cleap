# Step CA35K: payments from a second source (30 December)

Source: `doc/TASK-AGDA-CA35.md`, CA35K (PR 1507), and Tim's request of 30 December, 04:17 UTC. Base `7e6261fac493e606c37f0c6597398a549b8a5fa4`. Report `doc/reports/REPORT-CA35K.md`. New files only, under `agda/clients/CA35K/`, `agda/test/refused/CA35K/` and `agda/ca35k/`, with their lines in `agda/caf3/inventory/CA35K.tsv`. CA34S, CA34K, CA31R, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| CA34K's payment law through a second source | `Paid.paid-once-by-both`, for every client with the law | `Controls`, all cases; `run.py` |
| Without changing CA34S | `Right.Queued` opens CA34S's client as it is | `no-repeat` |
| A private queue of candidate triples from overlapping groups of four | `Beside.State`, `Queue.triples-of` | `in-both-groups` |
| Deduplication up to permutation survives arbitrary interleavings | `Paid.paid-once-by-both`, for any list of turns with offers between them; `Queue.once-unlike` | `client-first`, `queue-first`, `waited-for`; refused `AgainInOtherOrder` |
| Even when an earlier zero makes a queued triple free | `Right.zero-frees`, `dropped-known` | `zero-found-later`; refused `FreeIsPaid` |
| Repeated membership orders | `Queue.once-keeps` | `six-orders`, `in-both-groups` |
| Partially known questions | `Paid.known-not-paid`, `Right.dropped-known` | `known-before` |
| Split credit | `Paid.first-parts`, `second-parts` | `in-parts`; `run.py`, each credit in two parts |
| Measure wasted queue reads | `Beside.wasted`, `Paid.all-handled` | `run.py`, counts and times |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA35K/{Beside,Paid,Queue,Record,Right,Controls}` | Verified core | None |
| `clients/CA35K/Program` | Executable support | Char, String |
| `ca35k/Main.agda` | Outside both classes: input and output | IO |
| `test/refused/CA35K/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**Both sources write into one ledger, and the client goes on from its place.** Rejected: a client that is opened again after each turn of the queue. It would lose its place in the rounds.

**The turns are data.** So "any interleaving" is a theorem about all lists of turns. Rejected: a few fixed schedules.

**The queue asks the client's own test before it pays.** So the law needs nothing new, and a repeated or a free triple is dropped when it is read. Rejected: a table of what is in the queue. It couldn't know what the client pays in the meantime.

**An answer from the queue is kept under all six orders of its members.** Rejected: the queue's order alone, as in CA30R's solver. That is right too, but the limits then may not see the number (`kept-in-one-order`). It stays in the study as the other choice of `Record.Kept-under`, with the same theorems.

**One module takes the way in which the queue writes as a parameter,** with two laws about it. Rejected: two copies of the theorems.

## Left open

That the limits in the end are never wider than the client's alone if answers are kept under all orders. With a look after each solve there are rare families in which they are.
