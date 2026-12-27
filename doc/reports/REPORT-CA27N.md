# Report: step CA27N (a record serves again after another history)

27 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA27.md` (PR 1016), CA27N · Trace [`doc/trace/CA27N.md`](../trace/CA27N.md) · Base `d4b040b4e08da41f331411834f5893cb8300a5ec` · Sources [`agda/clients/CA27N/`](../../agda/clients/CA27N), [`agda/test/refused/CA27N/`](../../agda/test/refused/CA27N), [`agda/ca27n/`](../../agda/ca27n)

## 1. Answer

**Yes. A record of the second tree can serve every history that answers alike on the names it reads,** in whatever order the decisions came and whatever else was decided, if the record was made with at least the fuel that is left now. Each pair gets the decisions of its own success. Ordered answers, decisions, spare fuel and status are the ordinary search's (`again-search`, `again-traced`).

**It pays with the right key.** CA24N's store compares the noted decisions as a list, in the order in which they came. Here the list is sorted by name. All answers, ms for one request:

| Trees | Search | Search at each success | CA24N, in scope | CA24N, store | Sorted list | Answers on all names | Answers on the names read |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `in-turn 6`: the same keys in 7 orders | 34 | 27 | 44 | 46 | **18** | 21 | 41 |
| `not-all-read 7`: the second tree often stops early | 15 | 13 | 21 | 20 | 23 | 25 | **5.7** |
| `common-last 5`: used again, in one order | 25 | 28 | 35 | 10 | 10 | 12 | 24 |
| `captured 40`: used again, in one order | 136 | 161 | 29 | 28 | 34 | 204 | 144 |
| `triangle 60`: no record serves twice | 20 | 19 | 45 | 44 | 63 | 667 | 574 |

**The sorted list is the key to take.** It gains where the order differs, and elsewhere it costs up to a fifth more than CA24N's store, or two fifths in `triangle`. The names actually read are the finest key. They win only when they are few, and finding a record by them is dear.

## 2. How it is built

**A short history** (`Short`). On the way through the first tree the program keeps the decisions on names of the second tree, each put in its place by name. The record is made from this list, so the making looks names up in a short list too. Two decisions on different names give the same list in either order (`either-order`).

**Three keys,** and one store for all (`Again`):

- **`by-list`:** the short history itself. Equal lists give equal records, whatever is read.
- **`by-all`:** its answer on each name of the second tree: `false`, `true` or not decided.
- **`by-reading`:** the same for only those names that the making of the record asked about (`Reads.meets`). A name behind a closed side isn't asked about. A name that the search itself has decided on the way isn't asked again.

**"Not decided" is an answer.** A record made where a name was open holds both sides, and must not serve a history that has decided it. The name at which the fuel ends is read as well (`the-last-is-read`).

**The fuel.** A record made with more fuel serves less: the pairs are chosen by their price, as in CA20L. One made with less fuel doesn't serve more, and then a new record is made (`more-left`).

**Within one search only.** The store begins empty and ends with the search. It may be limited to the newest records.

## 3. The contract

| Statement | Name |
| --- | --- |
| Histories that agree on the names read under one of them have the same record | `read-same`, `as-read-enough` |
| Agreement on all names implies agreement on those read | `all-has-read` |
| The key on names lets through exactly the histories that answer alike | `agrees-right`, `agrees-always` |
| The short history answers for the whole one on names of the second tree | `short-right`, `one-more` |
| The order of two decisions doesn't matter for the short history | `either-order` |
| Answers, order and status are the search's | `again-search` |
| The same with every pair's decisions and spare fuel | `again-traced` |

The last two hold for the three keys, all pairs of trees, fuel, decisions of the caller and sizes of the store, without a premise. **A key is a type with one obligation** (`Key.enough`): what it lets through must have the same record. A fourth key needs only that proof.

## 4. Measurements

Medians of seven interleaved rounds after a warm-up, 112 requests, each repeated 1 to 10 times in a run. About 4 ms for the start are taken off. The ranges are wide, often 30% around the median. `recorded/` has them, with allocation and every sample.

**Records left at the end, of all successes,** from the account:

| Trees | Successes | CA24N, store | Sorted list, all names | Names read |
| --- | ---: | ---: | ---: | ---: |
| `in-turn 6` | 448 | 384 | 64 | 64 |
| `not-all-read 7` | 128 | 128 | 128 | 8 |
| `captured 40` | 861 | 41 | 41 | 41 |
| `triangle 60` | 61 | 61 | 61 | 61 |

**What the key costs.** Without a store each success has a record of its own, and no key is made. In `triangle 60` that takes 55 ms, and with a store that never helps 63 by sorted list, 667 by all names and 574 by the names read. The keys on names look each name up in the current history, for each record in the store, until one differs.

**What it saves,** counted in the compiled program, for `in-turn 4`, all answers:

| Key | Nodes read for records | Read for the names | Comparisons of names |
| --- | ---: | ---: | ---: |
| No store | 2,800 | | 26,837 |
| CA24N, store | 2,240 | | 26,446 |
| Sorted list | 560 | | 18,581 |
| All names | 560 | | 27,973 |
| Names read | 560 | 560 | 59,130 |

**So fewer nodes don't yet mean less work.** All three keys save the same four fifths of the reading here. By the names read, the comparisons take the gain away again.

**Live memory,** `in-turn 6`: 1.6 MB with each of the three keys, 6.2 with CA24N's store, 5.2 for the search.

**A store of one record** is enough where equal histories come one after the other (`captured 40` by sorted list: 29 ms, all kept: 34). In `in-turn 6` it finds nothing.

**An earlier form** looked the names up in the whole history. It was slower than the search on reordered histories, and I replaced it by the short one. It isn't in the sources.

## 5. Controls

**Closed cases by `refl`,** results written by hand:

- **Both orders.** Six successes, with the same two names decided in both orders: six records in CA24N's store, five by sorted list and by all names, four by the names read. The pairs are the same.
- **The decisions of a pair that is served again** are its own, in their own order (`the-other-order`).
- **One name left out:** the key lets a history through whose pair is another one (`a-wrong-pair`).
- **The fuel left out:** a record made with one unit gives one pair and `exhausted`, where the search with two gives three (`a-short-record`).
- **A name that isn't decided,** a decision of the caller, a store with no place and with one.

**Four refused files,** each with an accepted twin: `NameLeftOut`, `FuelLeftOut`, `CutForgotten`, `AlwaysShared`.

**The compiled programs** agreed with an account in Python on 64,178 requests, 28 of them with results written by hand. The account lists ways and joins them, and its histories are dictionaries, which have no order.

**Six wrong programs,** all noticed:

| Wrong | Requests that differ |
| --- | ---: |
| a record serves whatever fuel is left | 61 |
| a record serves only the same fuel | 104 |
| a name that isn't decided is no part of the key | 164 |
| the name that was read first is left out | 1,817 |
| the names are forgotten where a decided one closes a side | 925 |
| the pairs carry the decisions of the success that the record was made for | 1,285 |

**The first version of the check missed one of them,** the name that isn't decided. No pair of trees there had a success without a decision that a later one had. `none-then-all` was added for that.

## 6. Limits

- **The store is searched from end to end.** With many records that never match, that is the main cost. A search tree by names would make it independent of the number of records. It isn't built.
- **By the names read, the second tree is gone through twice** for each record.
- **The second tree's names are listed first,** as in CA24N, though `by-reading` alone wouldn't need them.
- **`either-order` is about two neighbours.** Any other order follows by exchanging neighbours, and that step isn't written out as a theorem.
- **Two histories with different answers can have the same record.** No key here sees that.
- **The shapes with other orders are made for this step.** No program of the study is known to need them.
- **One host, one build.** Agda 2.8.0.2 of the study's pin with its GHC and Agda's own flags, four processors.

## 7. Recommendation

1. **If a store of records is offered, sort the noted decisions by name.** It's small, needs no premise, and the order in which a program decides no longer matters.
2. **Don't use the keys on names as they are here.** They need a better way to find a record first.
3. **Prefer CA24N's record in scope for programs that decide the shared draws first.** It compares nothing.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca27n/run.py check'`, and `measure 7 raw.csv`, `memory`, `count`, `fault`. Each takes one to ten minutes.
- The audit: `agda/caf2/run.sh roots $(cat agda/ca27n/roots.txt)`. Inventory: `agda/caf3/inventory/CA27N.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=d4b040b4e08da41f331411834f5893cb8300a5ec agda/scripts/check.sh`.
- Trusted: Agda and GHC of the pin, `Agda.Builtin.Strict` in the measured program only, and the driver's one postulate for input and output.
