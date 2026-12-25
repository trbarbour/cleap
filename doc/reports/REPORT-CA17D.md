# Report: step CA17D (compressed stores for the choices that wait)

25 December 2026 · Claude for Timothy Barbour · Brief [`doc/TASK-AGDA-ROUNDS.md`](../TASK-AGDA-ROUNDS.md), CA17D · Trace [`doc/trace/CA17D.md`](../trace/CA17D.md) · Base `8aa4ec4` · Sources [`agda/clients/CA17D/`](../../agda/clients/CA17D), [`agda/test/refused/CA17D/`](../../agda/test/refused/CA17D), [`agda/ca17d/`](../../agda/ca17d)

## 1. Answer

**The hybrid search returns exactly the same with CA11C's compressed stores as with lists.** That is proved for every tree, limit, growth and list of requests: the same answers in the same chunks, the same status, and the same subtrees left at the same price.

**It is much faster where paths are long, and can need much more memory there.** Medians, for one answer at a time until nothing is left:

| Tree | Most choices waiting | Time, lists | Time, compressed | Live data, lists | Live data, compressed |
| --- | --- | --- | --- | --- | --- |
| Generated: shared triangle, 96 | 96 | 112 ms | 18 ms | 0.8 MB | 1.2 MB |
| 1 010 choices deep, each key begins the next | 512 | 6 800 ms | 118 ms | 0.4 MB | **20.8 MB** |
| The same tree, keys that soon part | 512 | 51 ms | 7 ms | 0.3 MB | 0.5 MB |
| 60 choices deep, keys that part after 2 000 bits | 512 | 2 947 ms | 56 ms | 3.2 MB | 1.6 MB |
| 10 choices deep, each key begins the next | 512 | 5 ms | 5 ms | 0.3 MB | 0.4 MB |
| One answer of price 14 beside failing trees (first answer) | 16 383 | **22 ms** | 32 ms | **4.9 MB** | 7.7 MB |

**How many choices wait doesn't decide it.** Four of these rows have the same 512, and with tries live data from 0.4 to 21 MB. What decides is how many nodes an update copies. A list makes one cell for a decision and shares the rest. A trie copies the path to the key, and that path has one node for each key that begins it.

**Recommendation:** offer it as an alternative to the lists, not as a replacement. Use it for paths of more than some ten choices. Keep the lists where many short paths wait, as in the last row, and where memory is short and the keys begin one another. Adoption in the shared engine is Tim's decision.

## 2. The machine

[`Machine`](../../agda/clients/CA17D/Machine.agda) is `Keep` of CA14G with another store. An item is CA13B's: price left, `Trie Bool`, subtree. A choice that waits has a trie, its key and its two sides. CA11C's `at` and `put` are imported and not altered.

| Operation | With the store |
| --- | --- |
| A choice already decided | `at` finds the decision; the store goes on unchanged |
| A choice with price left | Two stores, `put i false t` and `put i true t`, from the same old one |
| A choice without price left | It waits with the old store. Nothing is added yet |
| A new round (`opened`) | The two stores are made then, for each choice that waited |

`raise`, `tick`, `ask`, `collect` and `requests` are the same as CA14G's, transition for transition. The step of CA17B isn't used, and no type of the shared engine changes.

## 3. What is proved

All in the verified core, with no premise on trees, keys or stores.

| Statement | Name |
| --- | --- |
| The relation. Equal answers; what is pending and what waits corresponds one by one, in order: equal price, key and subtrees, and the same lookup at **every** key | `_∼_` (CA13B's), `_∼ʷ_`, `_≈_`, `_≈ˢ_` |
| It survives a decided read, a deferral and the opening of both sides | `advance-alike` |
| It survives a new round, for all that waited | `opened-alike`, `raise-alike`, `tick-alike` |
| It survives a request for any number of answers with any quota, zero included, and a collection | `ask-alike`, `collect-alike` |
| Any list of requests gives equal chunks, and leaves related states | `same-chunks`, `chunks` |
| Any list of limits gives the rounds of CA14G, so the first is the runtime's search and each later one adds its band | `rounds-are`, `rounds-mean` |
| Each derivation is behind one answer given or one part of what is left; at the end the client has every answer once | `accounted`, `complete` |
| Every answer up to a limit m is held after the transitions of one search with that limit, and one for each round | `in-reach` |
| The same number of items is pending and waits | `same-counts` |
| The stores have at most twice as many nodes as the lists have decisions, item by item | `kept≤` |

The growth of the limit is a parameter, so unit growth is a special case. `accounted`, `complete` and `in-reach` are CA14G's theorems, carried over by the relation.

**`kept≤` is not a bound on memory.** It counts a cell once for each item that has it. In the second row of section 1 both searches have the same number item by item, 1 034 240, and live data in the ratio 1 to 56.

## 4. Controls

Closed runs with results written by hand ([`Controls`](../../agda/clients/CA17D/Controls.agda)):

| Case | Name |
| --- | --- |
| A decision fixed before the search, and one made by it | `fixed`, `read-again` |
| A key that comes again two rounds later, on both sides, after a key of its own | `both-wait`, `late-answers` |
| A split below 20 common bits on two paths that waited together | `unsplit`, `split` |
| A quota of zero before, between and after requests | `zero-quota`, `stays-put` |
| Equal values one at a time; a tree without answers | `one-by-one`, `no-answers` |
| Nodes made by each of 12 updates, for three kinds of keys | `copied-close`, `copied-wide`, `copied-deep` |

**The smallest distinguishing case is `late`.** Its left side reads the first choice again two rounds after it was decided. Correct: 0, 3, 4.

| Wrong store | Result on `late` | Where it doesn't show |
| --- | --- | --- |
| One store for all that wait (`sibling-leaks`) | **1**, 3, 4: the left side reads the right one's decision | `leak-unseen`: no key comes again |
| Stores dropped while waiting (`forgotten`) | 0, **1**, 4 in the same rounds: the old decision is made again both ways | |
| The waiting choice entered too early (`too-early`) | No wrong answer is known: opening puts the right decision over it | It isn't related to the list's item |

| Refused file, each with an accepted twin | What it claims |
| --- | --- |
| `SharedStore` | The shared store gives the right answers |
| `ForgottenStore` | A waiting choice with an empty store is like the list's |
| `OtherPrice` | Items opened with more price left are like the list's |
| `EndTooSoon` | The client has every answer while a choice waits |

**In the compiled program** three faults of one line each were put in: the left decision for the right side, an empty store for what waits, and an open choice that isn't paid for. 169, 991 and 644 of the 4 602 requests were then answered wrongly ([`fault.txt`](../../agda/ca17d/recorded/fault.txt)).

## 5. Checks of the compiled program

Both searches run through the same loop and the same operation `ask`. 4 602 requests, half to each search, printed what was expected. They compare each chunk with the number of subtrees pending and waiting after it, the totals, the first answer, and the number of bindings or nodes kept.

The expectation shares no code with the searches. Answers come from prices. The rest comes from a recursive walk that has no store: the nodes of a trie are counted from the set of its keys. The nodes in `copied-*` were computed in the same way before Agda checked them.

## 6. Structural counts

| | A list | A trie |
| --- | --- | --- |
| Cells made for a decision | 1 | The nodes on the path to the key; 1 more if a label is split |
| d-th key, each begins the next | 1 | d |
| d-th key, keys part after h common bits and then form `0`, `10`, `110`, ... | 1 | d + 1 |
| Keys that soon part, 200 of them | 1 | 8.5 on average |
| `eight`: eight choices wait after five decisions each | 16 cells | 40 nodes |

So if W choices wait after n decisions, and each key begins the next, the tries have about W × n nodes that none of them share. For 512 choices and 1 009 decisions, at 40 bytes a node, that is 20.7 MB. The measured value is 20.8 MB.

## 7. Measurements

**Trees.** `broom` ([`Workloads`](../../agda/clients/CA17D/Workloads.agda)) has a stem of m choices and then a complete tree of 1 024 paths, 10 choices high. At the end each path reads its first choice again. Its keys are chosen freely, and the whole tree shares one list of them. The triangle and the calls are generated programs. The last tree is CA14G's.

**Method.** One program, one build, one host with nothing else running in it. Limits from 0 in steps of one. One answer for each request. A warm-up and seven interleaved rounds of fresh processes, each output compared. Live data comes from separate runs with a major collection after every 64 KB of allocation. No run was stopped or skipped in the timing.

| Tree | Demand | Lists, ms (range) | Compressed, ms (range) | Ratio | Live MB, lists | Live MB, compressed | Allocated MB, lists | Compressed |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Each key begins the next, no stem | First | 4.3 (4.0–4.6) | 4.4 (3.8–5.2) | 1.02 | 0.24 | 0.39 | 0.7 | 1.6 |
| | All | 5.2 (4.4–6.4) | 5.0 (4.4–5.4) | 0.96 | 0.25 | 0.39 | 1.5 | 2.6 |
| Stem of 100 | First | 66.9 (64.9–84.8) | 12.3 (11.7–15.3) | 0.18 | 0.26 | 2.39 | 0.8 | 15.4 |
| | All | 69.0 (67.8–95.1) | 12.3 (11.8–17.7) | 0.18 | 0.26 | 2.39 | 1.6 | 16.4 |
| Stem of 400 | First | 952 (944–1 010) | 44.0 (39.7–62.8) | 0.05 | 0.27 | 8.50 | 1.1 | 64.6 |
| | All | 1 042 (960–1 209) | 54.7 (39.8–62.3) | 0.05 | 0.28 | 8.49 | 1.9 | 65.5 |
| Stem of 1 000 | First | 7 380 (6 759–8 559) | 114 (106–174) | 0.02 | 0.37 | 20.79 | 1.6 | 197 |
| | All | 6 800 (6 650–7 151) | 118 (106–169) | 0.02 | 0.37 | 20.76 | 2.5 | 198 |
| Keys that soon part, no stem | First | 5.0 (3.8–6.1) | 4.1 (3.7–5.5) | 0.82 | 0.24 | 0.28 | 0.7 | 0.9 |
| | All | 4.6 (4.2–8.0) | 4.4 (4.2–5.8) | 0.96 | 0.25 | 0.28 | 1.5 | 1.9 |
| Stem of 1 000 | First | 34.2 (33.5–42.4) | 6.0 (5.4–7.9) | 0.18 | 0.33 | 0.47 | 1.9 | 3.9 |
| | All | 50.5 (48.4–59.3) | 7.1 (6.2–7.8) | 0.14 | 0.34 | 0.50 | 2.8 | 4.8 |
| 2 000 common bits, no stem | First | 143 (133–160) | 40.7 (37.8–47.5) | 0.28 | 0.70 | 0.71 | 2.1 | 3.6 |
| | All | 310 (301–369) | 71.2 (67.1–86.0) | 0.23 | 0.73 | 0.71 | 3.0 | 4.5 |
| Stem of 50 | First | 1 526 (1 463–1 824) | 34.9 (33.4–43.5) | 0.02 | 3.07 | 1.57 | 9.5 | 17.3 |
| | All | 2 947 (2 875–3 509) | 55.6 (53.5–79.8) | 0.02 | 3.16 | 1.57 | 10.3 | 18.3 |
| Triangle, 96 | First | 3.9 (3.5–5.1) | 3.7 (3.2–5.3) | 0.95 | 0.07 | 0.07 | 0.1 | 0.1 |
| | All | 112 (105–143) | 17.7 (17.2–22.2) | 0.16 | 0.83 | 1.18 | 16.0 | 39.7 |
| A number up to 16 after 100 000 calls | First | 10.0 (8.7–13.4) | 10.2 (8.6–13.9) | 1.02 | 4.70 | 4.70 | 10.5 | 10.5 |
| | All | 133 (131–149) | 41.5 (37.1–54.5) | 0.31 | 4.70 | 4.70 | 10.5 | 10.6 |
| One answer beside failing trees | First | 21.9 (19.4–30.4) | 31.9 (30.6–40.1) | 1.46 | 4.94 | 7.65 | 15.5 | 27.7 |

Starting and stopping take about 4 ms of each time. The stems of 100 and 400 with keys that soon part are in [`measured.txt`](../../agda/ca17d/recorded/measured.txt), the raw samples in [`samples.csv`](../../agda/ca17d/recorded/samples.csv), and the counts and resident memory in [`memory.txt`](../../agda/ca17d/recorded/memory.txt).

- **First answer or all.** In the brooms all answers have one price, so everything has waited before the first one. The memory is the same for both demands. On the triangle the first answer costs one choice, and nothing is seen of the store.
- **Common prefixes.** Tries drop the common 2 000 bits and keep one copy. Lists keep the whole keys: 60 of them are 2.9 MB.
- **Tries allocate more,** up to 120 times. Time doesn't follow: the lists spend it on comparing keys, 6.8 s with 2.5 MB allocated.

## 8. When to use which

| If the consumer has | Then |
| --- | --- |
| More than some ten choices on a path | Compressed: 5 to 65 times faster from 60 choices on, if the keys have long parts in common, and 1.4 to 7 times if they soon part |
| Many paths that wait, each short | Lists: 1.5 times faster on the tree with 14 choices, and a third less memory |
| Generated keys, many deep paths at once, little memory | Lists, or expect 40 bytes × the choices that wait × their depth |
| Keys with long common beginnings | Compressed, in time and in memory |

The first threshold is between my sizes of 10 and 60, not measured closer. I didn't find a generated program with a deep stem and many paths above it. The triangle is the only generated one here with many choices waiting, and there compression costs 0.35 MB and saves 94 ms.

A choice that waits could also keep its parent's store and its last decision, and copy only when its turn comes. That would at most halve the nodes, as only two sides have the same parent. I didn't try it.

## 9. Checks and limits

- **Audit.** The six modules in [`roots.txt`](../../agda/ca17d/roots.txt) are verified core. `CA17D.Program` is executable support: it uses `Agda.Builtin.Strict` for running totals, and no core module imports it. The driver `ca17d/Main.agda` has the only postulate, for input and output.
- **The study's whole check** passes on these sources, with the audit of the roots against the base.
- **Not proved:** time, allocation, live memory, and the number of cells shared. Section 6 has counts of closed examples.
- **Counted by hand:** the 16 383 choices that wait beside the answer of price 14. They are the 2¹⁴ places at depth 14 but the one of the answer, as in CA14G's table.
- **Not counted:** the nodes for the stem of 1 000 with keys that begin one another. Counting them after each transition ran into the limit of 60 s. The number in section 3 for the tries is from the walk's rule, one node for each key.
- **Not covered:** the engines and the answer stream (CA16A measures them), growth of the limit by more than one in the measurements, and the step of CA17B.

Replay: `nix-shell agda/toolchain.nix --run 'python3 agda/ca17d/run.py check'`, and `measure 7 raw.csv`, `memory`, `fault`.

## 10. Proposed decision

Offer compressed stores for `Keep` as a second store by name, with the lists as reference. Nothing in the store in use changes by this step.
