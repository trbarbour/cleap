# Report: step CA32N (a limit for the nodes of kept summaries)

28 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA32.md` (PR 1315), CA32N · Trace [`doc/trace/CA32N.md`](../trace/CA32N.md) · Base `be9e3a710e05983cd126d2d6187236abf04083e6` · Sources [`agda/clients/CA32N/`](../../agda/clients/CA32N), [`agda/test/refused/CA32N/`](../../agda/test/refused/CA32N), [`agda/ca32n/`](../../agda/ca32n)

## 1. Answer

**CA31N's shelf can also limit the nodes of the trees that it keeps, and nothing is walked to measure them.** Finding the keys is paid with one visit for each reachable node. So the size of a summary is known from its price, and Agda proves that the two are equal (`size-right`).

**A summary that is only promised is charged everything that was promised for it.** It can't need more (`covered`). So whether a promise fits is decided by numbers, and no tree is looked at. The promised keys are looked for in a step of its own, `settling`, and never in a call.

**Every reply is still the ordinary search's,** and slots, keys and nodes stay within their limits after every step (`session-fine`).

**Visits for keys, for one call that asks for the first pair** (GHC's counts):

| Trees | Keys | Nodes | At once | At once, one node too large | Promised | Promised, one node too large |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `nested 40` | 43 | 655 | 655 | 655 | 0 | 0 |
| `loose 40` | 80 | 1,721 | 1,721 | 1,721 | 0 | 0 |
| `captured 40` | 80 | 1,721 | 1,721 | 1,721 | 0 | 0 |
| `triangle 60` | 120 | 3,781 | 3,781 | 3,781 | 0 | 0 |
| `common-last 5` | 10 | 2,047 | 2,047 | 2,047 | 0 | 0 |
| `woven 6` | 12 | 8,191 | 8,191 | 8,191 | 0 | 0 |

`woven 6` shows why keys alone don't do: 12 keys, and 8,191 nodes.

## 2. What changed from CA31N

| | CA31N | Here |
| --- | --- | --- |
| Limits of the shelf | summaries, keys | summaries, keys, nodes |
| `for-later w` | the keys are found when somebody looks at the shelf, and that is **the next call, before its first pair** | a promise of w. The next call goes on without keys |
| When promised keys are found | not said | in `settling`, for at most the nodes that are charged |
| A promise with too little work | nothing is kept | the same, after the settling |
| Comparison with a limit | one unit after the other | one comparison of two numbers |

**The second row was a hidden cost.** CA31N's report counted these visits, but no call declared them.

**The last row was found by the compiled comparison.** A promise may be a large number that no tree stands for. With CA31N's comparison and a promise of 10^9 under a limit of 10^9, the first run of the test sequences didn't end in eight minutes. Now all 1,500 take 4 seconds.

**Sharing is never assumed.** Two summaries for one name, with other decisions or fuel, may have equal parts. Each is charged in full (`both-charged`). So the charge can be too high and never too low.

## 3. The contract

From the empty shelf, for every sequence of calls and settlings, without a premise (`from-empty`):

| Statement | Name |
| --- | --- |
| Every reply is the ordinary search's, with order, multiplicity and status, and keeps its own places and work | `Fine` |
| Before the first pair a call makes at most the visits it declared for keys, and none for a promise | `Fine.key-work` |
| Slots, keys and nodes are within their limits after every step | `trim-within`, `put-within`, `in-front`, `settle-within` |
| A settling makes at most as many visits as nodes were charged, and so at most the node limit | `settle-cost`, `Step-fine` |
| The size is the number of nodes that the fuel can reach, and keys are never more | `size-right`, `keys-few` |
| A summary that fits is found by the next look | `put-found` |
| One that is too large for either limit is left out, and drives nothing out | `too-large` |
| What stays depends on the charged numbers alone | `by-numbers` |
| All kept trees together have at most 2 × nodes + summaries constructors | `memory-bounded` |

**Fuel, decisions and the meaning of names** belong to the label, as in CA31N.

## 4. Controls

**Closed cases by `refl`,** written by hand: a repeated hit, both names with 8 nodes under a limit of 8 and of 7, a summary too large by itself, a limit of zero for each of the three, a promise kept, broken and replaced, and the same replies with and without room.

**`unseen`** computes the shelf after three promises for trees that Agda doesn't know. That shows that no tree is needed.

**Three refused files,** each with an accepted twin: `TooManyNodes`, `SmallerSize` (a summary of five nodes that says four), `PromiseIsNoSummary`.

**The compiled program** agreed with an account in Python on 1,500 random sequences: 7,507 calls, 330 served from the shelf, 1,934 settlings. The account counts nodes from the tree, not from visits. 12 more inputs have results written by hand.

**Eight changed programs,** all noticed:

| Wrong | Sequences that differ |
| --- | ---: |
| the nodes have no limit | 349 |
| the keys have no limit | 255 |
| what doesn't fit ends the shelf | 268 |
| a promise is charged nothing | 652 |
| a promise stays beside the summary that takes its place | 105 |
| a broken promise costs nothing | 69 |
| a promise is forgotten | 710 |
| a summary that is used isn't taken from its old place | 214 |

## 5. Bytes

Live memory with all summaries kept, less the same sequence without room, divided by the nodes charged. Eight labels that differ in their fuel:

| Trees | Nodes charged | Without room, MB | All kept, MB | Bytes for a node |
| --- | ---: | ---: | ---: | ---: |
| `nested 40` | 5,240 | 3.7 | 4.1 | 80 |
| `loose 40` | 13,768 | 7.1 | 10.1 | 222 |
| `captured 40` | 13,768 | 5.0 | 7.9 | 213 |
| `triangle 60` | 30,248 | 1.2 | 9.8 | 284 |
| `common-last 5` | 16,376 | 10.4 | 11.2 | 49 |
| `woven 6` | 65,528 | 14.1 | 17.4 | 49 |

**A node takes 49 to 284 bytes,** a factor of six. So the node limit bounds memory only up to such a factor. The proof bounds constructors, and not the length of the names of choices. A longer name in the deeper trees is my explanation for the factor, and I didn't test it.

The numbers are highest values at small collections. One summary alone is too small for some of them (5 bytes a node in `woven 6`), so the table uses eight.

## 6. Times

Medians of seven interleaved rounds after a warm-up, ms for one call in a sequence of 20. 61 sequences, every output compared, none stopped. The start, 4.2 ms, is taken off.

**First pair only:**

| Trees | Keeps nothing | At once | Promised, never settled | Settled after the first call | At once, one node too large |
| --- | ---: | ---: | ---: | ---: | ---: |
| `nested 40` | 0.17 | 0.37 | 0.17 | 0.35 | 0.72 |
| `loose 40` | 0.02 | 2.9 | 0.05 | 2.9 | 9.3 |
| `captured 40` | 0.03 | 0.52 | 0.02 | 0.53 | 6.7 |
| `triangle 60` | 0.03 | 2.0 | 0.05 | 2.0 | 31 |
| `common-last 5` | 0.03 | 0.08 | 0.04 | 0.09 | 0.55 |
| `woven 6` | 0.01 | 2.0 | 0.03 | 1.9 | 4.2 |

**All pairs:**

| Trees | Keeps nothing | At once | Promised, never settled | Settled after the first call | At once, one node too large |
| --- | ---: | ---: | ---: | ---: | ---: |
| `nested 40` | 20 | 19 | 19 | 18 | 20 |
| `loose 40` | 29 | 19 | 28 | 19 | 26 |
| `captured 40` | 36 | 28 | 35 | 28 | 36 |
| `triangle 60` | 51 | 21 | 53 | 23 | 52 |
| `common-last 5` | 33 | 31 | 33 | 32 | 34 |
| `woven 6` | 48 | 44 | 49 | 44 | 49 |

- **A promise costs a first pair nothing that shows.**
- **A summary one node too large costs its visits in every call,** because nothing remembers that it was too large. Promise it instead, and it's turned away for nothing.
- **A reader of first pairs is still quickest without any summary,** as in CA31N. A call with keys makes its first record before its first pair.

Ranges, allocation and all samples are in `agda/ca32n/recorded/`.

## 7. Limits

- **Somebody must settle.** Promises that are never settled hold their charge and help nobody.
- **A promise that is much too large drives out summaries that would have fitted.** That is the price of not looking.
- **`at-once` work is made when somebody reads the reply or looks at the shelf.** If a reply isn't read, the next call makes these visits. They were declared by the earlier call, and are at most its w.
- **That a settling is the only place for promised visits is a property of the program text and of `Fine.key-work`.** What the compiled program looks at is counted, not proved.
- **One host, one build:** Agda 2.8.0.2 of the study's pin with its GHC and Agda's own flags.

## 8. Recommendation

1. **If summaries are ever kept between calls, use this shelf and not CA31N's.** It closes the hidden cost and the missing limit.
2. **Promise in calls that want a first pair, and settle between calls.**
3. **Use the arithmetic comparison wherever a limit meets a number that a user gives.**

Nothing is installed by this step.

## 9. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca32n/run.py check'`, and `count`, `fault`, `memory`, `measure 7 raw.csv`. Each takes 1 to 6 minutes.
- The audit: `agda/caf2/run.sh roots $(cat agda/ca32n/roots.txt)`. Inventory: `agda/caf3/inventory/CA32N.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=be9e3a710e05983cd126d2d6187236abf04083e6 agda/scripts/check.sh`. CI runs all of it.
- Trusted: Agda and GHC of the pin, `Agda.Builtin.Strict` in the measured program only, and the driver's one postulate for input and output.
