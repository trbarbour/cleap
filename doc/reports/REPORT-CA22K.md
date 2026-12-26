# Report: step CA22K (sharing the right search under a weaker condition)

26 December 2026 · Claude for Timothy Barbour · Brief [`doc/TASK-AGDA-CA22.md`](../TASK-AGDA-CA22.md), CA22K · Trace [`doc/trace/CA22K.md`](../trace/CA22K.md) · Base `cf83846` · Sources [`agda/clients/CA22K/`](../../agda/clients/CA22K), [`agda/test/refused/CA22K/`](../../agda/test/refused/CA22K), [`agda/ca22k/`](../../agda/ca22k)

## 1. Answer

**The two trees may have keys in common, as long as no success of the first tree decides a key that the second one asks for and that the caller had left open.** Then CA20L's product, unchanged, equals the ordinary search: the same pairs in the same order, the same status, the same decisions and spare fuel.

A key that the caller has decided before is no obstacle. Neither is one that the first tree decides only on ways that fail.

**Two tests decide when to share,** and each is proved right for all trees without a premise.

| Test | When it looks | If it says no |
| --- | --- | --- |
| `checked` | once, before the search: the keys of both trees | searches the whole pair |
| `guarded` | at each success of the first tree: the decisions of that way | searches the second tree for that success only |

**Take the test before the search by default.** With a preset shared key and the generated `loose 60` it takes 60 ms where the search takes 1,333 and the guard 97. **Take the guard where the first tree may fail on a shared key.** There only the guard shares: 101 ms against 1,354.

## 2. The contract

| Statement | Name |
| --- | --- |
| `Harmless n δ t u`: for every success of `t`, its decisions put before `δ` change nothing at the keys of `u` | the condition |
| `Harmless` is enough for CA20L's `product`, for the same observers as there | `harmless-right` |
| It is enough for the part of `u` that `n` units of fuel reach, if the record is made from that part | `reachable-right` |
| If every common key was decided by the caller, the pair of trees is `Harmless` | `settled-harmless` |
| CA20L's `Separate` is a special case | `separate-settled` |
| Both tests give the search of the pair, and its traces | `checked-search`, `guarded-search`, `checked-traced`, `guarded-traced` |

**`Harmless` isn't necessary.** In `not-needed` the first tree decides the shared key just as the only success of the second one has it, and with plenty of fuel the pairs are right. With one unit the product is cut, though the search isn't (`paid-twice`): the record asks again for the price of a key that is already paid.

**The second tree has to be one tree.** For `t >>= g`, where `g` depends on the value, one record made for the first value is wrong even if no key is shared (`value-matters`). I claim nothing for such programs.

## 3. What went wrong on the way

Two faults of my first tests were found by counting and timing. The proofs held all the time, since they say nothing about cost.

- **Repeated keys.** The guard compared each decision with every place in the second tree. For `loose 24` that was 105,624 looks at a list of keys. Now each key is listed once (`distinct`), and 22,301 remain, including those that make the list.
- **Unreachable keys.** With little fuel a search sees only the top of a tree, but the tests went through all of it. For `loose 60` with 6 units, 100 requests took 2,117 ms with one test and 1,509 with the other, against 7 for the search. Now both tests look at the part that the fuel reaches (`trimmed`), and take 7.6 and 8.2 ms. `trimmed-walk` proves that nothing is lost.

CA20L's own test, `separate`, still goes through both whole trees.

## 4. Measurements

Medians of seven rounds after a warm-up, elapsed ms, with about 5 ms for the program's start. Ranges, allocation and every sample are in `recorded/`. "CA20L" is that step's product behind its own test. The trees are the two generated numbers of `loose p`, and in the first three groups both also have a split on one shared key, put there by hand.

| Case | Bound | Requests in a run | Search | CA20L | Test before | Guard |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| shared key preset | 60 | 1 | 1,333 | 1,301 | 60 | 97 |
| | 24 | 6 | 118 | 121 | 18 | 26 |
| | 6 | 200 | 21 | 22 | 12 | 14 |
| | 1 | 4,000 | 10.5 | 12.6 | 12.5 | 11.2 |
| the same, forty other decisions before it | 60 | 1 | 1,399 | 1,365 | 68 | 111 |
| shared key open | 60 | 1 | 1,346 | 1,310 | 1,328 | 1,388 |
| | 1 | 4,000 | 11.0 | 11.6 | 12.2 | 15.1 |
| shared key only on a failing way | 60 | 1 | 1,354 | 1,345 | 1,372 | 101 |
| | 6 | 200 | 23 | 27 | 28 | 15 |
| nothing shared | 60 | 1 | 1,350 | 53 | 63 | 97 |
| preset, 6 units of fuel | 60 | 100 | 6.7 | 6.7 | 7.6 | 8.2 |

- **Break-even** lies between the bounds 1 and 6.
- **If a test says no,** the cost at the bound 60 is within the spread. At the bound 1 the guard is about a third slower.
- **If nothing is shared,** CA20L's test is the cheapest of the three.

**Inspection, counted** in the compiled program for the bound 24 and 75 units of fuel. "Steps on keys" are the steps of comparing two keys bit by bit, in the whole request.

| Case | Engine | Splits and ends that the test reads | Looks at a list of keys | Steps on keys | Steps of search |
| --- | --- | ---: | ---: | ---: | ---: |
| preset | search | – | – | 2,547,812 | 16,275 |
| | test before | 700 | 7,824 | 223,510 | 50 + 650 |
| | guard | 650 | 22,301 | 402,380 | 50 + 650 |
| open | search | – | – | 2,547,762 | 16,277 |
| | test before | 2 | 1 | 2,547,772 | 16,277 |
| | guard | 651 | 22,327 | 2,891,038 | 16,303 |
| failing way | search | – | – | 2,565,210 | 16,303 |
| | test before | 702 | 8,151 | 2,730,211 | 16,303 |
| | guard | 651 | 23,551 | 404,920 | 53 + 651 |

The two figures of search steps are the first tree and the record of the second one.

**Proved bounds for the comparisons** (`Overhead`): the test before the search makes at most `|t| · (|δ| + |u|)` comparisons, and the guard at most `|own| · |u|` at each success. Here `|t|` and `|u|` are the numbers of listed keys, `|δ|` the caller's decisions and `own` those of the way. The bounds don't cover making the lists.

**Memory.** The most live memory at the bound 60, sampled: 19.6 MB for the search, 1.7 for either test when it shares.

## 5. Controls

**Closed cases by `refl`**, with results written by hand: the shared key preset, with one unit of fuel and with traces; the same key open; a branch on the shared key that always fails, and its price; an unrelated decision of the caller; and trees with 2^200 ways that no search reaches.

**Four wrong programs** are all noticed among 9,188 requests: no test at all (176 differ), a record made without the caller's decisions (712), every first answer selecting by the whole limit (472), and any decision of the caller taken for one on the shared key (88).

**Six refused files**, each with an accepted twin: `OpenKey`, `UnrelatedDecision`, `WithoutCaller`, `FailureForgotten`, `PaidTwice`, `FreeInspection`.

**The compiled programs** agreed with an account in Python that lists the ways of both trees and joins them, on all 9,188 requests, 20 of them with results written by hand.

## 6. Limits

- **One generated workload,** with the shared split added by hand. I don't know how often users' programs have a decided shared key.
- **The split into two trees is given.** Neither test finds it.
- **The guard shares or searches afresh.** Successes that decide a shared key alike don't share a second record. With an open shared key that would be the next thing to try.
- **One host, one build.** Agda 2.8.0.2 of the study's pin with its GHC and Agda's own flags, four processors. Time is measured and not proved.

## 7. Recommendation

1. **Prefer a proof to a test.** Where independence is known from the source or the supplies, no inspection is needed.
2. **Otherwise use `checked`,** and `guarded` if the first tree has failing branches on shared keys.
3. **Bound every inspection by the fuel.** The same change would help CA20L's `separate`.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca22k/run.py check'`, and `measure 7 raw.csv`, `memory`, `count`, `fault`. Each takes one to five minutes.
- The audit: `agda/caf2/run.sh roots $(cat agda/ca22k/roots.txt)`. Inventory: `agda/caf3/inventory/CA22K.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=cf83846ae29528ce7e2e739ab03a8aba67974fe8 agda/scripts/check.sh`.
- Trusted: Agda and GHC of the pin, `Agda.Builtin.Strict` in the measured program only, and the driver's one postulate for input and output.
