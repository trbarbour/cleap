# Report: step CA24N (one search of the second tree for several successes of the first)

26 December 2026 · Claude for Timothy Barbour · Brief [`doc/TASK-AGDA-CA24.md`](../TASK-AGDA-CA24.md), CA24N · Trace [`doc/trace/CA24N.md`](../trace/CA24N.md) · Base `01be3ec847ba15075c2f918e327ed5881e20bc81` · Sources [`agda/clients/CA24N/`](../../agda/clients/CA24N), [`agda/test/refused/CA24N/`](../../agda/test/refused/CA24N), [`agda/ca24n/`](../../agda/ca24n)

## 1. Answer

**The key is what the way so far has decided on keys of the second tree.** Two successes of the first tree that agree on those can share one search of the second. Their answers and their other decisions don't matter. The fuel need not be equal: a priced record that was made with more fuel serves a success with less.

**Equal fuel would be the wrong key.** Few successes have the same fuel left, and no two have made the same decisions altogether. If the record carries prices, many can share.

| Query | Successes of the first tree | Records, exact state | Same fuel, shared keys | Enough fuel, shared keys |
| --- | ---: | ---: | ---: | ---: |
| `captured 40` | 861 | 861 | 821 | 41 |
| `common-first 5` | 1,024 | 1,024 | 32 | 32 |
| `triangle 60` | 61 | 61 | 61 | 61 |

**The simplest form needs no store and no comparison of keys.** A record is in scope below the decision that it depends on. Where the way decides a key of the second tree, a new record begins. It has no premise, and it equals the ordinary search for all trees, all fuel and all decisions (`scope-search`, `scope-traced`).

| All answers, ms | Search | CA22K, test at each success | Record in scope | Store |
| --- | ---: | ---: | ---: | ---: |
| `captured 40`: a shared draw | 149 | 249 | 31 | 33 |
| `common-last 5`: the shared keys come last | 45 | 32 | 42 | 14 |
| `loose 40`: nothing shared | 195 | 24 | 17 | 20 |
| `triangle 60`: every success differs | 19 | 43 | 44 | 44 |

**The price is paid when nothing can be shared.** In `triangle` the client takes 2.3 times as long as the search, because it looks at every key and finds nothing.

## 2. The condition

`Products.reuse` says it. Let a record be made with fuel `n` from the notes `rel`, put before the caller's decisions. It serves a success with fuel `m` and decisions `ε` if

- `m ≤ n`, and
- `ε` answers as the notes and the caller's decisions do on every key of the second tree.

**The record is a function of its key.** `record-of` takes the fuel and the notes and nothing else of the way. So a store is valid if each record is that of its key, and there is nothing to invalidate.

**Which decisions are noted** is a parameter, `relevant`. It has to say yes to every key of the second tree (`Notes`). Saying yes to all is the exact state, which is right and never hits. `its-keys` says yes to just those keys.

**The outgoing decisions are put together at the place of use.** A record keeps, for each answer, what the second tree's way decided. The pair's state is that, before the way of the success that uses the record. The way of the success that had the record made isn't kept, and `Controls.own-ways` shows two pairs of one record with different states.

**Only the reachable part is read.** The keys of the whole second tree can be far more than a small limit can reach. CA22K's `trimmed` cuts the tree down to what a search from the caller's decisions reaches with the whole limit. A search that begins at a success is ahead in decisions, but it has paid for each of them, so it stays in that part (`within`, `kept-part`). For `captured 100` with 6 units this makes 4 ms, the program's start, out of 105.

## 3. The contract

| Statement | Name |
| --- | --- |
| When a record serves | `Products.reuse`, `note-one` |
| A record in scope, for CA20L's observers, any `relevant` that keeps its promise | `by-scope-right`; `scoped-pairs`, `scoped-traces` |
| A store with any rule for fuel that implies "enough", and room for any number of records | `by-store-right`; `stored-pairs`, `stored-traces` |
| The store hands on only valid records | `Stored.stored-walk` |
| Cutting the second tree down to the reachable part changes nothing | `within`, `kept-part` |
| The two clients to use, without a premise | `scope-search`, `scope-traced`, `store-search`, `store-traced` |

## 4. Measurements

Medians of seven interleaved rounds after a warm-up, in ms for a whole run, with about 4 ms for the program's start. Ranges, allocation and every sample are in `recorded/`.

| Query | Fuel | Requests | Search | CA22K once | CA22K each | Scope | Store, exact state | Store, same fuel | Store, enough fuel | Room for one |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `captured 40` | 200 | 1 | 149 | 144 | 249 | 31 | 163 | 124 | 33 | 33 |
| `captured 6` | 40 | 100 | 12.3 | 13.4 | 16.3 | 10.2 | 15.2 | 13.7 | 11.6 | 12.1 |
| `captured 40`, cut | 30 | 5 | 71 | 69 | 184 | 41 | 86 | 91 | 46 | 43 |
| `common-first 5` | 99 | 1 | 40 | 32 | 32 | 13.9 | 87 | 13.8 | 14.7 | 13.6 |
| `common-last 5` | 99 | 1 | 45 | 33 | 32 | 42 | 82 | 14.3 | 14.2 | 41 |
| `more-each-time 8` | 99 | 5 | 11.0 | 7.4 | 7.3 | 7.7 | 11.4 | 10.1 | 10.7 | 11.1 |
| `triangle 60` | 200 | 5 | 96 | 103 | 216 | 218 | 98 | 217 | 221 | 223 |
| `loose 40` | 200 | 1 | 195 | 17.6 | 24 | 16.6 | 203 | 133 | 20 | 19.7 |

- **Against CA20L's record where nothing is shared.** CA20L's product needs a proof or a test that the trees are separate. For `loose 40` it takes 10.5 ms with neither. A record in scope takes 16.6, and there it is the same single record. The difference is the look at the keys.
- **Hits with distinct budgets.** In `captured` hardly any two successes have the same fuel. Prices bring the records from 821 to 41, and the time from 124 ms to 33.
- **Hits with repeated budgets.** In `common-first` and `common-last` all successes have the same fuel. Scope and store gain about three times where the shared keys come first.
- **Where the shared keys come last,** a scope begins below them and is used once. Only a store with room finds the earlier record.
- **Where the fuel grows from one success to the next,** a store makes a record nearly every time, 8 for 9 successes. The scope makes one, with the greatest fuel.
- **A miss** costs a record in the place of a search, which is about the same (`X` against `f`: 98 ms against 96 for `triangle`). The look for the relevant keys is what costs: 6,628 comparisons of keys for the 24 decisions of `triangle 24`.
- **A long store is dear.** With the exact state it held 1,024 records for `common-first 5` and took twice the time of the search.
- **Memory.** For `captured 40` the search holds 5.3 MB, and a scope or a store with enough fuel 1.2.

## 5. Controls

**Closed cases by `refl`** with results written by hand: the same answer twice after different decisions, a key that doesn't matter, unequal fuel in both orders, the shared key last, and room for one record.

**Keys that are too short are refuted.** The answer and the fuel alone give four pairs in the place of two (`by-answer-and-fuel`, `decisions-needed`). A record taken whatever its fuel was loses pairs (`fuel-needed`).

**Three wrong programs are all noticed,** by 188, 188 and 4 requests. The last one, a record that serves whatever its fuel was, wasn't noticed at first: in all the queries until then, later successes had less fuel. `more-each-time` was added for it.

**Three refused files,** each with an accepted twin: `AnswerAndFuel`, `AnyFuel`, `MakersWay`.

**The compiled programs** agreed with an account in Python on 17,017 requests, 26 of them with results written by hand. The account also says how many records a store holds at the end.

## 6. Limits

- **No gain is promised.** Whether successes agree on the shared keys depends on the query.
- **That the exact state never repeats** was seen in every query and follows from how a search splits. It isn't proved here.
- **Two sets of notes are compared as lists.** Two ways that decided the same keys in another order don't share. That costs a hit and no answer.
- **The key asks for more than it must.** A noted key that the second search doesn't meet from this state still separates two records.
- **A first answer waits for the whole search,** as in CA20L and CA22K, since these clients give an outcome and not a stream.
- **Going on from the pairs is left out,** as the brief asks. `scope-traced` gives the state of every pair, which is what CA22J's clients need.
- **One host, one build.** Agda 2.8.0.2 of the study's pin with its GHC and Agda's own flags, four processors. Time is measured and not proved.

## 7. Recommendation

1. **Prefer the record in scope to CA22K's test at each success.** It is right for all trees too. It was faster in five of the eight cases here, by up to eight times, and about equal in two. Where the shared keys come last it took 42 ms against 32.
2. **Keep the ordinary search, or CA22K's one test, where every decision of the first tree is on a key of the second,** as in `triangle`. CA21N's check on the source refuses that query, but it refuses `captured` as well, so it can't tell the two apart.
3. **Use a store only if the shared keys are known to come late.** Then give it room.
4. **Don't put the exact fuel or the whole state into a key.**

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca24n/run.py check'`, and `measure 7 raw.csv`, `memory`, `count`, `fault`. Each takes two to five minutes. `python3 agda/ca24n/run.py hits` counts the records without Agda.
- The audit: `agda/caf2/run.sh roots $(cat agda/ca24n/roots.txt)`. Inventory: `agda/caf3/inventory/CA24N.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=01be3ec847ba15075c2f918e327ed5881e20bc81 agda/scripts/check.sh`.
- Trusted: Agda and GHC of the pin, `Agda.Builtin.Strict` in the measured program only, and the driver's one postulate for input and output.
