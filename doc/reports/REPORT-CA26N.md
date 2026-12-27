# Report: step CA26N (stop before a record gets too large)

26 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA26.md` (PR 975), CA26N · Trace [`doc/trace/CA26N.md`](../trace/CA26N.md) · Base `aa683e364f5bcb4fb99c9f21cb377e7c0590e88b` · Sources [`agda/clients/CA26N/`](../../agda/clients/CA26N), [`agda/test/refused/CA26N/`](../../agda/test/refused/CA26N), [`agda/ca26n/`](../../agda/ca26n)

## 1. Answer

**A limit on the entries of a record works, and it changes no result.** CA24N's product makes a record of the second tree and serves several successes of the first from it. Here each record may have at most a given number of entries. If one more would be needed, the record is given up and the successes below it are searched in the ordinary way. No pair comes out of a record that is given up. Ordered answers, decisions, spare fuel and status are the ordinary search's for every allowance, zero included (`limited-search`, `limited-traced`).

**All answers, ms for one request:**

| Trees | Entries of the largest record | Ordinary search | CA24N, no limit | Limit 0 | One record too large | Large enough |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `loose 40`: nothing shared, one record serves all | 861 | 195 | 13 | 226 | 181 (limit 860) | 13 |
| `captured 40`: a shared draw | 41 | 166 | 28 | 161 | 123 (limit 20) | 26 |
| `common-first 5`: shared keys first | 32 | 33 | 8 | 33 | 24 (limit 31) | 9 |
| `common-last 5`: shared keys last | 32 | 31 | 44 | 33 | 36 (limit 31) | 44 |
| `triangle 60`: no record serves twice | 61 | 17 | 49 | 59 | 51 (limit 20) | 45 |

**The limit guards memory and no time.** In `triangle` the client is about three times as slow as the search with every limit, zero included, because it still collects the second tree's keys and looks at each decision. A caller who wants nothing from records should use the search, not a limit of 0.

**An entry isn't a byte.** The limit bounds how many entries each record has. It doesn't bound the size of an entry, the keys that are collected, or the work: a tree without answers has records without entries and can cost any amount of search (`no-entries`).

## 2. How it is built

**The record is made with a room** (`Building.build`). Each entry takes one place. When an entry has no place, the rest of the second tree isn't looked at, and the result is `full`, which holds nothing. So there is no part of a record that could be read by mistake.

**It equals the unlimited record cut by its size** (`build-right`): the same record if it has at most that many entries, and otherwise nothing.

**In scope as in CA24N** (`Scoped`). At each decision on a key of the second tree a new record begins, with the whole allowance again. If it's given up, each success below it searches the second tree from its own state, until the next such decision. A smaller record further down may still fit when the one above didn't (`inner-fit`).

**Two forms.** `Scoped` gives an outcome. `Flow` gives a stream, whose first answer doesn't wait for the last. An outcome joins the statuses of both sides at each choice, so its first pair costs as much as all pairs.

## 3. The contract

| Statement | Name |
| --- | --- |
| A limited record is the whole one if it fits, else nothing | `build-right`, `room-enough` |
| Answers, order and status are the search's, for all trees, fuel, decisions and allowances | `limited-search` |
| The same with every pair's decisions and spare fuel | `limited-traced` |
| The stream has the search's answers, order and status | `flow-search`, `flow-decoded` |
| Entries made for one record, given up or not, are at most the allowance | `entries-bounded` |
| Entries made in a whole run, abandoned ones included, are at most the successes of the first tree times the allowance | `in-scope-bounded` |

None has a premise. **The bounds are about a count that is defined next to the program and follows it clause by clause** (`counting`, `costs`). They don't speak about the compiled program's steps or bytes. Section 4 has its counts.

## 4. Measurements

Medians of seven interleaved rounds after a warm-up, 99 requests. The tables give ms for one request. Requests are repeated within a run, 4 to 40 times, and I took off about 4 ms for the program's start. `recorded/` has ranges, allocation and every sample.

**All answers, as an outcome.**

| Trees | Search | CA20L's walk | CA24N | Limit 0 | Middle limit | Large enough |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `loose 40` | 195 | 173 | 13 | 226 | 229 (100), 181 (860) | 13 |
| `captured 40` | 166 | 142 | 28 | 161 | 123 (20) | 26 |
| `triangle 60` | 17 | 19 | 49 | 59 | 51 (20) | 45 |
| `common-first 5` | 33 | 33 | 8 | 33 | 24 (31) | 9 |
| `common-last 5` | 31 | 35 | 44 | 33 | 36 (31) | 44 |
| `lonely 5`: one answer in the second tree | 17 | 16 | 1.4 | 16 | | 1.5 |

**All answers, as a stream.**

| Trees | Stream of the whole tree | A search at each success | Limit 0 | Middle limit | Large enough |
| --- | ---: | ---: | ---: | ---: | ---: |
| `loose 40` | 194 | 187 | 207 | 190 (100), 178 (860) | 17 |
| `captured 40` | 144 | 138 | 157 | 134 (20) | 31 |
| `triangle 60` | 21 | 21 | 60 | 44 (20) | 49 |
| `common-first 5` | 21 | 14 | 20 | 18 (31) | 9.5 |
| `common-last 5` | 20 | 17 | 16 | 26 (31) | 18 |

**The first answer.** The stream of the whole tree and a search at each success need under 0.05 ms everywhere.

| Trees | Limit 0 | Middle limit | Large enough |
| --- | ---: | ---: | ---: |
| `loose 40` | 4.9 | 6.1 (100), 7.2 (860) | 8.5 |
| `captured 40` | 5.2 | 5.9 (20) | 5.3 |
| `triangle 60` | 26 | 23 (20) | 22 |
| `common-first 5` | 0.5 | 0.4 (31) | 0.4 |

- **The wait before the first answer isn't the record.** With limit 0 it is nearly as long. It's the collection of the second tree's keys. The limit can't shorten it.
- **One entry too few costs the whole gain.** With 860 places for 861 entries, `loose 40` takes 181 ms in the place of 13. The abandoned record itself is a few ms of it.
- **The spread is up to a third** around the medians. Differences below that say nothing, such as 226 against 195 for limit 0 in `loose 40`.

**Counted in the compiled program,** all answers as an outcome:

| Trees | Limit | Second-tree nodes searched | Read for records | Entries | Comparisons of keys |
| --- | ---: | ---: | ---: | ---: | ---: |
| `loose 12`, search | | 2,378 | | | 109,588 |
| | 0 | 2,353 | 3 | 1 | 123,526 |
| | 90 | 2,353 | 181 | 91 | 127,877 |
| | 91 | 0 | 181 | 91 | 18,873 |
| `captured 12`, search | | 2,182 | | | 86,172 |
| | 0 | 2,001 | 115 | 13 | 116,777 |
| | 6 | 1,638 | 223 | 70 | 103,834 |
| | 13 | 0 | 259 | 91 | 38,449 |

**The program looks at one entry more than the limit** before it gives up, which is how it learns that there is one. The proofs count the entries that get a place.

**Live memory,** sampled at frequent collections, all answers:

| Trees | Search, outcome | CA24N, outcome | Stream of the whole | A search at each success | Stream, limit | 
| --- | ---: | ---: | ---: | ---: | ---: |
| `loose 40` | 6.0 MB | 0.7 | 3.5 | 1.8 | 1.9 (large enough) |
| `common-last 5` | 5.8 MB | 7.9 | 3.6 | 1.7 | 1.8 (large enough) |

## 5. Controls

**Closed cases by `refl`** with results written by hand: a record that just fits, one that is given up, no room at all, a stream, pairs with their own states, a smaller record that fits below one that didn't, a bound that is reached, a cut that is still reported, and a decision of the caller.

**A shortened record is refuted.** If the entries that found a place were served, pairs would be lost (`pairs-lost`).

**Four refused files,** each with an accepted twin: `AbandonedIsFree`, `OverTheRoom`, `ShortRecord`, `CutForgotten`.

**The compiled programs** agreed with an account in Python on 36,871 requests, 28 of them with results written by hand. The account lists ways and joins them, and doesn't search.

**Four wrong programs,** all noticed:

| Wrong | Requests that differ |
| --- | ---: |
| after a record is given up, the search starts from the caller's decisions | 608 |
| a record that is given up gives no pair | 2,913 |
| some of its pairs are handed out before the search | 2,561 |
| a record is made with the caller's decisions only | 670 |

A fifth change, which only moves the program's text, is noticed by none, as it should be.

## 6. Limits

- **An entry count is no byte bound,** and no time bound. The keys of the second tree's reachable part are kept as well, and aren't counted.
- **The allowance is for each record.** Records in scope of each other can be alive together. The bound for a whole run is successes times allowance, and that is loose.
- **An abandoned record isn't tried again.** The successes below it all pay for the search.
- **No rule says how large the allowance should be.** For the cases here, it's either large enough or it costs a little and gains little.
- **The stream has no theorem for decisions and spare fuel.** `limited-traced` is for the outcome.
- **One host, one build.** Agda 2.8.0.2 of the study's pin with its GHC and Agda's own flags, four processors. Time is measured and not proved.

## 7. Recommendation

1. **Offer the allowance as an option of the scoped product.** It has no premise, and a large one costs nothing measurable.
2. **Set it as a guard against memory,** well above the records that are expected. Close to the expected size it can turn the whole gain into a small loss.
3. **Don't use it to choose between records and search.** That choice needs to know whether records serve twice, which the size doesn't say.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca26n/run.py check'`, and `measure 7 raw.csv`, `memory`, `count`, `fault`. Each takes two to ten minutes.
- The audit: `agda/caf2/run.sh roots $(cat agda/ca26n/roots.txt)`. Inventory: `agda/caf3/inventory/CA26N.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=aa683e364f5bcb4fb99c9f21cb377e7c0590e88b agda/scripts/check.sh`.
- Trusted: Agda and GHC of the pin, `Agda.Builtin.Strict` in the measured program only, and the driver's one postulate for input and output.
