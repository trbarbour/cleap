# Report: step CA25P (records in scope for a dependent client)

26 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA25.md` (PR 927), CA25P · Trace [`doc/trace/CA25P.md`](../trace/CA25P.md) · Base `89dd143eadc037bc80fc0351739eb2619116ef57`, a `main` with CA23R (PR 907) and CA24N (PR 916) · Sources [`agda/clients/CA25P/`](../../agda/clients/CA25P), [`agda/test/refused/CA25P/`](../../agda/test/refused/CA25P), [`agda/ca25p/`](../../agda/ca25p)

## 1. Answer

**CA24N's records in scope work for CA23R's client.** A client that goes on at every pair gets exactly the fuel and the decisions that the ordinary search would have given it. So the whole stream is the ordinary one, with its status, for all trees, fuel and decisions (`scope-search`). No premise is needed, and no test whether the trees share a key.

**The gain is there if the shared keys come early.** One request, in ms, all answers:

| Trees | Common keys | Ordinary search at each success | CA23R, one check | This step |
| --- | --- | ---: | ---: | ---: |
| `captured 40` | one shared draw, at the start | 172 | 136 | **51** |
| the same, client always fails | | 123 | 141 | **29** |
| `common-first 5` | all at the start | 24 | 27 | 18 |
| `common-last 5` | all at the end | 28 | 24 | 26 |
| `triangle 60` | every decision | 19 | 24 | **48** |
| `loose 40` | none | 228 | 45 | 49 |

**The bad case costs two and a half times the search.** If every decision is on a shared key, every success has a record of its own, and none is used twice.

**The first answer is as fast as with the search.** The first success is served by the ordinary search and makes no record.

**A dear continuation hides all of it.** If the client searches the pair again under its own decisions, each engine takes 2.7 to 3.2 s for 23,821 pairs.

## 2. How it is built

**The first tree hands out its successes with a record each** (`with-records`). The record of the second tree is begun at the last decision on one of that tree's keys, and it's shared by all successes below. Nothing is made before a success uses it, not even the list of the second tree's keys.

**CA23R's engine serves them.** The first success goes the ordinary way (`afresh`) and the others use their record (`listed`). What a pair goes on with is put together there: the record's decisions, in front of the success's whole way and the caller's, and the success's fuel less the record's price.

**Only the reachable part of the second tree is read,** as in CA24N.

## 3. The contract

| Statement | Name |
| --- | --- |
| Each success comes in order, with a record that was made with enough fuel and knows all its decisions on keys of the second tree | `records-right` |
| A pair from such a record gives the client the decisions and fuel of the ordinary search | `listed-means` |
| The stream is the ordinary search's: answers, order and status. No premise | `scope-search`, `in-scope-right`; decoded: `scope-decoded` |
| Every pair has the search's whole trace | `scope-states` |
| The same for any way to note down decisions that notes all keys of the second tree | `joining-right` |

**The fallback is the ordinary search of the first success.** It's part of the same equation, so there is no point where the two ways could differ.

## 4. Measurements

Medians of seven interleaved rounds after a warm-up. The tables give ms for one request. Short requests are repeated in a run, and I took off about 4 ms for the program's start. `recorded/` has ranges, allocation and all samples.

**All answers.** The client tosses a coin at every pair, unless said otherwise.

| Trees | Stream of the whole | Search at each success | CA23R, one check | CA23R, check each time | This step | A record for each success | First success from its record too | CA24N, then the client |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `captured 40` | 156 | 172 | 136 | 240 | 51 | 187 | 47 | 64 |
| client always fails | 157 | 123 | 141 | 229 | 29 | 125 | 28 | 27 |
| `common-first 5` | 38 | 24 | 27 | 25 | 18 | 27 | 19 | 30 |
| `common-last 5` | 36 | 28 | 24 | 23 | 26 | 33 | 31 | 86 |
| `triangle 60` | 22 | 19 | 24 | 52 | 48 | 35 | 43 | 53 |
| `loose 40` | 239 | 228 | 45 | 63 | 49 | 198 | 52 | 68 |
| `more-each-time 8` | 1.9 | 2.0 | 1.7 | 1.6 | 1.8 | 2.1 | 1.7 | 2.3 |

**The first answer.** The first five of these ways take less than 0.05 ms everywhere, and so does a record for each success.

| Trees | First success from its record too | CA24N, then the client |
| --- | ---: | ---: |
| `captured 40` | 5.3 | 22 |
| `common-last 5` | 0.5 | 19 |
| `triangle 60` | 23 | 45 |
| `loose 40` | 7.7 | 8.6 |

- **The ordinary first success is worth keeping.** It costs nothing measurable when all answers are wanted, and saves up to 23 ms for the first one.
- **If the client goes on only from the last first number,** the first answer of `captured 40` takes 6.3 ms here and 10.5 with the search. The records pay before an answer is seen.
- **The spread is up to a third** around the medians. The differences in `common-first`, `common-last` and `more-each-time` are mostly within it.

**Counted in the compiled program,** all answers with the failing client:

| Trees | Nodes of the second tree searched, ordinary | Read into records | Comparisons of keys, ordinary | This step |
| --- | ---: | ---: | ---: | ---: |
| `captured 12` | 2,001 | 259 | 86,172 | 39,093 |
| `common-first 3` | 1,152 | 144 | 10,335 | 3,309 |
| `common-last 3` | 1,152 | 1,134 | 9,055 | 7,580 |
| `triangle 12` | 259 | 233 | 7,912 | 20,799 |

**Why the triangle is dear:** about 8,600 of its comparisons ask whether a key belongs to the second tree. With every decision noted down unasked there are 12,186. The rest comes from making and reading records that serve once.

**Memory.** With `captured 40` this step holds 0.45 MB of live data at most, sampled at frequent collections. The search at each success holds 0.25, the stream of the whole tree 5.1, and CA24N with the client after it 1.2.

## 5. Controls

**Closed cases by `refl`,** with results written by hand: two successes with one record and their own ways, a key that both trees read, common keys early and late, the last unit of fuel, a failing client with a cut and without, and a decision of the caller.

**Two wrong ways.** `notes-matter`: a record that doesn't know a shared decision gives a pair that contradicts it. `half-is-wrong`: a client that isn't told the second tree's decisions finds twice as many answers when it reads those keys again.

**Four refused files,** each with an accepted twin: `WayOfAnother`, `FuelOfTheRecord`, `KeyForgotten`, `FailureHidesCut`.

**The compiled programs** agreed with an account in Python on 61,742 requests, 20 of them with results written by hand. The account lists ways and joins them, and doesn't search.

**Four wrong programs,** all noticed:

| Wrong | Requests that differ |
| --- | ---: |
| no decision is noted down | 809 |
| the client gets the fuel of the whole | 541 |
| the client gets the caller's decisions only | 1,260 |
| a cut before a pair is forgotten | 202 |

The third one is why there is a client that searches the pair again. A coin of its own can't tell the pair's decisions.

## 6. Limits

- **The step doesn't know in advance which case it has.** A caller who knows that every decision is shared should use the search.
- **"The first success" isn't "the first answer".** If the client can't go on from the first success, records are made before an answer is seen, as the review said of CA23R. CA25O's waiting could be put in front, and that isn't done here.
- **Records can't be shared across the first tree's branches.** For common keys at the end CA24N's store would find them again. It isn't joined to the client here.
- **CA21N's source verdict isn't used.** If it says yes, CA23R's client needs no notes at all.
- **One host, one build.** Agda 2.8.0.2 of the study's pin with its GHC and Agda's own flags, four processors. Time is measured and not proved.

## 7. Recommendation

1. **Use this client where the source verdict says no** and the shared draws are made first, as in `captured`.
2. **Keep the ordinary first success.**
3. **Don't make it the default for dependent draws** like `triangle`. A cheap rule to tell the two apart, from the source term, would be a useful next step.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca25p/run.py check'`, and `measure 7 raw.csv`, `memory`, `count`, `fault`. Each takes three to ten minutes.
- The audit: `agda/caf2/run.sh roots $(cat agda/ca25p/roots.txt)`. Inventory: `agda/caf3/inventory/CA25P.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=89dd143eadc037bc80fc0351739eb2619116ef57 agda/scripts/check.sh`.
- Trusted: Agda and GHC of the pin, `Agda.Builtin.Strict` in the measured program only, and the driver's one postulate for input and output.
