# Report: step CA10C (what the baseline search costs)

24 December 2026 · Claude for Timothy Barbour · Brief [TASK-CA10C](../TASK-CA10C.md) · Trace [`doc/trace/CA10C.md`](../trace/CA10C.md) · Base `e9da3fd` · Sources [`agda/clients/CA10C/`](../../agda/clients/CA10C), [`agda/test/refused/CA10C/`](../../agda/test/refused/CA10C), [`agda/ca10c/`](../../agda/ca10c)

## 1. Answer

**The review's suspect is confirmed for this workload.** At `upTo 1500` the lookups in the list of decisions take 97% of the processor time, 5.8 of 6.0 seconds. The time goes into comparing equal bits of identifiers. The number of those bits grows with the cube of the number of choices, and so does the time.

- **The three formulae hold**, and are now theorems about the generated query, for every number and every fuel. GHC's profiler counts the same calls in the program without our counters: 71,999,800 at 600.
- **Changing only the overlap of the identifiers changes the time as predicted.** With a quarter of the calls the lookups take 24% of the time. With 0.2% of them they take 0.6%.
- **Printing, adding up and collecting garbage are small.** The query without its lookups takes 0.18 s at 1500.
- **The count alone doesn't fix the time.** The same comparisons take four times as long at 900 when each identifier is a list of its own, which is not how the query makes them.
- **The first answer costs as much as all of them**: 5.3 s at 1500, and under 10 ms, the whole program's start included, with a `join` that waits.

This says what the cost is for one long chain. It doesn't say what another store would gain, which is CA10D's question, or how often real programs have such chains.

## 2. The counts

`Count` writes the lookup and the search again, with three counters: bindings compared with, equal bits passed over, and comparisons ended. The calls of `sameID` are the sum of the last two.

**Forgetting the counters gives the original functions** (`Projection`): `same-comparison`, `same-lookup` and `same-search` hold for all identifiers, stores, trees and fuels, so on cuts too.

**The query's tree is a chain of the words `01…010`** (`Formula.query-chain`). The recurrence is compared with the generated `upToᴸ` by `refl`, and isn't a premise.

**The cost is known for every number and fuel** (`query-cost`). A finished search makes one lookup for each choice. A cut at fuel f makes f + 1, since the last choice is looked up before the search sees that there is no fuel (`cut-lookups`). For m lookups the counts are those of the review, stated without division (`bindings-closed`, `bits-closed`, `calls-closed`):

- m(m−1)/2 bindings, and as many ends,
- m(m−1)(2m−1)/6 equal bits,
- (m³−m)/3 calls of `sameID`.

| `upTo n`, fuel | Bindings | Equal bits | Calls | Counted by |
| --- | ---: | ---: | ---: | --- |
| 0, 0 and 1, 1 | 0 | 0 | 0 | model, enumeration |
| 6, 2 (a cut) | 3 | 5 | 8 | model, enumeration |
| 6, 6 | 15 | 55 | 70 | model, enumeration |
| 300, 300 | 44,850 | 8,955,050 | 8,999,900 | model, enumeration, profiler |
| 600, 300 (a cut) | 45,150 | 9,045,050 | 9,090,200 | enumeration, profiler |
| 600, 600 | 179,700 | 71,820,100 | 71,999,800 | model, enumeration, profiler |
| 1500, 1500 | 1,124,250 | 1,123,875,250 | 1,124,999,500 | enumeration |

"Enumeration" is [`counts.py`](../../agda/ca10c/counts.py), which makes the words from their description and shares nothing with the Agda code. "Profiler" is GHC's count of entries to the runtime's own `sameID`. The compiled model ran up to 300 in the check. We ran it once at 600, where it held 9 GB of unfinished counters, and stopped there. The theorem covers the rest.

**A count that knew only the depth would fail.** `Examples` has a repeated identifier found at the far end of the store, one found at the near end, and chains whose words have equal lengths and different overlaps: 14, 4 and 2 equal bits for 4 choices. Three files must be refused: the depth formula for another family (`DepthModel`), a cut without its last lookup (`CutWithoutLookup`), and the freshness of a repeated identifier (`RepeatedIsNotFresh`).

## 3. Where the time goes

Third run: medians of seven interleaved samples, processor seconds, with the range in brackets. The program's start takes 0.006 s and is included.

| n = fuel | Baseline, all values | The same without lookups | Difference | ns for a call of `sameID` |
| ---: | --- | --- | ---: | ---: |
| 0, 1 | 0.006 | 0.005 | | |
| 100 | 0.008 (0.006 to 0.009) | 0.005 | 0.002 | |
| 300 | 0.052 (0.049 to 0.067) | 0.007 | 0.045 | 5.0 |
| 600 | 0.428 (0.300 to 0.553) | 0.024 | 0.404 | 5.6 |
| 900 | 1.336 (1.167 to 1.603) | 0.059 | 1.277 | 5.3 |
| 1200 | 3.726 (2.987 to 3.953) | 0.122 | 3.604 | 6.3 |
| 1500 | 5.992 (5.360 to 6.354) | 0.179 (0.149 to 0.229) | 5.814 | 5.2 |

The time for a call stays level while the calls grow 125 times. "Without lookups" searches the same generated tree and takes every choice for an open one. This is proved to give the chain's outcome (`Fresh.unlooked-outcome`), and is wrong for a tree that repeats an identifier (`Examples`). It is a control and no proposal.

**What is asked of the result hardly matters.** At 1500:

| | Processor seconds | Allocated |
| --- | --- | ---: |
| Status alone | 6.17 (5.44 to 7.60) | 47 MB |
| Status and number of answers | 5.99 (5.31 to 7.28) | 47 MB |
| Also the sum of the values | 5.99 (5.36 to 6.35) | 103 MB |
| Printed in full | 5.73 (5.38 to 7.47) | 122 MB |
| Printed in full by CA8's own client | 6.15 (5.59 to 6.84) | 122 MB |
| Control: only the numerals of the answers, observed one after another | 0.039 (0.028 to 0.046) | 101 MB |
| Control: the numbers listed directly, no tree | 0.005 (0.005 to 0.007) | 0.4 MB |

The differences between the first five are within the spread. Printing costs less than we can measure here.

**Fuel changes the time as it changes the count.** At 1500, half the fuel leaves 12.5% of the calls and takes 0.82 s, 14% of the time. Twice the fuel changes nothing. With fuel 0 no time can be measured: the one lookup is in an empty store.

**The profile agrees.** At 600 it puts 97 to 99% of the time in `sameID`, which allocates nothing. Profiling changes what GHC optimises, so we use it for the counts and the order of the costs, and not for times.

**Allocation and live data come from elsewhere.** The baseline and the control without lookups allocate the same at 1500 (102.9 and 102.8 MB) and keep the same alive (27 MB). It is the answers and their tree, and not the store.

## 4. Changing the overlap alone

`nested` makes chains whose identifiers are laid out in memory as the query's are: each is two bits before the one above it, which it shares. The three families differ in those bits. At each depth the lengths are equal, and at each fuel the ordered outcome is the same, which `Fresh.nested-outcome` proves for any choice of bits. No identifier occurs twice, because all lengths differ. The time to make the identifiers is in both runs of each pair, and is 0.03 s at 1500.

The prediction has one constant, 5.46 ns for a call, from the first family at 900. The script prints the predictions before it runs what they are about. "Measured" is the time with lookups less that without.

| Family | Calls at 1500 | Predicted | Measured | At 600, 900, 1200: measured / predicted |
| --- | ---: | ---: | ---: | --- |
| The query itself | 1,124,999,500 | 6.14 s | 5.81 s | 1.03, 0.96, 1.15 |
| `g`: the query's words | 1,124,999,500 | 6.14 s | 5.73 s | 0.83, 0.83, 0.92 |
| `m`: other bits at each 400th step | 283,040,200 | 1.55 s | 1.39 s | 0.85, 0.80, 0.84 |
| `r`: bits that look random | 2,488,861 | 0.014 s | 0.032 s | 1.05, 2.09, 2.07 |

`r` takes twice its prediction. Its calls are nearly all first calls of a comparison, and those include fetching the next binding. We expected this, but didn't predict the factor.

## 5. Two predictions that failed

The runs and their predictions are in the order of the commits. The trace has the details.

**The layout of the identifiers matters as much as their number.** Our first families made each word a list of its own. That is n² cells in place of 2n + 1. The query's own words then took 3.1 times the predicted time at 600, 3.9 times at 900, and 5.4 times the query's own at 1500 (first run). The words together outgrow the processor's 2 MB second-level cache at about 290 choices. That is the likely cause, but we have no cache counters to show it. We expected no difference below that size. At 100 choices there was none to see, but at 300, just past it, they already took 2.6 times the prediction.

**Unfinished cells matter too.** In the second run `g` took 1.7 times as long as the query, with equal counts. `nested` took its two bits with `fst` and `snd`, which leaves a computation in each cell. Written as finished bits, the difference is gone. The likely cause is the extra pointer that GHC leaves behind until a garbage collection.

**What follows for CA10D.** A comparison of stores needs the same identifiers, made in the same way, on both sides. A count of comparisons doesn't settle a speedup by itself.

## 6. The first answer

CA10B found that asking for the first answer or the status runs the whole search, and the coordinator asked us to put a cost to it. The compiled `join` takes both outcomes apart before it gives one. `Postponed` has a `join` that takes the parts when they are asked for. To Agda they are equal by `refl`, and `same-search` proves the two searches equal.

Medians of seven, processor seconds, and live data in brackets:

| | The runtime's `join` | The `join` that waits |
| --- | --- | --- |
| `upTo 1500`, first answer | 5.31 (27 MB) | 0.005 (0.1 MB) |
| `upTo 1500`, status | 5.30 (27 MB) | 4.98 (0.2 MB) |
| `upTo 1500`, all values | 5.24 (27 MB) | 5.28 (26 MB) |
| `upTo 1500`, fuel 750, first answer | 0.69 (11 MB) | 0.005 (0.1 MB) |

So laziness saves none of the lookups today. A client that stops early would gain everything after the point where it stops, and one that wants all answers would gain nothing. This is separate from the store: a waiting `join` leaves the cubic cost of a full search as it is.

## 7. What would show this to be wrong

- `r` taking a time like that of `g`. It took 0.6% of it.
- The query without lookups taking a time like the baseline's. It took 3%.
- The profiler counting other calls than the formulae. They are equal, on a cut too.
- A level time for each call failing at larger sizes. We measured up to 1500 only.

## 8. Limits

- **One machine and one compiler**: a shared virtual machine, Intel Xeon at 2.10 GHz, 4 cores, Agda 2.8.0.2, GHC 9.12.4 with `-O`. Samples lie between 30% below and 43% above their medians. So we claim shares and growth, and no small differences.
- **One shape of tree**: a chain in which each left branch ends. The theorem about costs is about `upTo`. Trees that branch on both sides are only in the examples.
- **Source calls aren't machine work.** The model counts calls of the definitions. The profiler confirms them for this program and compiler.
- **Peak memory.** We report what GHC's runtime says it held. The operating system's figure counts the measuring script as well: the same run showed 64 MB under a small script and 309 MB under a large one. The first run's file still has that column (`resident`), and we don't use it. For CA8's client at 1500 the runtime itself reports 61 MB, so CA8's 62 MB is about right for that run, though the way it was read is not safe.
- **The first and second runs** used families that we then replaced or repaired. Their samples are kept, and only section 5 uses them.
- **Trusted, and not proved**: Agda's checker and GHC backend, GHC and its profiler, the one postulated input and output function, and the scripts. No run was censored. The limits were 120 s of processor time and 4 GB of heap.

## 9. Assurance and upkeep

All nine checked modules are `--safe --cubical-compatible`. `run.sh closure` asks Agda for each one's dependencies: between 3 and 24 modules of ours, all with those options, and otherwise builtins alone. Five modules reach the generator, and so `Agda.Builtin.Reflection`, `String`, `Char`, `Word`, `Float` and `Int`. Nothing is postulated in what they reach. No proof is compiled into the measured program, which `run.sh check` tests.

The proofs are about 510 lines. 120 of them are a small decision procedure for polynomials, which only the closed formulae need. If the generator placed supplies differently, `generated-chain` would be refused first.

## 10. Reproducing this

```
agda/scripts/check.sh                          # the study's whole check
agda/ca10c/run.sh check                        # 3,337 runs against the enumeration, 2 minutes
agda/ca10c/run.sh closure
agda/ca10c/run.sh profile                      # 1 minute
agda/ca10c/run.sh measure 7 samples.csv        # 13 minutes, with nothing else running
agda/ca10c/run.sh later 7 later.csv            # 8 minutes
python3 agda/ca10c/counts.py                   # the counts alone, without Agda
```

Every sample and each script's output are in [`agda/ca10c/recorded/`](../../agda/ca10c/recorded). The first run is of commit `5096822`, the second of `e53c7f8` with the memory column corrected, and the third, with `later` and `profile`, of `d388f10`. The tested head and its CI run are named in the pull request.

## 11. Recommendation

1. **Take the lookup as the target in CA10D**, for workloads with long chains of choices. On this one a store that made lookups free would save 97% at 1500, 94% at 600, and nothing that matters below 100.
2. **Compare stores on identifiers made as the generator makes them**, with `without-store` as the bound on what any store can gain.
3. **Consider the waiting `join` separately**, for clients that stop early. It is a change of one line to the shared runtime, whose proofs would have to be replayed. That is for the coordinator and Tim.
4. **Draw nothing from this about whether Agda is a viable host.** It is one chain. CA10F's workload is the next evidence.
