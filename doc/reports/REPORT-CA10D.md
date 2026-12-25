# Report: step CA10D (a persistent decision trie)

24 December 2026 · Claude for Timothy Barbour · Brief [TASK-CA10D](../TASK-CA10D.md) · Trace [`doc/trace/CA10D.md`](../trace/CA10D.md) · Base `e9da3fd` · Sources [`agda/clients/CA10D/`](../../agda/clients/CA10D), [`agda/test/refused/CA10D/`](../../agda/test/refused/CA10D), [`agda/ca10d/`](../../agda/ca10d)

## 1. Answer

**A search that keeps its decisions in a binary trie returns the same outcome as today's search, and is far faster on long chains of choices.** The same answers come in the same order with the same status, for every tree and every fuel, so also where the search is cut. This is `same-outcome`, proved in the core. On `upTo 1500` the median falls from 8.2 to 0.21 seconds.

| | List (today) | Trie |
| --- | --- | --- |
| `upTo 600` | 0.46 s | 0.034 s |
| `upTo 1500` | 8.2 s | 0.21 s |
| Up to 17 choices on a path, all paths searched | equal within the variation | equal within the variation |
| 3 choices in a call 100 000 deep | 0.017 s | **0.029 s, slower** |
| Allocated on `upTo 1500` | 109 MB | **270 MB, more** |
| Peak live memory there | 25 MB | 22 MB |

**Recommendation:** adopt it for searches with hundreds of choices on one path, once CA10F's workload with sharing confirms the gain. Keep the list as the reference that the theorems speak of. It gains nothing on shallow searches. Whether the store in use changes is Tim's decision.

## 2. The trie and the theorem

`Trie.agda` is all that runs. A node holds an optional value and two subtrees, and a key is the actual list of bits, so the empty key has the root. `put` copies the nodes on the way to the key and shares the rest. What lies below the key stays.

- **`at-put`**: after `put i v`, the lookup of `j` gives `v` if the runtime's own `sameID j i` says so, and the old value otherwise. No premise on the keys is needed.
- **`_≃_`** relates a trie and a list when all lookups are equal.
- **`left-successor` and `right-successor`**: at an open choice each side's new state is related to the list's for that side. Each is proved from the parent's relation alone, and neither from the other. This is the independence of siblings that a theorem about sequential clients leaves open.
- **`agrees`**: related states give equal outcomes. **`same-outcome`**: `searchᵗ n x ≡ search n [] x`. `searchᵗ` works on the existing `Tree`, so it can stand where `search n []` does.

`Reader` carries CA8's evidence along that equality. `reader` gives the derivation behind a position, `reader-once` says that two positions never share one, and `certifiedᵗ` is CA8's whole certificate for its queries. Nothing about positions is proved again.

## 3. The contract, and unions

`Store.tries-lawful` proves CA9B's three laws, for values of any type. So `as-lists` instantiates CA9B's client theorem. `≃→agree` and `agree→≃` show that the relation of the search is CA9B's relation.

The argument of `JointStores` holds with the trie:

| Statement | Needs compatible sides? |
| --- | --- |
| `at-union`: the left side counts where both have a value | no |
| `union-comm`, `either-side`: the sides may be exchanged | yes |
| `behind-is-fine`: a decision may be put behind the others | yes, with what is there |

**The control:** `yes` and `no` decide one key in opposite ways. `sides-differ`, `behind-differs` and `one-lookup-tells` refute all three without the premise.

## 4. Controls

| Case | Result |
| --- | --- |
| Empty key, a key that begins another, in both orders of insertion | Both values are kept (`root-keeps-below`, `both-there`). In this case the two orders build one trie |
| Shadowing | The newest value counts |
| A choice that comes again on both sides of itself | Each side follows its own decision (`revisited`) |
| One choice below both sides of another | Four answers (`independent`) |
| **A mutant that hands the left side's state to the right side** | It loses answer 2 of 0, 1, 2, 3 and still says `exhausted` (`leaking-loses`) |
| A mutant that drops what is below the key | It loses the longer key, if that came first (`dropping-loses`) |

**The leaking mutant is right on `upTo`** and on a choice that comes again (`leaking-unseen`), since nothing is chosen on the left sides there. So agreement on the main benchmark would not have shown the fault.

Refused, each with an accepted twin: `LeakingSibling`, `DroppedDescendants`, `ConflictingAppend`, and `CrossedSuccessor`, which relates one side's trie to the other side's list.

## 5. Costs

**Counts of the definitions**, for `upTo n` with fuel `n`. `CA10D.Workloads.count` walks the search with both states. The compiled count at 600 gives the numbers of the [review](../REVIEW-AGDA-THROUGH-451.md), section 3, from an independent definition.

| | Formula | n = 600 |
| --- | --- | ---: |
| Bindings that the list scans | n(n−1)/2 | 179 700 |
| Calls of `sameID` | (n³−n)/3 | 71 999 800 |
| Nodes and leaves that the trie visits | n² | 360 000 |
| Nodes that `put` copies, if all are needed | 2n(n+1) | 721 200 |

The formulas for the trie are read off the definitions and checked at 9 and 600. They aren't proved. Half of the copies are for left sides that look nothing up, and a lazy program never makes those.

**Measured**, with `agda/ca10d/run.sh measure 5`: Intel Xeon at 2.10 GHz, four cores, nothing else running. Five samples of each request on each store, interleaved, after one round that isn't counted. The limits were 60 seconds and 4 GB, and no run reached them. The first version of the script compared status and answers in order between the stores, but not for the four requests that make many small searches (the row "2 choices" is one). Codex found this in review. The script now compares them too, search by search, and stops if two timed runs of a request print different things. Both stores agree on all 21 requests. The figures below are from the run before that change, which leaves the measured code alone; a run after it, with one sample, gave the same allocation and the same picture. Elapsed seconds are median (range). Processor time was the same within a hundredth of a second, or 0.02 on the longest run.

| Request | List | Trie | Allocated, MB | Peak live, MB |
| --- | --- | --- | --- | --- |
| nothing to search (`upTo 0`) | 0.006 (0.005–0.006) | 0.005 (0.004–0.006) | 0.1 / 0.1 | 0.05 / 0.05 |
| `upTo 100` | 0.008 (0.006–0.008) | 0.005 (0.004–0.006) | 0.5 / 1.2 | 0.05 / 0.05 |
| `upTo 300` | 0.074 (0.059–0.080) | 0.013 (0.010–0.014) | 2.8 / 9.3 | 0.05 / 0.05 |
| `upTo 600` | 0.463 (0.433–0.569) | 0.034 (0.025–0.037) | 15.5 / 41.4 | 0.05 / 3.4 |
| `upTo 900` | 1.57 (1.47–1.93) | 0.079 (0.067–0.082) | 39 / 97 | 7.5 / 8.6 |
| `upTo 1200` | 3.90 (3.40–4.26) | 0.121 (0.108–0.154) | 69 / 173 | 15.0 / 10.8 |
| `upTo 1500` | 8.17 (6.99–8.73) | 0.207 (0.167–0.235) | 109 / 270 | 24.9 / 22.0 |
| `upTo 600`, fuel 300 (cut) | 0.086 (0.065–0.093) | 0.023 (0.018–0.024) | 8.4 / 14.9 | 0.05 / 2.8 |
| `upTo 600`, fuel 1200 | 0.500 (0.448–0.566) | 0.036 (0.024–0.037) | 15.5 / 41.4 | 0.05 / 3.4 |
| 2 choices, all paths, 50 000 searches | 0.058 (0.041–0.061) | 0.058 (0.040–0.062) | 121 / 121 | 5.6 / 5.6 |
| 14 choices, all paths | 0.025 (0.021–0.026) | 0.019 (0.019–0.023) | 18.6 / 21.5 | 1.8 / 1.8 |
| 17 choices, all paths | 0.236 (0.172–0.252) | 0.205 (0.153–0.230) | 159 / 184 | 13.7 / 15.2 |
| 14 choices, in a call 1000 deep | 0.028 (0.023–0.031) | 0.021 (0.017–0.025) | 18.7 / 23.4 | 1.8 / 2.2 |
| **3 choices, in a call 100 000 deep** | 0.017 (0.014–0.017) | 0.029 (0.022–0.031) | 8.9 / 21.7 | 0.05 / 6.5 |
| 300 choices, then the first one 3000 times | 0.068 (0.061–0.078) | 0.009 (0.008–0.010) | 0.5 / 6.9 | 0.05 / 0.05 |

These rows only force the answers (status, number and sum). With all answers printed, `upTo 1500` takes 7.9 and 0.23 seconds, so printing isn't the bottleneck for either store. The script prints more rows than are shown here, and none of the others favours the list beyond the variation.

- **Where the trie loses:** few choices whose identities are very long. A list compares two such keys only until they differ, while `put` copies a path as long as the key. A trie with compressed paths would avoid this. We didn't build one.
- **Allocation isn't retention.** The trie allocates 2.5 times as much on `upTo 1500` and keeps no more alive. We first wrote that at 600 the list's peak is negligible while the trie keeps 3.4 MB. **That contrast is withdrawn:** looked at more often, on CA10J's program, both keep about 4.4 MB (step [CA11I](REPORT-CA11I.md)).
- **"Peak live" is a lower bound.** It is what the collector saw at its major collections, and small runs have none that matter.
- **Our list timings are slower than CA8's** (8.2 seconds against 5.1 at 1500), on another machine of the same model name. Compare within this table only.
- **Startup, reading and output** together are the first row, 5 to 6 ms.

## 6. Proof cost

Six modules, 538 lines. The code that runs is 49 lines, the agreement 86. With what they import already checked, each module takes at most 4 seconds, and `Agreement` half a second. `Reader` also needs CA8's proofs, which take about two minutes from clean.

A change of `search` needs the same change in `searchFrom` and `agrees`. A new case would add a case to each.

## 7. Trust and limits

- **All of it is in the core.** We made a dependency graph for each of the six roots. Every project module in them (5 for `Agreement`, 12 for `Store`, 37 for `Reader`) has exactly the options `--safe --cubical-compatible`. All other imports are Agda's builtins. No Cubical module is reached.
- **Assumed:** nothing beyond that mode. The driver has one postulate, for input and output, outside the verified modules.
- **Trusted for the timings and the runs:** Agda's GHC backend with its default flags, GHC, the parsing of requests, and the scripts. The driver isn't in CI.
- **The counts aren't proved** to describe the search. `count` has the same cases, by inspection.
- **One hand-written expectation was wrong.** For three searches from the numbers 2, 1 and 0 we had first written the sum 9. It is 15, from the answers 4, 5, 2, 3, 0 and 1.
- **Workloads:** `upTo` and three trees written by hand. None is a program with sharing. That is CA10F's part.

## 8. To repeat

```text
agda/scripts/check.sh             # the study's check: modules and refusals of this step included
agda/ca10d/run.sh                 # compile the driver, 38 runs against expected.txt, one minute
agda/ca10d/run.sh measure 5       # the same, then section 5, four minutes; needs python3
```

Run on the Agda files of this PR over `e9da3fd`, with Agda 2.8.0.2, cubical 0.9 and GHC 9.12.4. The part `modules` of the study's check accepts 104 files and confirms 82 refusals, of which 6 and 4 are this step's. Its other four parts read none of these files; their result is in the PR's CI run.
