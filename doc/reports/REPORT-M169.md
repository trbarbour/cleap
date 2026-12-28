# Report: step M169 (replay and coverage through edits)

28 December 2026 · brief: `doc/TASK-LEAN-AFTER-1258.md`, M169 (PR 1314) · base: main be9e3a710e05983cd126d2d6187236abf04083e6, Lean 4.36.0 · theory: `Cleap/Bridge/M169Rescue.lean` · tests: `Cleap/Tests/M169Tests.lean` · measurement: `scripts/m169` · trace: `doc/trace/M169.md`

**Evidence that an edit would take can be worked out again at that point, from the two or three rows that were named. This closes nearly every gap between step M160's `kept` and `shared`, but it costs too much time to be recommended. `kept` stays the way to
take where each "no solution" must be replayed. The large loss is elsewhere: the search itself misses 42% of the moments without a solution, and no memory between edits can change that.**

- **The 121 and the 784 are losses at one edit each**, 39 and 194 places. Both ways knew the contradiction just before. 33 and 151 of these are in the streams that rewrite rows in other numbers, at an edit that makes a row weaker.
- **The fallback.** Used only if a new run shows nothing (`spare`), it knows all that `kept` knows in these streams, and `shared` knows 28 moments that it doesn't, instead of 121. It takes 1.07 of the time of `kept` if nobody asks, 1.04 if someone always does, and up to 1.27 in one set. The rule was 1.02.
- **One run without any memory can always show a derivation, at no extra cost.** The 223 earlier gaps are closed, 582 with all kinds of streams, and it is 1 to 12% faster than step M53 with step M142's derivation. **This one meets all its rules.**
- **Missed answers:** of 459,484 moments without a solution `kept` misses 196,670 if nobody asks, `spare` 195,052. I had expected half.
- **Why:** in 93% of what a new run misses, it stops at the first condition on remainders. 97% of these have no solution in fractions either, so nothing about remainders is needed to see it. Taking out the first unknown as well, which I tried next, finds only 7% of the
  missed ones and takes up to 22% longer.

No rule, table, command or default is changed.

## 1. Where the two ways part

"Before" says what each had just before the edit. Step M160's streams, all kinds and rates.

| `shared` knows, `kept` doesn't: 121 moments, 39 places | moments | places |
| --- | ---: | ---: |
| `recast`, a row gets weaker; `shared` had both kinds of evidence, `kept` a derivation | 95 | 31 |
| the same; `kept`, or `shared`, had only names | 8 | 2 |
| `recast`, a row is rewritten | 6 | 2 |
| `edit`, another coefficient, or a weaker row | 10 | 3 |
| `seeds`, a weaker row | 2 | 1 |

| `kept` knows, `shared` doesn't: 784 moments, 194 places | moments | places |
| --- | ---: | ---: |
| `recast`, a row gets weaker; **`kept` had a derivation, `shared` only names** | 606 | 140 |
| the same; `shared` had both | 42 | 11 |
| `recast`, a row is rewritten | 56 | 11 |
| `edit`: another coefficient, a weaker row | 41 | 7 |
| `turns`: a row replaced, dropped or weaker | 39 | 25 |

**The 606 are the gap of step M151 again.** Names outlived the search there, `shared` found no derivation, and kept only the names. Names have to go as soon as a row gets weaker. A derivation may survive, because it often doesn't use all of a row.
The 121 have no such reason: both had a derivation, about other rows, and the edit hit one of them.

## 2. The fallback

When a row gets weaker and nothing stays, the evidence is worked out again: step M53 runs on the few old rows that were named, and then on the same rows as they stood just before the edit. Each derivation is tried with the new row in its place, by step
M23's check. If a named row is taken away there is no fallback.

| Theorem | |
| --- | --- |
| `anew_names` | on the named rows the search always gives a derivation, by step M160's `named_show` |
| **`always`** | whoever asks and is told that there is no solution gets a derivation, whenever the fallback is used |
| **`knows_more`** | **from the same state** nothing is lost that step M160 keeps or finds |
| `turn_never` | without the fallback it is step M160's `kept`, by definition |
| `asks_nothing`, `State.sound`, `State.excl_term` | as in step M160 |
| **`once_always`** | **without any memory: each contradiction that a run shows has a derivation** |

`knows_more` doesn't compare two whole streams, since after some edits their states can differ. `early` does lose 14 moments that `kept` knows. `spare` loses none in what was measured, but that isn't proved.

| Design choice | Instead of | Why |
| --- | --- | --- |
| Work it out only where it would be lost | a derivation from the start (`how`), or both kinds of evidence | it is wanted at one moment, and this costs nothing at the others |
| Try the new row by the check | a rule for which weaker rows are harmless | the check is there and is exact for a derivation |
| Two sources, the old rows and those of the moment | one | `second_source` needs the second |
| `When` as a parameter: never, before the new run, after it | three programs | one proof for all, and `kept` is one of its values |
| A result of `rescue` is a `Proof` for the new rows | a yes or no | a fallback without evidence can't be written |

## 3. The cases of the brief

All of this is run by the kernel.

| Case | Test |
| --- | --- |
| names go before anyone asks; the fallback has a derivation for the weaker row | `names_go` |
| a new search shows nothing there | `search_fails` |
| a derivation goes although someone asks each time | `held` |
| the old rows aren't enough, those of the moment are | `second_source` |
| one run beside a condition on remainders | `one_run` |
| **adverse:** a named row goes; a row gets too weak | `gone` |
| **adverse:** a row about fewer unknowns | `narrow` |
| **adverse:** rows with a solution; nobody asks | `one_run_none` |
| **an importing client:** the original term has no value, from the derivation of the fallback alone | `client` |

## 4. The measurement

Step M160's streams byte for byte, and a new set, `unseen`, that no trial had used. 4,483 requests in ten sets, twelve ways, compiled code, median of five, two whole runs. A replay by the reader is inside the time. The program had been tried on 450 streams before
the protocol was written, which says so. **What is true is said by Z3**, outside the kernel: solutions are checked, that there is none is not. Lean uses none of it.

### Missed answers and missing derivations, separately

All kinds, 685,899 moments. 226,415 have a solution and no way ever says otherwise. In the other 459,484:

| | `fresh` | `shared` | **`kept`** | `rebuilt` | **`early`** | **`spare`** | `once` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| never asked: missed | 214,419 | 196,670 | 196,670 | 196,670 | 195,018 | 195,052 | 214,419 |
| at 10%: missed | 214,419 | 196,128 | 195,671 | 196,670 | 194,990 | 195,003 | 214,419 |
| always: missed | 214,419 | 195,398 | 195,087 | 196,670 | 194,942 | 194,949 | 214,419 |
| at 10%: asked and known, **no derivation** | 58 | 441 | **0** | **0** | **0** | **0** | **0** |
| always: known, **no derivation** | 524 | 3,575 | **0** | **0** | **0** | **0** | **0** |

- **Of what at least one way knows**, `kept` misses 1,700 of 264,514 if nobody asks and 189 always. `spare` misses 82 and 51.
- **Both kinds of gap against `shared` shrink:** `shared` knows 35 moments that `spare` doesn't, against 137 for `kept`. In step M160's sets it is 28 against 121. The other way round `spare` knows 3,227 more.
- In the set `unseen` it is the same picture: 26,679 missed by `kept` if nobody asks, 26,411 by `spare`.

### Time

`fresh` = 1, second run. `turns`, `seeds` and `edit` together, then `recast` by itself:

| Someone asks | `shared` | **`kept`** | `rebuilt` | **`early`** | **`spare`** | **`once`** |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| never | 0.64 | 0.65 | 0.64 | 0.73 | 0.70 | 0.99 |
| at 10% of the moments | 0.65 | 0.66 | 0.66 | 0.72 | 0.70 | 0.98 |
| always | 0.49 | 0.50 | 0.72 | 0.53 | 0.52 | **0.88** |
| `recast`: never | 0.56 | 0.57 | 0.56 | 0.62 | 0.60 | 0.99 |
| `recast`: at 10% | 0.60 | 0.59 | 0.61 | 0.63 | 0.61 | 0.98 |
| `recast`: always | 0.49 | 0.51 | 0.79 | 0.54 | 0.52 | 0.85 |

- **Against `kept`:** `spare` 1.07, 1.06 and 1.04, `early` 1.12, 1.09 and 1.07. Most of it is in `turns`, where a weaker row often does have a solution and all that work is for nothing.
- **`early` was meant to save the new run and doesn't pay.** It succeeds too seldom. `spare` is faster by 3% at every rate.
- **Largest loss in one stream:** 0.34 ms for `kept`, 0.38 for `early`, 0.32 for `spare` and 0.90 for `once`, all against `fresh`; 0.38 ms for `spare` against `kept`. No loss is near 100 ms.

### Memory

KB for a contradiction, smallest to largest of the ten sets, second run:

| | start, nobody asked | start, asked | after 16 edits, not asked | after 16, asked |
| --- | --- | --- | --- | --- |
| `shared` | 0.35 to 0.61 | 1.14 to 1.59 | 0.29 to 0.96 | 1.26 to 2.11 |
| **`kept`** | 0.30 to 0.56 | 0.88 to 1.34 | 0.29 to 0.97 | 0.92 to 1.41 |
| **`early`** | 0.30 to 0.56 | 0.86 to 1.34 | 0.61 to 0.97 | 0.90 to 1.40 |
| **`spare`** | 0.30 to 0.56 | 0.88 to 1.35 | 0.32 to 0.72 | 0.92 to 1.44 |

Where nobody asks, a derivation from the fallback takes the place of names, which are smaller. Some of the ratios are above 2, all sizes stay below 2.2 KB.

## 5. Where the missed answers are

This began as a second question, with its own rules, written after the first run and before anything was run for it. Since step M125 all unknowns but the first are taken out, so `x ≥ 8` beside `x ≤ 0` isn't seen. I took that for the reason of the 42%. **It is a small part of it.**

| `kept`, both runs the same | as now | the first unknown out too |
| --- | ---: | ---: |
| missed, never asked | 196,670 | 182,604 |
| missed, always | 195,087 | 180,955 |
| time against `kept` as now, 40 sets and kinds, never asked | | 0.97 to 1.21 |
| the same, always | | 1.01 to 1.22 |

Afterwards, without a rule, `why.py` looked at where a new run stops, for the kind `edit`, 50,449 moments without a solution:

| A new run | no solution in fractions either: 49,670 | a solution in fractions, none in whole numbers: 779 |
| --- | ---: | ---: |
| shows it | 27,151 | 148 |
| took all out but the first unknown, shows nothing | 1,476 | 62 |
| **stops at a condition on remainders** | **21,008** | 569 |
| stops at 200 rows | 35 | 0 |

**The chain ends at the first condition on remainders** (step M53, on purpose: it keeps an exact relation). For "no solution" exactness isn't needed. A condition may be left out, since what has no solution without it has none with it. A search that goes on with the
rows alone, and takes out all unknowns, decides fractions, unless it meets the limit of rows. This could find up to 21,008 of the 23,150 here. **That is an estimate from Z3, not something that was built.**

## 6. The rules fixed before

30 ratios for each rule on time. Two runs with the same answers, evidence and objects.

**Step M160's rules again, for its ways.** What failed there fails here.

| Rule | Result, both runs unless it says otherwise |
| --- | --- |
| R1, R3, R6, R7, N3, K1 | met |
| R2, `names` at most 0.95 of `how` at 0% | **not met**, 2 sets, 0.962, and 3, 0.959 |
| R4 at 100%, at most 1.05 of `how` | `shared` met, 1.013 and 1.010. **Not met:** `both` 1 set (1.058), `regain` 1 (1.057), `kept` 1 (1.058) and 2 (1.056), `rebuilt` all (1.61) |
| R4 at 0% and 10% | met, but **`rebuilt` not** at 10%, 6 sets, 1.046 |
| R5, 95th percentile at most 1.10 | `kept` met, 1.05. **Not met** by `names` (1.12), `how` (1.15), `rebuilt` (1.14) |
| N1, never less than `names` or `how` | **not met** by `regain` (4 and 1,549 moments), `kept` (19 and 1,439), `rebuilt` (0 and 2,934) |
| N2, at most 1.02 of `both` | `kept` met in the first run, **not met** in 1 set in the second, 1.0203. `rebuilt` not at 10% and 100% |
| K2, `kept` never knows less than `shared` | **not met**, 137 moments; 905 the other way |
| K3, `kept` at most 1.02 of `shared` | met at 0%, **not met** at 10% (7 sets, 1.024; 4, 1.022) and 100% (12, 1.045; 12, 1.050). `rebuilt` not at 10% and 100% |
| K4, `kept` against `rebuilt` | met at 100%, 0.81. **Not met** at 10%, 1 set, 1.024 and 1.022 |
| K5, memory at most 1.10 of `shared` | `kept` **not met** in the first run, 1 of 40, 1.19; met in the second. `rebuilt` met |
| K6, at most 64 bits | **not met**, 89 in `recast` for each way that keeps something |
| K7, `late` at most 0.95 of `shared` at 0% | **not met** in 30 of 30 |

**The new ways:**

| Rule | `early` | `spare` |
| --- | --- | --- |
| K1, always a derivation | met | met |
| R4, R5, N2, K3, where `kept` stands | **not met** at any rate; 95th percentile 1.38 | **not met** at any rate; 1.31 |
| Q1, no less than `shared` and `kept` | **not met**, 42 and 14 moments | **not met**, 35 and 0 |
| Q2, half of what `kept` misses | **not met**, 99% | **not met**, 99% |
| Q3, at most 1.02 of `kept`: 0%, 10%, 100% | **not met**, 1.35, 1.31, 1.23 | **not met**, 1.27, 1.25, 1.18 |
| Q3 for `recast` | **not met**, 1.21, 1.14, 1.08 | **not met**, 1.12, 1.08, 1.04 |
| Q4, memory at most 1.10 of `kept` | **not met**, 12 of 40 | **not met**, 3 of 40 |
| Q5, 95th percentile in `recast` | **not met** in the first run, 1.11; met in the second | met |
| K2, K5 against `shared` | **not met** | **not met** |
| Q7, the faster of the two | | `spare`, by 3% |

| Rule | |
| --- | --- |
| **Q6, `once`** | **met**: always a derivation, at most 1.00 of `fresh` at 0%, 0.99 at 10%, 0.91 always |
| S1, half of what `kept` misses, with the first unknown out | **not met**, 93% |
| S2, at most 1.02 of the time | **not met**, 23, 31 and 38 of 40 in the first run, up to 1.22 |
| S3, 95th percentile at most 1.10 | **not met**, 1.36 to 1.51 |
| S4, always a derivation, at most 64 bits | the first met, **the second not**, 188 in `recast` |
| R0, ratios within 0.03 | met by all of 4,200 for the ways. **Not met** by 1 of 240 for the orders, 0.036 |

**Q2 was badly worded.** It counts what no way can know. By the letter it fails for every way that begins with this search. Against what at least one way knows, `spare` misses 82 where `kept` misses 1,700. I name this so that it can be weighed, and don't change the result.

## 7. What this suggests

- **P1. `kept` stays the recommendation** for experiments in which each "no solution" must be replayed. The fallback is an option for whoever wants the rarest cases too, and accepts 4 to 7%. Then `spare`, not `early`.
- **P2. Take step M160's derivation wherever step M53 runs once**, also without any edits. `once` meets all its rules, and nothing speaks for the older reader, which has no derivation beside a condition on remainders.
- **P3. The next step is the search, not the memory:** go on past a condition on remainders without it, only for "no solution". The derivations exist already in step M23's format, whose lines are sums and divisions of rows. Rules to fix before: how many of the 93% are found, and the
  time for requests with a solution, where the chain would become longer for nothing. It should be compared with step M30's finder, which isn't measured here.
- **P4. Don't take out the first unknown by itself.** 7% of the missed ones for up to 22% more time. Together with P3 it would be needed.

## 8. Checks, and what is open

**Commands:** `lake build Cleap.Tests.M169Tests`; `scripts/m169/run.sh DIR`, then `scripts/m169/orders.sh DIR` (25 and 16 minutes after `lake build`); `scripts/m169/evidence.py scripts/m169/recorded` reads the recorded run again. That folder has the time and
the objects of every stream, for both questions, what Z3 says and what each way did at every moment, and in `summary.txt`, `orders.txt`, `why.txt` and `repeat.txt` what the programs say. **One record isn't there**, to keep the repository small: what happened at
every moment with the first unknown out. `orders.sh` writes it again, the same in each run; unpacked by `xz` its SHA-256 begins with `8996d313fece731e`.

- **First unmet obligation:** nothing says that a way misses no contradiction of the search on any stream. `knows_more` is about one edit from the same state, and `early` shows that it can't simply be carried on.
- **Outside the kernel:** the truth is Z3's. All counts of missed answers depend on it.
- The requests and edits are generated. `recast` has many more rewritten rows than people would write.
- The order of the ways within a run is fixed, and can be worth about one hundredth.
