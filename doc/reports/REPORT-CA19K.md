# Report: step CA19K (measure interrupted reopens)

25 December 2026 · Claude for Timothy Barbour · Brief [CA19K](../TASK-AGDA-CA19.md) · Builds on [CA18F](REPORT-CA18F.md), [CA17B](REPORT-CA17B.md), [CA17D](REPORT-CA17D.md) and [CA17F](REPORT-CA17F.md) · Trace [`doc/trace/CA19K.md`](../trace/CA19K.md) · Base `c353322b` · Sources [`agda/clients/CA19K/`](../../agda/clients/CA19K), [`agda/test/refused/CA19K/`](../../agda/test/refused/CA19K), [`agda/ca19k/`](../../agda/ca19k)

## 1. Answer

**Pausing within a reopen does shorten the longest request, and it costs next to nothing in total, once a defect in the compiled code is repaired.**

- **As landed, CA18F's compiled search does every transition of a round three times.** The results are right. But two of the three copies wait, and are done during the transfer or at the end of the search. CA17B's search with lists has the same defect. Neither had been compiled before.
- **I put a repaired step beside it, in this step's own files.** It is proved equal to CA18F's for every state and request, and it does each transition once.
- **With the repair, 8,192 waiting choices are crossed in requests of 100 microsteps, and the longest one takes 0.04 ms of the search's own time.** The older search, which opens everything at once, needs 1.07 ms in one request. That grows in step with the number of choices. The small requests stay at 0.04 to 0.05 ms from 2,048 choices to 32,768.
- **Total time, allocation and live data are those of the older search,** within a few per cent in most cases.
- **What remains is garbage collection.** The longest collections take 1 to 29 ms here, falls into some request, and isn't shortened by smaller requests.
- **Spending the upper bound on a translated quota can change the reply.** One choice with two answers is enough. I prove exactly when it can't.

These are samples from one machine and three trees. They say nothing about a worst case.

## 2. The client, and what is proved of it

`Client.once` makes the requests of any of CA18F's services and keeps a summary of each reply: how many answers, their sum, and the phase. Reading a summary reads the whole reply. The state after a request is handed to a function, so a request is searched once.

| Statement, for every tree, first limit, growth and list of requests | Name |
| --- | --- |
| The reports are those of the replies that CA18F's relation speaks of | `Right.once-is` |
| **Compressed stores and lists give the same reports**, by CA18F's `from-root`, whatever is reported of a reply | `Right.same-reports` |
| The control that asks again for each part has the same reports | `Right.twice-is` |
| **The repaired request is CA18F's**, for every state, quota and growth, and so are the reports | `Same.ask-same`, `same-reports₁` |

## 3. When the upper bound changes a reply

CA18F translates r transitions of the older search into exactly `stretched r` microsteps, and proves `stretched r ≤ 2r +` the number of choices that wait at the beginning. A client that doesn't know the exact number may want to spend the bound.

**The smallest case.** One choice, answers 1 and 2, limit 0, both wanted, 3 older transitions (`bound-changes`):

| Microsteps | Reply |
| ---: | --- |
| 4, the exact number | 1, running |
| 6, the bound | 1, 2, exhausted |

**The conditions.** A request with q + e microsteps is the request with q, and then one with e for the answers that are still wanted (`More.ask-more`). From this:

| Statement, for every state, k, q and e | Name |
| --- | --- |
| **If nothing more is wanted after q, or the search is at its end, the excess changes nothing at all** | `harmless`, and for the bound `bound-harmless` |
| **The reply is the same exactly if the excess finds no answer and leaves the phase as it was** | `same-if`, `only-if` |
| In every case the bound gives the older request and then one more for what is wanted | `bound-is` |

So a client that asks for one answer and gets it can spend the bound safely. A client that asks for more than it gets can't. The first condition is enough but not necessary: an excess spent on failures isn't seen (`unseen`).

I also tried all of this compiled, on small trees, at every place where the older search can pause:

| After the exact number of microsteps | Requests |
| --- | ---: |
| Nothing more is wanted, or the end: same reply | 10,829 |
| Something is wanted, and the reply is still the same | 3,958 |
| Something is wanted, and only the phase differs | 5,728 |
| Something is wanted, and there are more answers | 8,180 |

## 4. The repeated work

CA18F's `step` hands CA17D's next state to `lift`, which takes its three parts one by one. Agda unfolds `lift`, so the generated Haskell has the call `advance …` three times in the new state. Haskell evaluates the ready items at once. The copies for the answers and for the waiting choices stay as unevaluated work.

GHC's own counters (`-fhpc`) show it, without a change to a source:

| Session | Microsteps | `advance`: older search, and repaired | CA18F's and CA17B's, as landed |
| --- | ---: | ---: | ---: |
| `a 4 0 0 0`, all answers within 5 microsteps | 66 | 47 | 141 |
| `a 26 20 0 25`, 3 answers within 7 | 264 | 231 | 693 |
| `b 26 20 0 25`, all within 10 | 264 | 231 | 693 |
| `d 8 0 30 3`, 1 answer, any number | 1,020 | 767 | 2,301 |

- **The number of microsteps doesn't show it.** `tick` is entered as often as it should be. Only the inner function gives it away.
- **The deliberately repeated call is noticed by `tick`.** The control `twice` asks again for each part of a reply. It prints the same, and enters `tick` 197 times instead of 66.
- **The repair is one function.** `Once.settle` matches on the next state, and is `opaque`, so Agda doesn't unfold it. A `NOINLINE` pragma in its place didn't help: the three copies were still there. This is CA17F's advice for requests, applied within a step.

**Why it matters for pausing.** A microstep of the transfer should cost about the same whatever happened before. With the postponed copies it doesn't. And the last request of a session pays for all that is left: with lists, keys of 200 common bits and requests of 100 microsteps, that one request took 2.3 s.

## 5. Measurements

**The trees** are CA17D's: a stem of 100 choices whose right sides fail, and above it a complete tree. The first request goes to the end of the first round, where 2ⁿ choices wait, each with up to 113 decisions. It isn't in the times. What follows is the transfer and the last round, 40,961 microsteps for 8,192 choices.

| Name | Keys |
| --- | --- |
| `a 114 100 0` | Each key begins the next: deep shared keys |
| `b 114 100 0` | As long, and two of them soon part: early splits |
| `d 114 100 200` | 200 common bits, and then they part |

**The searches:** `o` is CA17D's older one, `c` is CA18F's as landed, `s` is `c` with the repair, `l` is CA17B's with lists, as landed. `o` gets older quotas. It is compared only with "the same replies": there `s` gets exactly the translated quotas, and all replies agree.

### The longest request, 8,192 choices

Medians of seven rounds, in ms. "Own" is without the time of collections.

| Requests | a: longest | own | all | b: longest | own | all | d: longest | own | all |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `o`, one | 10.6 | 6.35 | 10.6 | 10.3 | 3.94 | 10.3 | 55.4 | 41.7 | 55.4 |
| `s`, one | 10.8 | 6.47 | 10.8 | 9.29 | 3.90 | 9.29 | 53.6 | 42.5 | 53.6 |
| `o`, 100 each | 1.94 | 1.07 | 8.91 | 1.76 | 0.33 | 9.06 | 15.1 | 1.13 | 62.5 |
| `s`, the same replies | 2.28 | 1.17 | 9.51 | 1.68 | 0.39 | 9.04 | 14.6 | 1.23 | 61.8 |
| `s`, 1,000 each | 1.27 | 0.18 | 9.53 | 1.75 | 0.15 | 9.01 | 13.7 | 1.44 | 58.9 |
| **`s`, 100 each** | **1.09** | **0.04** | **9.23** | **1.59** | **0.05** | **9.02** | **15.2** | **0.17** | **61.4** |
| `s`, 10 each | 0.95 | 0.04 | 11.5 | 1.44 | 0.03 | 7.16 | 28.8 | 0.05 | 79.3 |
| `c`, one | 92.6 | 82.0 | 92.6 | 26.9 | 7.90 | 26.9 | 175.5 | 164.9 | 175.5 |
| `c`, 100 each | 1.29 | 1.28 | 90.1 | 5.71 | 1.04 | 22.5 | 19.5 | 19.5 | 172.2 |
| `l`, one | 1,354 | 1,337 | 1,354 | 125.0 | 109.8 | 125.0 | 9,811 | 9,788 | 9,811 |
| `l`, 100 each | 25.6 | 25.6 | 1,349 | 24.7 | 24.7 | 122.3 | 2,305 | 2,305 | 9,777 |

- **At equal replies `o` and `s` cost about the same.** Dividing the transfer adds nothing that I can see.
- **Below 100 microsteps little is gained,** and with 10 the 4,096 requests themselves begin to cost, on two of the three trees.
- **The largest number in a row is often one collection.** Its place moves with the allocation, so two rows can differ by it alone. On `d`, a request of 10 took up to 29 ms for that reason, and in some rounds less than 1 ms.
- **`l` is not a comparison of lists with tries.** Its search has the threefold work too. CA17D compares the two stores.

### With more choices

Keys `a`, requests of 100, own time of the longest request, in ms:

| Waiting choices | 2,048 | 4,096 | 8,192 | 16,384 | 32,768 |
| --- | ---: | ---: | ---: | ---: | ---: |
| `o` | 0.24 | 0.51 | 1.07 | 2.23 | 4.44 |
| `s`, the same replies | 0.25 | 0.55 | 1.17 | 2.32 | 4.74 |
| **`s`** | **0.04** | **0.05** | **0.04** | **0.05** | **0.05** |
| `c` | 0.95 | 1.12 | 1.28 | 2.87 | 6.52 |
| `s`, with collections | 0.82 | 0.64 | 1.09 | 1.59 | 2.47 |

**As landed, small requests don't keep the longest one short:** `c` grows with the frontier. The last row grows too, though less than `o` with collections (6.91 at 32,768).

### Where a pause puts the work

One request to the middle of the transfer, one to its end, one microstep to begin the round, and one for the rest. In ms, with collections:

| | First half | Second half | Last microstep | The round |
| --- | ---: | ---: | ---: | ---: |
| `s`, a | 0.58 | 1.71 | 0.00 | 8.79 |
| `s`, b | 0.14 | 0.20 | 0.00 | 9.10 |
| `s`, d | 0.44 | 2.07 | 0.00 | 51.9 |
| `c`, a | 39.0 | 38.6 | 0.22 | 16.2 |
| `c`, b | 1.33 | 0.73 | 0.02 | 24.8 |
| `c`, d | 42.2 | 43.4 | 0.80 | 88.0 |

With the repair the transfer is cheap, also with long keys. That fits lazy evaluation: the two new stores of a choice are only noted, and are built when the round first looks into them. So the work with long keys falls into the round, where small requests divide it as well.

### Allocation and live data

8,192 choices, in MB. Allocation is for the whole run, the first request included. Live data come from separate runs with a full collection for each allocated megabyte.

| | a: allocated | live | b: allocated | live | d: allocated | live |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `o`, 100 each | 259 | 39.1 | 32 | 3.9 | 262 | 39.8 |
| `s`, 100 each | 258 | 39.5 | 32 | 4.0 | 262 | 39.9 |
| `c`, 100 each | 363 | 78.1 | 55 | 8.3 | 367 | 79.4 |
| `l`, 100 each | 39 | 6.9 | 39 | 6.9 | 42 | 7.6 |

The size of the requests changes live data little. The postponed copies double them.

### Method

- Intel Xeon at 2.10 GHz, 4 processors, Linux 6.18. GHC's flags: Agda's own and `-rtsopts`. Nothing else ran in the container.
- One warm-up and seven rounds, 55 sessions in each, with the order reversed in every other round. Each session is a new process with the same input.
- **Time is taken inside the process**, around the reading of one reply to its last character, with GHC's monotonic clock. The time of collections is GHC's own figure for the same span.
- A checksum of all replies is compared with the account in every run. Limits: 60 s and 4 GB. Nothing was stopped or skipped.
- The counting build is another program, and no time was taken in it.
- Raw samples: [`raw.csv`](../../agda/ca19k/raw.csv), with the five longest requests of each run. Memory: [`memory.txt`](../../agda/ca19k/memory.txt).

## 6. What was compared

The account in `run.py` walks the tree path by path, and knows no stores. It agrees with CA17D's account on the small trees. 141 trees with first limits, 33,101 compiled sessions, among them a pause after every single microstep, and older quotas with their translations. 28,695 further requests are run at the exact and at the largest quota. Results: [`recorded.txt`](../../agda/ca19k/recorded.txt).

Five planted faults are noticed: a request that begins where the last one began, a summary without the first answer, a transfer shown as running, an older quota that is one too large, and the repair undone. The last one is seen by the counts alone.

Three refused files, each with an accepted twin: `BoundHarmless`, `StillWanted`, and `SameNumber`, where an older quota is used as a number of microsteps.

## 7. Limits

- Samples on one machine. A longest sample is not a bound, and none is proved.
- A microstep still contains one lookup or two updates, and the program's own evaluation. CA18F's report lists what grows with what.
- Collections are GHC's, with its default settings. Others weren't tried.
- All trees come from one family, with cheap leaves. The limit grew by one with each round.
- The counts were taken without GHC's optimisation, and the times with it. The threefold calls stand in the generated Haskell of both builds.

**Recommendation.** Give CA18F's and CA17B's `step` the repair, as a step of its own: their proofs would probably need `unfolding settle` where they use the step. I haven't tried it. Until then, a client that compiles either search should take `CA19K.Once`. For quotas, spend the exact translation. Spend the bound only if a reply may contain more than the older one.

## 8. Checks

| Command | Result |
| --- | --- |
| `python3 agda/ca19k/run.py record`, `fault`, `measure 7`, `memory`, by hand, with the pinned `agda` on the path | Passed |
| `CLEAP_AGDA_BASE=c353322ba229bb862f5ac0eda121e833d5f614bd agda/scripts/check.sh`, by its eight parts | All eight passed. The three refused files fail with the error and text that they name |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca19k/roots.txt)` | Passed. The six modules reach only the core's builtins |
| `scripts/check-trace.sh` | Passed |

All modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. The two drivers have one postulate each, for input and output.

**Proved:** sections 2 and 3, for all cases, except the table of compiled requests. **Counted:** section 4. **Measured:** section 5. **Read from the generated code, not proved:** why the work is repeated, and where laziness puts it.
