# Report: step M84 (does the search by cases work points out twice?)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-811.md`, M84 (PR 867) · base: main 01be3ec8, Lean 4.36.0 · code: `Cleap/Bridge/M84Once.lean` · tests: `M84Tests.lean` · measurement: `scripts/m84` · trace: `doc/trace/M84.md`

**Yes, and more than step M75 saw. An undecided request goes through its points five times, and a rule that finds no certificate does the whole search twice.** With each result passed on, the search for a certificate needs 0.8 million runs of `solve` instead of 8.1 million on 50,093 old requests, and 3.7 s instead of 71.7 s. The same search with its verdict, which is what the rules ask if they find nothing, takes 59 s instead of 142 s.

- **Proved for all systems and budgets:** the same numbers, trees and rows, and for an open search the same first reason and number of cases left (`searchOnce_same`, `refuteOnce_same`, `verdict_same`, `rowsOnce_same`).
- **Step M75's lead was right about `LeastPoint.rows` and `Step.next`**, and those are the smaller part. The larger part goes from one function to another, where step M75's search couldn't see it.
- **It was wrong about `coversFrom`.** Its two calls are the next turn and one test, and each runs once.

No rule, table, command or default is changed, and the modules of steps M7 to M12 aren't either.

## 1. What is worked out more than once

`solve` is the work at one point: the least numbers for the guards in their class. The search by cases of step M9 looks at up to 100 points, and has four trials with proposed numbers for what stays open.

| Where | Runs of `solve` | Needed |
| --- | --- | --- |
| `rows`, which puts a tree into words | 3 for a split, 2 for a clash | 1 |
| `rows` at a cycle | the walk up the bounds, twice | once |
| `searchLast`, if nothing is decided | the points again for each of the four trials, only to hear where the search stopped | once |
| `refute?` | the four trials as well, which can't give a refutation (`searchLast_refuted`) | none of them |
| the rules `guardsClash` and `valueClash` without a certificate | `refute?`, and then `settled`, which is the whole search again | one search |

So an undecided request goes through its points five times for one question, and ten times where the rule asks both.

Two observations that don't depend on each other:

| Observation | Of what | Result |
| --- | --- | --- |
| `emitted.py` | every path through the C code that Lean emits, for one turn of each function | the numbers of the table. `rowsOnce` 1 at most, and no pass that only listens in `searchOnce` |
| `m84count` | each call of `solve` in the linked program. The linker sends it through a counter (`count.c`), so neither source nor emitted code is touched | the numbers of section 3. `summary.py` works out from the answer how many calls there should be, and they agree on all 55,093 requests |

**An early return costs nothing twice.** A request that is decided at its first point needs one run for a search in both versions. The verdict needs 2 and 1. A first refusal in a wrong tree is the same one (`M84Tests.refused`).

## 2. The version that does it once

| Design choice | Instead of | Why |
| --- | --- | --- |
| A result that is needed later is a value that is passed on (`node`, `Scan`) | a local name | an argument is there before the call, whatever the compiler shares |
| The first pass keeps where it stopped, and each trial reads that | one pass for each trial | the four trials ask about the same points |
| `refuteOnce` has no trials | all four | the theorem says that they are in vain, and the numbers are the same |
| `verdict` gives tree and settledness together | two questions | they are two readings of one search |
| Equality for all systems and budgets | equality on samples | every theorem about the old functions carries over. `treeOnce_excl` is one, about the original term |

**Not shared:** the proposals of the trials. They differ from trial to trial, and `M84Tests.other_proposals` has a request that only the second one solves.

## 3. What it saves

`scripts/m84/PROTOCOL.md` was fixed before the first full run. One thing was changed after a first round was stopped: three rounds instead of five.

| Question | Set | Requests | `solve`, before | after | Time, before | after | Saved |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `tree`: the certificate | old | 50,093 | 8,131,865 | 801,895 | 71.7 s | 3.7 s | **95%** |
| | deep trees | 2,000 | 74,160 | 51,928 | 36 ms | 26 ms | 29% |
| | new | 3,000 | 514,110 | 39,783 | 8.8 s | 0.4 s | 95% |
| `verdict`: certificate, and whether none means something | old | 50,093 | 16,263,730 | 5,579,519 | 142.2 s | 59.2 s | **58%** |
| | deep trees | 2,000 | 148,320 | 54,860 | 72 ms | 28 ms | 61% |
| | new | 3,000 | 1,028,220 | 387,055 | 17.4 s | 7.4 s | 58% |
| `search`: for a witness | old | 50,093 | 8,236,073 | 5,677,371 | 79.4 s | 64.2 s | 19% |
| | deep trees | 2,000 | 74,160 | 54,860 | 36 ms | 28 ms | 21% |
| | new | 3,000 | 526,670 | 399,176 | 9.2 s | 7.6 s | 18% |
| `explain`: the certificate in words | old | 50,093 | 8,155,947 | 812,677 | 74.5 s | 3.8 s | 95% |
| | deep trees | 2,000 | 167,573 | 94,714 | 74 ms | 44 ms | 40% |
| | new | 3,000 | 516,206 | 40,769 | 8.7 s | 0.4 s | 95% |

**Nearly all of it is in the open requests.** The old set by how its search ends, for the question `tree`:

| The search ends | Requests | Before | After |
| --- | ---: | ---: | ---: |
| at the first point | 22,865 | 0.417 s | 0.399 s |
| with numbers, later | 11,020 | 3.7 s | 0.2 s |
| with a tree | 1,632 | 0.295 s | 0.289 s |
| open | 14,576 | 67.3 s | 2.8 s |

- **Slower requests:** no request needs more runs of `solve`. By the clock, 3,489 of the 50,093 were slower for `tree`, by 0.6 ms at most, and 18,066 for `search`, by 5.0 ms at most. Most of these do the same work in both versions, so I take it for noise.
- **One small loss:** `search` on the 1,700 deep requests that end with a tree takes 22 ms instead of 21 ms, 3% more. There is nothing to save there, and the new version keeps where it stopped.
- **The slowest request** takes 35 ms instead of 221 ms for `tree`, and 127 ms instead of 436 ms for the verdict.
- **Rule of the protocol:** the same answers, never more runs, and less time on all three sets. Met for all four questions.

## 4. What this suggests

- **P1. Take `refuteOnce` and `verdict` into the modules of the search and the two rules.** It is a change of production code with the same answers, so I propose it and haven't made it. It is small: the definitions of section 2 replace four, and the old ones can stay as specification.
- **P2. `searchFromOnce` and `rowsOnce` with it.** They save less, and only in searches that stay open and in messages.
- **P3. For later searches of this kind: ask for calls across functions.** The emitted code of `searchLast` alone looks harmless.

The systems are generated. How often users' queries reach an undecided search isn't known, and requests that are decided at the first point gain nothing that a user would notice.

## 5. Checks, trusted inputs, and what is open

**Commands:** `scripts/m84/run.sh DIR` (about 45 minutes, after `lake build`). `scripts/m84/recorded.txt` is the output behind this report.

| What | By |
| --- | --- |
| Equal answers | the theorems, and `summary.py` on the compiled programs, on every request |
| The number of runs | `emitted.py` and `m84count`, see section 1 |
| Trees with splits, clashes and cycles, wrong trees, an open search, one that a trial solves | `M84Tests`, in the kernel |

**That the compiled program runs `solve` that often isn't a theorem.** It is a property of this compiler's output, and the two observations are the evidence.

**Timing:** one container with 4 cores, compiled Lean, three runs of each way in one process each, the second in the reverse order, the median for each request. Nothing else ran. Allocations weren't measured.
