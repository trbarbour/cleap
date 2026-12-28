# Report: step CA32F (sweeps in the client for solves in parts)

28 December 2026 · Claude for Timothy Barbour · Brief: CA32F in `doc/TASK-AGDA-CA32.md` (PR 1315) · Builds on [CA31F](REPORT-CA31F.md) and [CA31R](REPORT-CA31R.md) · Trace [`doc/trace/CA32F.md`](../trace/CA32F.md) · Base `be9e3a710e05983cd126d2d6187236abf04083e6` · Sources [`agda/clients/CA32F/`](../../agda/clients/CA32F), [`agda/test/refused/CA32F/`](../../agda/test/refused/CA32F), [`agda/ca32f/`](../../agda/ca32f)

## 1. Answer

**CA31F's sweep now runs inside CA31R's client, after each solved pair.** All that was proved of the client still holds: the number stays between the limits, the best limits never get wider, no question is paid twice, and it doesn't matter how the solves are divided.

**The stronger condition on triples survives each sweep** (`sweep-sound`). A sweep moves the two limits of pairs and doesn't touch a solved triple, also where it passes on a zero.

**With a look after every 39 solves, the sweep never paid in time.** It saved solves in four of six requests, and took longer in all six.

| 40 blocks, a look after every 39 solves | Solves without a sweep | With it | ms without | ms with |
| --- | --- | --- | --- | --- |
| In a path | 780 | 780 | 272 | 312 |
| In a chain | 39 | 39 | 29.3 | 31.6 |
| In two chains | 741 | 390 | 153 | 170 |
| **With two images** | **78** | **58** | **17.3** | **66.2** |
| With two images, 24 names | 78 | 58 | 44.2 | 98.0 |
| With eight images | 312 | 172 | 40.0 | 102 |

**The case with fewer solves and more time is the row with two images.** The one request where the sweep paid is two images with 24 names and looks between the rounds only: 58 solves in 89 ms instead of 780 in 200 ms. There a look after every 39 solves is better still, without a sweep.

## 2. How it works

**The sweep is part of the answer.** CA31R's client takes any way to answer a question. Here it gets CA31F's, which solves a pair and then sweeps the pairs near it. So a client never waits between a solve and its sweep.

**Checkpoints are counted in solves,** not in questions passed over and not in parts. A question that a sweep has answered is passed over like a solved one.

**The rule, the rounds and the checkpoints are parameters.** The theorems hold for no sweep, the near sweep and the sweep over all pairs.

## 3. What is proved

| Statement | Name |
| --- | --- |
| **A sweep changes no solved triple** | `same-triples` |
| **A ledger that is sound for CA31D's upper limit stays so, after each sweep** | `sweep-sound`, `answered-sound` |
| **The number is between the best limits,** after any parts | `union-around` |
| If the best limits meet, they are the number | `union-known` |
| The best limits only get narrower | `ever-narrower` |
| **Any two divisions of the same number of solves give the same client:** ledger, limits, next checkpoint, waiting questions, and the solves left | `any-division` |
| What is known stays known, whether a solve or a sweep has told it | `still-known`, `now-known` |
| **No question is paid twice, in any order of its members** | `paid-once` |
| **What a sweep has answered is never paid later** | `known-never-paid`, `on-the-way` |
| Without a sweep this is CA31R's client | `same-as-CA31R` |

Lines 1, 5, 6 and 10 hold for any members and numbers. The others hold for any members that each show finitely many things.

**The known pairs need the sound ledger.** A pair is known when its two limits are equal. A sweep may move either, and only a sound ledger keeps them from passing each other.

## 4. Controls

| Case | What it shows | Name |
| --- | --- | --- |
| Three blocks with two images | The number 4 after two solves, for the parts 3, or 1 1 1, or 0 2 1, and one is given back. Without a sweep all three are paid | `divided`, refused `WithoutSweep` |
| One row in x, and x apart from not x | The zero is passed on, and the last pair isn't worth a solve any more | `zero-passed-on` |
| One row, x and all rows | The same for a number | `number-passed-on` |
| A triple, then two pairs with their sweeps | The triple stays as it was, and isn't asked again | `triple-stays` |
| Four blocks over three bits | **A sweep costs a solve.** With a look after each solve, five solves give the number 7 without it, and six with it | `costs-one` |

**Wrong on purpose:**

| Wrong | What happens | Name |
| --- | --- | --- |
| The sweep passes a triple's number on from the smaller block to the larger one | It is too low there. The upper limit is 1, and the number is 2 | `copied`, refused `CopiedTriple` |
| The sweep comes where a part ends | The parts 2 and 1 pay two solves, and the part 3 pays three | `part-ends-matter` |

Ten faults were planted in `Sweeping.agda` here and in CA31F's `Sweep.agda`, on a copy, and each was refused.

## 5. Compared with exhaustive counts

[`run.py`](../../agda/ca32f/run.py) lists the rows of each block, for 8,197 families of up to six blocks.

- **Everything a client keeps is the same for four divisions of the same number:** 65,576 clients.
- Each pair's number was between its two limits in the ledger, and each stored triple had its number.
- The number was between the limits after every solve, and they never got wider.

| All families together, CA30R's rounds first | No sweep | Near sweep |
| --- | --- | --- |
| Solves, with looks between the rounds | 39,089 | 36,970 |
| Solves, with a look after each | 38,156 | 36,308 |
| Families with fewer solves, looks between the rounds | | 1,109 |
| Families with more solves, looks between the rounds | | 0 |
| Families with fewer solves, a look after each | | 959 |
| **Families with more solves, a look after each** | | **15** |
| Families where the last limits are wider | | 0 |

The sweep over all pairs gave the same numbers as the near sweep throughout. The shares say nothing about real queries.

## 6. Counted and measured

20 parts of 39 solves. Counts are GHC's, times are the median of seven rounds in ms for the whole process. "Tried" are the pairs that the sweeps look at, "passed on" those that told something.

| 40 blocks | Looks | Sweep | Solves | Tried | Passed on | Steps along names in the store | ms |
| --- | --- | --- | --- | --- | --- | --- | --- |
| In a path | Between the rounds | No | 780 | 0 | 0 | 3,902,769 | 210 |
| | | Near | 780 | 126,360 | 0 | 3,902,769 | 278 |
| In two chains | Between the rounds | No | 780 | 0 | 0 | 825,800 | 71.4 |
| | | Near | 400 | 64,800 | 246 | 537,570 | 132 |
| | After every 39 | No | 741 | 0 | 0 | 767,381 | 153 |
| | | Near | 390 | 63,180 | 244 | 516,740 | 170 |
| With two images | Between the rounds | No | 780 | 0 | 0 | 295,040 | 38.1 |
| | | Near | 58 | 9,396 | 248 | 24,252 | 58.6 |
| | After every 39 | No | 78 | 0 | 0 | 31,412 | 17.3 |
| | | Near | 58 | 9,396 | 248 | 24,252 | 66.2 |
| With two images, 24 names | Between the rounds | No | 780 | 0 | 0 | 2,154,400 | 200 |
| | | Near | 58 | 9,396 | 248 | 176,044 | 89.4 |
| | After every 39 | No | 78 | 0 | 0 | 228,004 | 44.2 |
| | | Near | 58 | 9,396 | 248 | 176,044 | 98.0 |

- **Passing something on is what costs.** It rebuilds the ledger's 1,600 cells: 248 times for two images, for 20 solves less. Without looks after every 39 solves the sweep has more solves to save, and still pays only where each solve is dear.
- **In a path nothing lies in anything,** so nothing is passed on. Looking for it takes about 40 to 70 ms.
- **The chain has nothing to save.** The first round gives the number after 39 solves either way.
- The ranges of the samples are wide in this run, up to 1.8 times the median. In two chains with looks after every 39 solves, and in the chain, the ranges overlap. For two and eight images they are far apart.

Times come from GHC's runtime, after a warm-up, interleaved, with a new process each time. Starting and stopping take 0.87 ms, live data are at most 4.30 MB, measured in a further run with frequent collections. Limits of 60 s and 2 GB weren't reached. Every output was compared, and checked against a number worked out by hand. All rows are in [`recorded.txt`](../../agda/ca32f/recorded.txt) and [`times.txt`](../../agda/ca32f/times.txt), samples in [`raw.csv`](../../agda/ca32f/raw.csv).

## 7. Limits

- **No theorem says that a sweep saves solves,** and `costs-one` shows that none can, for a client with looks inside a round. With looks between the rounds only, no family took more. That isn't proved.
- **At some point the limits can be wider than without a sweep,** after the same solves. This was so in 88 families with a look after each solve.
- A sweep says nothing of triples beyond what the pairs say.
- As in CA31R, the client lives in one process and has no file format.

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca32f/run.py record'`, and `measure 7 agda/ca32f/raw.csv` | As in sections 5 and 6. By hand, not in CI |
| `mypy --strict agda/ca32f/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca32f/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory`, `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for sections 5 and 6 only:** the reader of requests, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 9. Recommendation

1. **Keep CA31R's client without a sweep, with a look after every n-1 solves for n blocks.** It was the fastest or as fast in every request with two images, and never slower than the same client with the sweep.
2. **Use the near sweep only where a solve costs much more than here,** and many blocks lie in one another. The proofs allow it at no risk.
3. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
