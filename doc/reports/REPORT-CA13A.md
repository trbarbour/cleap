# Report: step CA13A (answers that end with their status)

24 December 2026 · Claude for Timothy Barbour · Brief [CA13A](../TASK-AGDA-PARALLEL-502.md#ca13a) · Trace [CA13A](../trace/CA13A.md) · Base `fc304421` (#500) · Sources [`agda/clients/CA13A/`](../../agda/clients/CA13A), [`agda/test/refused/CA13A/`](../../agda/test/refused/CA13A), [`agda/ca13a/`](../../agda/ca13a)

## 1. Answer

**Yes. When the status stands at the end of the answers, a client that reads every answer and then the status needs almost no memory.** On a full tree with 2^18 answers the most live data is 0.04 MB, against 36 MB with the strict join and 88 MB with the waiting one. It is also the fastest: 110 ms against 305 and 347.

**The stream decodes to the outcome of `search`,** proved for every finite tree, every decision state and every fuel: the same answers in the same order, and the same status, also after a cut.

**A new finding about the waiting join: its memory can grow with the square of the number of answers.** On a chain whose deep side is on the left, reading all answers and then the status held 3, 12 and 48 MB for 500, 1,000 and 2,000 choices. The strict join held 0.1 to 0.4 MB (section 5).

**The price is the status alone.** It stands behind every answer, so it costs the whole search. After a cheap cut on the left that is 262,179 nodes and 45 ms, against 19 nodes and 3.5 ms for the waiting join.

| The client wants | Use | Because |
| --- | --- | --- |
| All answers, then the status | The walked stream | Flat on branching trees, and never slower here |
| The first answers | The walked stream or the waiting join | The same nodes, and both 3 to 4 ms when the answer comes early |
| The status alone | An outcome whose join waits | It stops at the first cut. The stream can't |
| The status first, then all answers | An outcome whose join waits, if a cut early on the left is likely. Otherwise no variant is good | Something must be kept until the answers are read (section 5) |

**Recommendation:** offer the walked stream (`stream`, `fold`, `take`) as a second consumer interface in the study, beside `Outcome`, and not in its place. No shared module needs to change for that. Whether to do so, and whether the memory finding changes the plan for the runtime's `join`, is for Tim and the joint review (section 7).

## 2. The interface

```agda
data Stream (A : Set) : Set where
  yield : A → Stream A → Stream A
  done  : Status → Stream A
```

There are two producers and three clients in [`Stream`](../../agda/clients/CA13A/Stream.agda):

- **`appended`** is written like the runtime's search, with `append` in the place of `join`. A cut on the left keeps all answers of the right side, and turns the final status into `cut`.
- **`stream`** is the one I recommend. It walks the tree once. It carries the status of what lies to the left, which is always a finished value, and what is to be done next. No answer is moved from one stream to another.
- **`fold`** gives a summary and the status in one pass. **`take k`** gives at most k answers and `Maybe Status`: a client that stops before the end gets `nothing`. **`final`** gives the status alone.

## 3. What is proved

All of this is in the compatible core, and assumes nothing.

| Fact | Name |
| --- | --- |
| Decoding either stream gives `search n δ t` | `Agreement.appended-decodes`, `walk-decodes` |
| The two streams are equal, constructor by constructor | `walk-same` |
| `append` is the runtime's `join` | `append-decodes` |
| A stream and an outcome hold the same information, in both directions | `encoded`, `decoded` |
| The frozen strict search, the waiting one and both streams have one outcome | `strict-same`, `one-outcome` |
| `fold` gives the left fold over the answers of `search`, and its status. Its text has no list | `fold-same` |
| `take k` gives the first k answers of `search` | `take-same` |
| If `take` gives a status, then nothing was left out | `taken-whole` |
| A stream that ends in `exhausted` has the runtime's one-to-one correspondence with derivations | `stream-exact` |
| In a model that marks each node entered, the stream's status costs all nodes, for every tree and fuel | `Work.status-enters-all` |
| At a root whose left side is cut, the outcome's status costs the right side nothing, and the stream's costs all of it | `Work.apart` |

The model's marks are on the right program: without them it is the stream (`Work.trace-same`).

**Small cases** are in [`Controls`](../../agda/clients/CA13A/Controls.agda): a cut followed by a success, a choice met again, one answer twice, no answer at three fuels, a state that has decided a key before, and stopping early.

**Four refusals, each with an accepted twin.** The first two are the smallest wrong streams:

| File | What is wrong |
| --- | --- |
| `CutEndsStream` | `append` stops at a cut on the left. The status is right, and an answer is lost |
| `CutForgotten` | `append` goes on as if nothing had been cut. The answers are right, and the status claims that nothing is missing |
| `StatusAfterStopping` | A client that has the last answer in hand claims the status |
| `StatusSkipsRight` | The stream's status is said to cost 5 nodes where it costs 23 |

## 4. What the compiled programs do

**The emitted code was read.** The frozen join takes both outcomes apart at once, by Agda's Haskell and by GHC's demand signature. CA10C's takes neither. The stream module forces nothing by itself.

**Forced work was counted.** A second driver notes each node of the tree that is entered. In 9,126 runs the output, and the nodes entered before and after the first piece of output, were those of an account in Python that shares no code with the study. In all small cases except the demand that searches twice, their order was compared too.

**The checker was tested with two planted faults.** With the forgotten cut, the measured program is refused by its own examples. A walk that looks one answer too far ahead is refused because it forces something. With that check switched off, the count refuses it: 3 nodes for a first answer, and 2 expected.

**Time.** Medians in ms of seven interleaved rounds after one warm-up, with ranges. Starting the program takes about 3 ms of each. All variants keep their running checksum in the same way.

| Tree, demand | Strict join | Waiting join | Stream, appended | Stream, walked |
| --- | --- | --- | --- | --- |
| Full, 2^18 answers: checksum, then status | 305 (273–370) | 347 (312–488) | 147 (111–148) | **110** (98–134) |
| the same, never asking for the status | 280 (267–351) | 142 (134–195) | 113 (105–151) | **107** (100–127) |
| first answer | 169 (159–222) | 3.3 | 3.2 | 3.4 |
| status alone | 193 (165–249) | 91 (90–117) | 97 (94–123) | 86 (82–105) |
| status, then checksum | 325 (267–374) | 352 (268–396) | 192 (165–210) | 153 (142–192) |
| Cut on the left, 2^17 answers: checksum, then status | 147 (130–183) | 183 (144–200) | 76 (58–78) | **52** (50–67) |
| **status alone** | 81 (67–100) | **3.5** (3.2–4.5) | 51 (49–68) | 45 (42–57) |
| A cut before each of 2^16 answers: checksum, then status | 114 (105–157) | 155 (123–168) | 73 (69–100) | **64** (58–90) |
| 2^17 failures, then one answer: first answer | 55 (54–56) | 46 (44–62) | 40 (39–55) | 41 (41–43) |
| Chain to the right, 4,000: checksum, then status | 158 (152–224) | 161 (151–170) | 160 (147–171) | 155 (149–284) |
| Chain to the left, 4,000: checksum, then status | 249 (233–304) | **681** (624–987) | 242 (230–324) | **155** (150–194) |
| `triangle 128`, fuel 129: checksum, then status | 282 (275–411) | 267 (262–285) | 266 (252–359) | 251 (239–257) |
| `triangle 128`, fuel 64: status alone | 34 (28–41) | **4.4** (3.8–5.4) | 28 (26–46) | 27 (26–36) |
| `upTo 600`: checksum, then status | 313 (294–324) | 304 (295–385) | 300 (297–382) | 301 (282–381) |

- **Most of the gain is the collector's.** On the full tree it takes 177 ms of the strict join's time, 223 of the waiting one's and 12 of the walk's. The walk also allocates less: 174 MB against 300 and 332.
- **On the right-hand chain, `triangle` and `upTo` I claim no difference in time** for reading all answers. Looking up decisions in the list takes most of it.
- **Appending pays for depth.** On the left-hand chain it allocates 647 MB, as `++` does with both joins, and the walk 2 MB.
- **The frozen reference costs what today's runtime does:** 305 and 299 ms on the full tree, with equal allocation, and overlapping ranges on all nine trees.

Every demand, with allocation, copying, numbers of collections and memory held, is in [`measured.txt`](../../agda/ca13a/recorded/measured.txt), and every sample in [`samples.csv`](../../agda/ca13a/recorded/samples.csv). No timed run reached a limit.

## 5. Memory

Most live data in MB, from separate runs that collect about every 64 KB ([`memory.txt`](../../agda/ca13a/recorded/memory.txt)). The appended stream is like the walked one, except where it is named.

| Tree | Demand | Strict join | Waiting join | Stream, walked |
| --- | --- | ---: | ---: | ---: |
| Full, 2^14 / 2^16 / 2^18 answers | checksum, then status | 2.3 / 9.0 / 35.7 | 4.8 / 20.5 / 88.1 | **0.04 / 0.04 / 0.04** |
| | checksum, never the status | 2.3 / 9.0 / 35.7 | 0.07 / 0.07 / 0.08 | 0.04 / 0.06 / 0.07 |
| | status, then checksum | 2.3 / 9.0 / 35.6 | 2.5 / 10.0 / 39.9 | 1.2 / 4.7 / 18.9 |
| A cut before each of 2^15 answers | checksum, then status | 6.6 | 11.7 | **0.04** |
| | status, then checksum | 6.6 | **0.07** | 2.4 |
| Chain to the left, 500 / 1,000 / 2,000 | checksum, then status | 0.14 / 0.24 / 0.41 | **3.1 / 12.2 / 48.3** | 0.11 / 0.19 / 0.39 |
| Chain to the right, 1,000 / 2,000 / 4,000 | checksum, then status | 0.20 / 0.34 / 0.66 | 0.26 / 0.50 / 0.97 | 0.10 / 0.19 / 0.38 |
| `upTo` 150 / 300 / 600 | checksum, then status | 0.35 / 1.18 / 4.43 | 0.10 / 0.13 / 0.20 | 0.06 / 0.07 / 0.09 |

About 0.04 MB is what the program needs for an empty request. On chains the stream grows with the depth, since the path's decisions are alive.

**What the waiting join keeps alive.** GHC's census of the heap ([`census.txt`](../../agda/ca13a/recorded/census.txt)) shows mostly list cells, then outcomes, then computations still to be done. A `both` that nobody has asked for holds its two outcomes, and each of them holds its own list of answers. So it isn't the statuses that are large, but **the answers that hang on them**. If the status is never asked for, nothing piles up.

**Why this becomes quadratic.** `++` copies the left list at each choice. On a left-hand chain of n choices the outcomes waiting there hold lists of 1, 2, … n answers. That is n²/2 cells of 24 bytes, or 48 MB for n = 2,000, and 48.3 were measured. With n = 4,000 an ordinary run saw 126 MB alive and had 264 MB from the system, where the strict join had 9.4. The generated programs measured here don't have this shape. One that puts its recursive side first would.

**Asking a stream for its status first** is the wrong use of it. The whole stream is kept for the second pass. That is about half of what the joins hold on the full tree, and it grows as fast.

**Two separate searches don't help either,** when they are given the same tree. I tried the status from the waiting join and then the checksum from a stream. On the full tree 31.5 MB stayed alive, and the census shows why: it is the tree itself, which the second search still needs. After a cheap cut on the left, little of the tree has been built, and memory stays below 0.1 MB.

**One thing I didn't trace to its cause.** On `triangle 128`, asking for the status alone holds about 6 MB with every variant, and reading all answers with a stream or the waiting join 0.4 to 2.5. The census shows computations whose values nobody asked for. So it belongs to the generated tree, and not to the stream.

## 6. Predictions

They were committed before any clock was read ([trace](../trace/CA13A.md)). Prediction 1 was right for branching trees and wrong for chains, where the streams grow with the depth. It also missed the quadratic case. The other five came out as predicted.

## 7. Decision wanted, and what it touches

1. **The stream as a second consumer interface.** I recommend it for the study. It would be a module of its own and leave `Outcome`, the certificates and all comparators as they are.
2. **The plan to make the runtime's `join` wait.** Tim agreed to it on 24 December, before this finding. The waiting join is still the best for a first answer or a status after an early cut. But it is the worst of the four for all answers and then the status, by a constant on bushy trees and without bound on left-hand chains. With the stream there is a choice that wasn't there before: leave the runtime's `join` strict, serve early answers and full passes by the stream, and use CA10C's search where the status alone is wanted. I recommend that the joint review compares this with the change of the runtime.

**Remaining work, if the interface is adopted:** the same walk with the compressed store, which is the study's second store. The walk touches the store only through `decided` and `∷`, so I expect no difficulty, but I haven't done it. CA11F's machine can pause and resume, which this stream can't.

## 8. Classes, trust and limits

| Class | Modules | Checked by |
| --- | --- | --- |
| Verified core | `Strict`, `Stream`, `Agreement`, `Work`, `Trees`, `Controls` | `caf2/run.sh roots`: exit 0, options `--safe --cubical-compatible` |
| Executable support | `Demands`. It uses `primForce` from `Agda.Builtin.Strict` for the running checksum alone | `check.sh`. CAF2's core check refuses it for that import and for nothing else, as it should |
| Neither | The drivers `Main` and `Marked`, for their postulates of input, output and the note | Compiled and run |

`Agreement` reaches only `Kics.Base`, `Kics.Bag`, `Kics.Runtime`, `CA10C.Postponed`, `Strict`, `Stream` and eight plain builtins. The others reach the generator and `Agda.Builtin.Reflection` too, through `CA10D.Workloads`. No core module imports `Demands`. The strict fold is proved to give the value of `fold` (`Demands.fold!-same`). That says nothing about evaluation, which is observed and not proved. The inventory of CAF3 isn't changed; [`roots.txt`](../../agda/ca13a/roots.txt) lists the classes for the coordinator.

- One shared virtual machine (Intel Xeon at 2.30 GHz, four processors), Agda 2.8.0.2, GHC 9.12.4 with Agda's `-O`. Nothing else ran in it. I can't see the physical host. I claim no difference in time below about 30%.
- Live data is seen at collections, so each figure is a lower bound.
- Only the list of decisions was used as a store.
- The bushy trees and the chains are written by hand. `triangle` and `upTo` are generated.

## 9. To repeat it

```
agda/scripts/check.sh
agda/caf2/run.sh roots $(grep -v '^#' agda/ca13a/roots.txt)
nix-shell agda/toolchain.nix --run 'python3 agda/ca13a/stream.py check'       # 1 to 2 minutes
nix-shell agda/toolchain.nix --run 'python3 agda/ca13a/stream.py memory'      # 2 to 3 minutes
nix-shell agda/toolchain.nix --run 'python3 agda/ca13a/stream.py census'
nix-shell agda/toolchain.nix --run 'python3 agda/ca13a/stream.py measure 7 samples.csv'      # 10 minutes, alone on the machine
python3 agda/ca13a/stream.py summary agda/ca13a/recorded/samples.csv
```

The smallest checked witness is `Controls.cut-then-1`: a cut, then a success, `yield 7 (done cut)`.

All seven parts of `check.sh` passed on the base with these files, in three runs of two or three parts. There were no failures in the baseline. A first attempt at `measure` was stopped, because it began with a round of very frequent collections that took too long. I removed that round and started again. The recorded file is the whole second run.
