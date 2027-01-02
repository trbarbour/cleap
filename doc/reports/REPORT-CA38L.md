# Report: step CA38L (the global verdict carried beside the queues)

1 January 2027 · Claude for Timothy Barbour · Brief: CA38L in `doc/TASK-AGDA-CA38.md` (PR 1701) · Builds on [CA37S](REPORT-CA37S.md), [CA36H](REPORT-CA36H.md) and [CA37D](REPORT-CA37D.md) · Trace [`doc/trace/CA38L.md`](../trace/CA38L.md) · Base `ee6f58ca95016c5ff6ebb078d4919f7ee78657e3` · Sources [`agda/clients/CA38L/`](../../agda/clients/CA38L), [`agda/test/refused/CA38L/`](../../agda/test/refused/CA38L), [`agda/ca38l/`](../../agda/ca38l)

## 1. Answer

**Carry the verdict.** CA37S tests the whole ledger again at each look. With CA36H's test carried from look to look, a caller reads and publishes exactly the same, and saves most of a frequent look's cost.

| Looks | Time, against a new test at each look |
| --- | --- |
| After each solve, twelve regions, after the client's own rounds | **39 to 50% less** |
| After each solve, twelve regions, and the regions ask everything | 17% less |
| After each 16 solves, one large region | **82% less** (1.1 s instead of 6.0 s) |
| One look in the end | The same |

**Looking stays nearly free.** With a look after each solve and twelve regions, the carried test takes at most 2% of the whole time. Testing anew takes 17 to 51%.

**A finding that I didn't expect: with two regions or more, the verdict tells nothing that the queues don't say.** That holds in all 16,335 families that were compared. It isn't proved.

**With one region the verdict matters, and the region's own queue says even more.** CA37S doesn't read that queue. If credit runs out early, reading it leaves 22% less between the limits, over all compared families. Read at frequent looks it is expensive: 8.2 s instead of 1.1 s for a large region. For one look in the end it takes 5% more time.

## 2. How it works

- **What is carried:** the pairs and triples that have no answer yet, the sum of the others, and the groups of four that are still open. They are of the whole family.
- **At a look** only these are read again. A `glance` stops at the first one that is open, and a `sweep` goes through all.
- **Between two looks** nothing is done for it. It isn't told of an answer, an empty pair, a split or another next question.
- **If the client's own limits meet,** it isn't read at all.
- **All else is CA37S's:** the client, the queues, the pace, and the cut with all that was published before.

## 3. What is proved

For any credit, budget, parts, pace, order of the regions and kind of look.

| Statement | Name |
| --- | --- |
| **The verdict is as fresh as if it were made now,** from the ledger that CA37D's client has after the same solves | `Right.fresh-after-each`, `Blocks.blocks-fresh` |
| **Without what is carried, the client is CA37S's,** with the same state, queues and published limits | `Right.publishes-the-same` |
| What is published is the cut of fresh readings of the whole ledger and of the regions, one for each look | `Blocks.reading` |
| It never gets wider | `Right.never-wider` |
| It holds the number of the union | `Blocks.published-around` |
| Whose turn it is, the budget, the payments and the next question don't matter to what is carried | `Right.another-request` |
| A region that waits isn't passed over for ever | `Served.its-turn-comes-too` |
| A look with no test, which reads all queues, holds the number too | `Simpler.sum-right` |
| While the test has no number, such a look says at least as much. With two queues or more it says the same | `Simpler.as-good`, `the-same` |

**The premises of fairness are CA37S's,** and nothing that is carried is among them:

- The regions take turns. The order by size has no such promise.
- The region is there, isn't done and isn't asked, and *p* stays paid for it.
- No credit was left over before, and credit and budget then pay for a probe with each of *a* further solves.
- *a* is more than *r* · (*p* + 1), for the *r* regions in the end.

Then it doesn't wait for all of these solves. The looks may lie anywhere.

**Not proved:** that reading all queues says as much as the test if the test has a number.

## 4. Controls

All hold by `refl`. They are the smallest families that the comparison found for each effect.

| Case | Result | Name |
| --- | --- | --- |
| **An empty bridge.** Four blocks, before and after the fifth solve | One queue and two pairs open, then two queues and one pair open. Limits 20 to 28 both times | `bridge` |
| Carried over the bridge, or first looked at behind it | The same | `over-the-bridge` |
| **Another next question.** The third solve | The limits stay 12 to 28, and the next pair is another one | `another-question` |
| **Only the test and the queue have the number.** Four blocks, eight solves | The client says 7 to 8, the test 8, the queue 8 | `by-the-test` |
| One solve earlier | No number: one triple is missing | `one-missing` |
| **The only queue knows more than the test.** Three equal blocks, one solve | The test has no number, and 1 to 3 is published. The queue says 1 to 2 | `one-queue` |
| **Two looks at five blocks** | Together 8, and the second one alone reads 7 to 8 | `both-looks` |
| A glance and a sweep after the first solve | 5 and 3 still open, the same limits | `two-ways` |

**Refused,** each with a passing neighbour: the test still waits for the empty bridge (`BridgeMissed`), it has its number one solve too soon (`TooSoon`), and CA37S publishes what the only queue says (`OneQueue`).

## 5. Compared

[`run.py`](../../agda/ca38l/run.py) asks each request in five ways: tested anew, carried with either kind of look, and two ways with no test. CA37D's account from the rows judges the payments and every number.

- **The first three give the same lines** for 6,638 families of five blocks (which stand for all 286,607 on three bits), 8,197 others and 1,500 on two sides. Each has four orders of asking, the whole credit or a cut one, and three rhythms of looks.
- **The other two do the same work.** Where all queues are read, no look says less than with the test.

**What the test tells beyond the client and two or more queues,** with the whole credit and looks after each solve, in rotation:

| Families | Looks | Only the test has the number | Of these in a family that ends with two regions or more | The only queue says more than the test |
| --- | --- | --- | --- | --- |
| Five blocks on three bits, all | 6,305,354 | 48,612 | **0** | 1,055,749 |
| Others | 120,282 | 876 | **0** | 14,694 |
| Two sides | 112,121 | 570 | **0** | 10,901 |

**Why, I think:** four blocks that all touch lie in one region. So what the test adds up falls apart into the same sums for the regions, and each region's own test has its number too.

**How far apart the published limits are in the end,** summed over all families, with a credit that is cut at random:

| Families | One look: the test | One look: all queues | A look after each solve: the test | All queues |
| --- | --- | --- | --- | --- |
| Five blocks on three bits, all | 570,240 | 445,248 | 569,856 | 439,008 |
| Others | 17,090 | 13,473 | 17,082 | 13,361 |
| Two sides | 6,157 | 4,852 | 6,133 | 4,726 |

- **The reason:** the client looks at its own limits only between its rounds, and a queue is read from the newest ledger.
- **If the regions ask everything,** the client has no rounds, and the only queue hardly ever says more: in 4 looks on two sides and in 192 of the five blocks.

## 6. Counted

Cells that are looked up in a ledger. The last column is what the verdict costs: the difference from the same client without it.

| Request | Looks | Tested anew | Carried, glance | Carried, sweep | No test | The verdict: anew, then carried |
| --- | --- | --- | --- | --- | --- | --- |
| Twelve regions, one probe each | After each solve, 194 | 1,489,626 | 523,402 | 615,438 | 509,863 | 979,763, then 13,539 |
|  | After each 16, 14 | 532,190 | 468,832 |  | 464,626 | 67,564, then 4,206 |
|  | In the end, 2 | 448,439 | 446,989 |  | 443,003 | 5,436, then 3,986 |
| Twelve, one of them blocked | After each solve, 240 | 2,754,372 | 1,196,439 | 1,376,215 | 1,180,116 | 1,574,256, then 16,323 |
| Forty planes, one region | After each 16, 183 | 19,305,988 | 1,589,782 | 4,397,510 | 1,501,039 | 17,804,949, then 88,743 |
|  | In the end, 2 | 1,731,971 | 1,587,348 | 1,588,412 | 1,501,039 | 230,932, then 86,309 |

- **A glance is enough.** A sweep reads more and publishes the same.
- **Without the verdict the forty planes stay at 4,006 to 4,078.** With it they are 4,078. Their queue has that number too, but reading it at each 16th solve takes 22,418,814 cells.

## 7. Measured

Elapsed milliseconds: median of seven interleaved rounds after a warm-up, and the range. The whole process is timed. Starting and stopping takes 0.7 ms. None was stopped. Live data is the largest in one more run with frequent full collections (`-G1 -A64k -F0.1`).

| Request | Looks | Tested anew | Carried, glance | No test | Live MB: anew, carried, none |
| --- | --- | --- | --- | --- | --- |
| Twelve regions, one probe each | After each solve | 801 (772 to 814) | **403** (383 to 409) | 395 (367 to 402) | 2.0, 2.0, 2.0 |
|  | After each 16 | 408 (391 to 518) | 380 (358 to 384) | 382 (361 to 431) | 2.0, 2.0, 2.0 |
|  | In the end | 383 (369 to 385) | 387 (375 to 417) | 373 (369 to 393) | 2.0, 2.0, 2.0 |
| The same, and the regions ask everything | After each solve | 2,034 (1,952 to 2,104) | **1,693** (1,593 to 1,725) | 1,680 (1,629 to 1,744) | 2.0, 2.0, 2.0 |
| Twelve, one of them blocked | After each solve | 1,853 (1,747 to 1,898) | **1,123** (1,060 to 1,142) | 1,115 (1,062 to 1,170) | 3.0, 3.0, 3.0 |
|  | After each 16 | 1,136 (1,064 to 1,233) | 1,103 (1,036 to 1,133) | 1,103 (1,026 to 1,157) | 2.9, 2.9, 2.9 |
|  | In the end | 1,080 (1,025 to 1,154) | 1,078 (1,027 to 1,124) | 1,063 (1,019 to 1,088) | 2.9, 2.9, 2.9 |
| The same, and the regions ask everything | After each solve | 3,795 (3,632 to 3,917) | **3,146** (3,065 to 3,277) | 3,144 (3,066 to 3,222) | 3.0, 3.0, 3.0 |
| Forty planes, one region | After each 16 | 6,022 (5,777 to 6,129) | **1,065** (994 to 1,079) | 1,025 (972 to 1,062) | 1.0, 1.6, 1.0 |
|  | In the end | 1,080 (1,032 to 1,130) | 1,042 (1,019 to 1,052) | 1,013 (970 to 1,043) | 0.9, 1.0, 0.9 |

- **For the forty planes** *no test* reads the client's own limits only. Reading their queue after each 16 solves takes 8,181 ms (7,708 to 8,313), and once in the end 1,094 ms (1,042 to 1,106).
- **Live data grows only there,** by 0.6 MB with frequent looks: the list of what is still open.

[`times.txt`](../../agda/ca38l/times.txt) has all rows with allocation, and [`raw.csv`](../../agda/ca38l/raw.csv) the samples.

## 8. Limits

- The equality of queues and verdict for two regions or more is a comparison over small families, not a theorem.
- Families have up to 11 blocks in the comparison and 40 to 69 in the timings.
- The timings are for one machine. Differences under 5% are within its noise.
- What the compiled program does was compared and measured, not proved.

## 9. Checks

| Check | Result |
| --- | --- |
| All modules of `clients/CA38L` and the three refused files | Accepted, and refused with their messages |
| `agda/caf2/run.sh roots` with the six core modules | Passed |
| `agda/caf3/gate.py inventory --base ee6f58ca…` and `scripts/check-trace.sh` | Passed |
| `run.py record`, all comparisons and counts | Passed |
| 17 planted faults in the client, each in a copy | All refused by Agda |
| `mypy --strict` on `run.py` | Passed |
| `agda/scripts/check.sh` with all parts | Not run here. CI runs its parts on the PR |

**Trusted for sections 5 to 7 only:** the reader of requests, `primForce`, Agda's compiler, GHC and the Python account. No postulate, hole, primitive or builtin binding, and no unresolved assumption in the core.

## 10. Recommendation

1. **Carry the verdict with a glance,** wherever a caller looks more than once.
2. **With one region, read its queue once in the end as well.** That is safe (`sum-right`), and the published limits never get wider. This client doesn't do it yet.
3. **Next, if wanted:** prove that two queues or more say all that the verdict says. Then a caller with several regions needs no global verdict at all.
