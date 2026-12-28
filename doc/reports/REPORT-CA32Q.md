# Report: step CA32Q (a hunt with a limit on its work, then settling from the report)

28 December 2026 · Claude for Timothy Barbour · Brief CA32Q in [`doc/TASK-AGDA-CA32.md`](../TASK-AGDA-CA32.md) (PR 1315) · Joins [CA31Q](REPORT-CA31Q.md) and [CA32C](REPORT-CA32C.md) · Trace [`doc/trace/CA32Q.md`](../trace/CA32Q.md) · Base `45492774` · Sources [`agda/clients/CA32Q/`](../../agda/clients/CA32Q), [`agda/test/refused/CA32Q/`](../../agda/test/refused/CA32Q), [`agda/ca32q/`](../../agda/ca32q)

## 1. Answer

**With the index and one limit on its work, the hunt wins much and loses little.** Median milliseconds, with 3.3 for the start:

| Question | Settled at once | CA31Q, 2 probes with a list | Credit 200,000, any number of probes |
| --- | --- | --- | --- |
| Dependent, long: a path after 2 probes | 237.6 | 30.4 | **12.0** |
| Two-hidden, long: the path leaves the guide twice, after 124 probes | 134.0 | 138.5 | **10.3** |
| Dependent, up to 2: no path | **17.3** | 19.9 | 20.6 |
| Dependent, no answers, cut: no path | **6.1** | 6.6 | 13.2 |

**The reply is the same for every credit,** also for none: answers, order, repetitions and status are the ordinary search's. This is proved without a premise about the query.

**The credit is a real limit, and that is proved too.** The hunt passes at most as many choices as it has credit, for every tree and every number of probes. The credit also pays for each bit that is compared or written in the index.

**The most that the hunt lost was about 7 ms** with a credit of 200,000. That was for a dependent draw without a path.

**The ordinary search is still much faster** for computed numbers (21.7 ms for 152.6) and for the dependent draw with 62 answers (24.8 for 66.0). So I propose no adoption. If a one-search client is ever installed, I suggest this one, with a credit instead of a fixed number of probes.

## 2. What runs

`Join.capped` makes one list of keys and one report, as CA31Q does. If the report leaves the status open, CA32C's hunt runs with two limits: a number of probes, and one credit for all of them. A unit is paid for

- each choice that is passed,
- each bit of a key that is compared in the index,
- each bit that is written when a key is decided, for both sides at once.

If something can't be paid, the hunt is interrupted. Then, and also if it finds no path, the status is settled from the same report.

The hunt gives its reply without a proof. The theorems below say why the reply may be used.

## 3. The theorems

| Statement | Name |
| --- | --- |
| **The outcome is the ordinary search's,** for every offer, solver budget, fuel, number of probes, credit, guide and earlier decisions | `Right.ask-capped-right` |
| Any two choices of these limits and guides give the same reply | `Right.same-reply` |
| **A hunt has a fixed cost.** With at least that credit it says what CA32C's hunt says, and exactly the rest is left. With less it is interrupted | `Credit.hunt-is`, `enough-credit`, `short-credit` |
| With enough credit the client is CA31Q's with the same probes. With less it is the landed one that settles at once (CA23Q) | `Right.with-enough`, `with-less` |
| The same without a probe | `Right.no-probe` |
| The cost is CA32C's two counts together: choices passed, and bits read | `Credit.cost-both`, `over-both` |
| **An interrupted hunt too passes at most as many choices as its credit** | `Credit.hunt-walks-low` |
| **The report, the hunt and settling together take at most the nodes of the ordinary search, and the credit** | `Bound.at-most-credit` |
| Each reply and page is that of all of CA30Q's policies | `Desk.capped-same`, `page-same` |

CA31Q's limit was the number of probes times the height of the guard's tree. This one doesn't depend on the tree. It counts what the model's functions do. Making the list of keys and the guard's tree isn't in it, nor the solver's work.

## 4. Closed cases

- **Two departures:** in `two-hidden` each of two draws is hidden behind a coin of its own, and the usual path hides both. With draws up to 1 the fifth probe finds the path. All parts that leave the guide once come first.
- **One unit less:** that hunt costs 97. With 97 it finds the path and nothing is left. With 96 it is interrupted, and 999 probes don't help. The client's reply is the same with 97, with 96 and with 0.
- **The hunt wins:** CA31Q's `bundle 99 1 4` takes 23 choices for 84 nodes, and costs 246. With 50 it is lost after 6 choices.
- **The hunt loses:** for `crossed` there is no path. It passes 12 choices for 4 nodes, and 3 with a credit of 10.
- **Two refused files,** each with an accepted neighbour: a path found with one unit too few, and an interruption taken for a search that ends.

## 5. Comparison

**235,385 replies of the compiled program** agree with an account in Python that pays as it goes, 89,162 of them after decisions. 127,151 are of the hunt alone, with the probes that it needed and the credit that is left. Of these 54,948 find a path, 2,658 know that there is none, 29,807 run out of probes and 39,738 out of credit.

What a whole hunt from the usual path takes in these small questions:

| Question | A path: at most so many probes, and credit | None: the same |
| --- | --- | --- |
| Change, weighed, kept-and-read, kept-only | 1; 59 | |
| Bundle | 2; 66 | 12; 330 |
| Crossed | | 4; 64 |
| Both-after, one-after | 2; 32 | 6; 50 |
| Two-hidden | 6; 162 | |

## 6. Work

GHC's counts. "Bits" are the calls that look one up in the index. "Keys compared" are the calls of `sameID` in the whole program, for the lookups in lists of decisions:

| Question | At once: search calls; keys compared | Credit 200,000: choices; bits | Then: search calls; keys compared | The whole hunt costs |
| --- | --- | --- | --- | --- |
| Computed, up to 120, cut | 3,781; 2,461,960 | 120; 14,400 | 0; 0 | 43,440, a path |
| The same, with a guide that misses | 3,781; 75,091,120 | 122; 14,406 | 0; 72,629,160 | 43,446, a path |
| Dependent, long, cut | 29,906; 50,730,743 | 607; 91,228 | **0; 0** | 183,038, a path |
| Dependent, up to 2, no path, cut | 9,068; 2,412,550 | 3,921; 177,286 | the same | 1,086,773, none |
| Dependent, no answers, ends | 38,861; 1,615,482 | 10,676; 141,360 | the same | 496,920, none |
| Dependent, no answers, cut | 7,439; 229,696 | 10,676; 141,360 | the same | 496,920, none |
| Dependent, 62 answers, cut | 2,622; 649,503 | 10,676; 141,360 | the same | 496,920, none |
| Both-after, ends | 163; 42,803 | 81; 3,206 | the same | 9,854, none |
| Both-after, cut | 119; 18,103 | 81; 3,206 | the same | 9,854, none |
| Two-hidden, cut | 1,641; 335,834 | 163; 5,140 | 0; 0 | 15,970, a path |
| Two-hidden, long, cut | 14,521; 26,252,314 | 483; 44,180 | **0; 0** | 134,210, a path |

- The hunt's choices and bits are exactly the account's, for all credits. The report is made once in every column.
- **Settling itself looks keys up in a list,** and for the long questions that is most of what is compared. An index there would be the next thing to try.
- In the second line the program compares keys to read the guide that is named in the request.

## 7. Time

Median milliseconds of seven interleaved rounds after a warm-up. In the columns with a credit the number of probes isn't a limit:

| Question | At once | 2 probes, list | 2 probes | 128 probes | Credit 1,000 | 20,000 | 200,000 | Ordinary |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Computed, up to 120, cut | 161.9 | 154.0 | 148.5 | 149.2 | 161.8 | 165.0 | 152.6 | **21.7** |
| The same, with a guide that misses | 479.5 | 467.1 | 466.9 | 461.9 | 473.3 | 475.8 | 465.1 | **340.7** |
| Dependent, long, cut | 237.6 | 30.4 | **11.9** | 11.8 | 238.0 | 235.0 | 12.0 | 255.6 |
| Dependent, up to 2, no path, cut | 17.3 | 19.9 | 17.7 | 25.3 | 17.3 | 17.5 | 20.6 | 22.1 |
| Dependent, no answers, ends | 15.3 | 15.3 | 15.0 | 16.6 | 14.9 | 14.8 | 21.5 | 26.9 |
| Dependent, no answers, cut | 6.1 | 6.6 | 6.6 | 7.9 | 6.3 | 6.7 | 13.2 | 8.2 |
| Dependent, 62 answers, cut | 60.0 | 59.9 | 59.8 | 62.4 | 59.9 | 59.9 | 66.0 | **24.8** |
| Both-after, ends | 3.8 | 4.3 | 3.9 | 4.3 | 3.8 | 3.8 | 4.3 | 3.1 |
| Both-after, cut | 3.7 | 3.8 | 3.8 | 3.8 | 3.7 | 3.8 | 3.7 | 3.2 |
| Two-hidden, cut | 6.2 | 6.1 | 6.1 | **3.8** | 6.0 | 3.8 | 4.3 | 5.5 |
| Two-hidden, long, cut | 134.0 | 138.5 | 135.6 | **9.8** | 134.0 | 135.6 | 10.3 | 128.5 |

- **Two probes aren't always enough.** For `two-hidden` they find nothing, and all that they cost is lost.
- **Too small a credit costs little and wins nothing.** With 20,000 the long questions are settled as before.
- **The index makes a lost hunt cheap:** 128 probes added at most 8 ms here. With a list they added 47 in CA31Q's measurement, on another machine.
- With a credit of 200,000 the hunt allocates up to 17 MB more where it is lost.
- Differences of a few milliseconds are within the spread.

[`measured.txt`](../../agda/ca32q/measured.txt) has the ranges and allocations, [`recorded.txt`](../../agda/ca32q/recorded.txt) the counts and [`raw.csv`](../../agda/ca32q/raw.csv) every sample. No request was stopped by a time limit. I didn't measure live memory.

## 8. Limits

- **A credit of 200,000 fits the questions that I have.** I chose it after I had seen what their hunts cost, 183,038 at most for a path. It is no default, and nothing here says what other queries need.
- **The credit counts steps, not time.** In the lost hunts of this table 200,000 units took between 3 and 7 ms.
- **Both new indexes are paid for when a key is decided,** though the compiled program makes the second one only if a later probe needs it. So the hunt often does less than it pays for.
- **The client can't know beforehand whether a path exists.**

## 9. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca32q/roots.txt)`: exit 0.
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca32q/run.py check'`: a few minutes, nearly all of it for compiling. `run.py measure 7 <raw.csv>` takes about as long, and `run.py table agda/ca32q/raw.csv` prints the recorded times. I recorded the files with the functions of `run.py` on two builds of these sources that I had kept.
- `python3 agda/caf3/gate.py inventory --base 45492774fb58b0bab947166960b14c2fdfbb2862`: passed.
- `CLEAP_AGDA_BASE=45492774fb58b0bab947166960b14c2fdfbb2862 agda/scripts/check.sh` runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. Times: an Intel Xeon at 2.30 GHz, nothing else of mine running.
