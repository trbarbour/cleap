# Report: step CA31Q (a few probes, then settling from the report)

28 December 2026 · Claude for Timothy Barbour · Brief CA31Q in [`doc/TASK-AGDA-CA31.md`](../TASK-AGDA-CA31.md) (PR 1259) · Joins [CA31B](REPORT-CA31B.md) and [CA31C](REPORT-CA31C.md) · Trace [`doc/trace/CA31Q.md`](../trace/CA31Q.md) · Base `2856fe77` · Sources [`agda/clients/CA31Q/`](../../agda/clients/CA31Q), [`agda/test/refused/CA31Q/`](../../agda/test/refused/CA31Q), [`agda/ca31q/`](../../agda/ca31q)

## 1. Answer

**Two probes before settling can save much and cost little.** Median milliseconds:

| Question | Settled at once | 2 probes | 128 probes |
| --- | --- | --- | --- |
| Dependent, long: there is a path | 328.4 | **40.8** | 40.4 |
| Dependent, up to 2: no path | **23.3** | 26.9 | 70.8 |
| Dependent, no answers: no path | **20.9** | 21.2 | 26.3 |

**The reply is the same for any number of probes,** also for none: answers, order, repetitions and status are the ordinary search's. This is proved without a premise about the query.

**What the probes can add is limited, and that is proved too.** Each probe passes at most as many choices as the longest path of the guard's tree has.

**Probing loses where no path is a witness.** Then the client has done the probes for nothing. In a small closed case it passes 12 choices, where settling takes 4 nodes.

**If one of these one-search clients is ever installed, I suggest this one with two probes.** I propose no adoption now. For computed numbers and for the dependent draw with 62 answers the ordinary search is still more than twice as fast.

## 2. What runs

`Join.joined` makes one list of keys and one report. Then it asks in turn, and stops at the first that tells the status:

1. Did the search itself run out of fuel, was nothing skipped, or is there fuel for all keys?
2. Does CA31C's hunt find a path with the given number of probes? Then "cut".
3. Otherwise the ordinary search goes through the subtrees that the report has as skipped, until one is cut (CA31B).

A hunt that found nothing, or stopped, is to CA31B a path that is refused. So both landed parts are used as they are.

## 3. The theorems

| Statement | Name |
| --- | --- |
| **The outcome is the ordinary search's,** for every offer, solver budget, fuel, number of probes, number of keys decided at once, guide and earlier decisions | `Right.ask-joined-right` |
| Any two hunts and solver budgets give the same reply | `Right.same-reply` |
| Without a probe it is the landed client that settles at once (CA23Q), for any route and tree | `Right.no-probe` |
| Each reply and page is that of all of CA30Q's policies | `Desk.joined-same`, `page-same` |
| A hunt with n probes passes at most n times the height of its tree | `Bound.hunt-low` |
| **The report, the hunt and settling together take at most the nodes of the ordinary search, and n times that height** | `Bound.at-most-added` |

The last two are about the model's functions, for a query with its decisions taken. They count nodes that a search visits and choices that a hunt passes. They don't count the solver's work, the list of keys, looking up decided keys, or the small searches of a hunt that decides several keys at once.

## 4. Closed cases

- **Probing wins:** `bundle 99 1 4` with 5 units of fuel. Settling visits 84 nodes. The second probe finds a path after 23 choices, and nothing is settled. With one probe its 15 choices are lost.
- **Probing loses:** `crossed 9` with 1 unit. The draws exclude each other, settling visits 4 nodes, and two probes pass 8 choices. Four probes pass 12, and then the hunt knows that there is no path.
- **Two refused files,** each with an accepted neighbour: a hunt without a path taken for "cut", and lost probes said to cost nothing.

## 5. Comparison

**76,032 replies of the compiled program** agree with the account in Python of CA30Q and CA31C, 27,216 of them after decisions.

What two probes from the usual path do in these small cases, where the report leaves the status open:

| Question | Open | A path is found | No path: the search ends; it is cut |
| --- | --- | --- | --- |
| Change, weighed, kept-and-read, kept-only | 583 | 583 | 0; 0 |
| Bundle | 457 | 358 | 44; 55 |
| Crossed | 51 | 34 | 10; 7 |
| Both-after | 131 | 92 | 15; 24 |
| One-after | 145 | 98 | 19; 28 |

So probing is lost for some dependent draws and for draws that exclude each other. How often that is for real queries I can't say.

## 6. Work

GHC's counts of calls: the choices that the hunt passes, then the ordinary search. A probe that comes to an end makes one call. "Searched again" is CA31C's client.

| Question | At once | 1 probe | 2 probes | 128 probes | 2 probes, searched again | Ordinary |
| --- | --- | --- | --- | --- | --- | --- |
| Computed, up to 120, cut | 0; 3,781 | 120; 0 | 120; 0 | 120; 0 | 120; 0 | 3,781 |
| The same, with a guide that misses | 0; 3,781 | 3; 3,782 | 122; 1 | 122; 1 | 122; 1 | 3,781 |
| Dependent, long, cut | 0; 29,906 | 453; 29,907 | **607; 1** | 607; 1 | 607; 1 | 29,906 |
| Dependent, up to 2, no path, cut | 0; 9,068 | 186; 9,069 | 372; 9,070 | 8,432; 9,196 | 372; 9,070 | 9,068 |
| Dependent, no answers, ends | 0; 38,861 | 90; 38,862 | 162; 38,863 | 4,758; 38,989 | 162; 38,863 | 38,861 |
| Dependent, no answers, cut | 0; 7,439 | 90; 7,440 | 162; 7,441 | 4,758; 7,567 | 162; 7,441 | 7,439 |
| Dependent, 62 answers, cut | 0; 2,622 | 90; 2,623 | 162; 2,624 | 4,758; 2,750 | 162; 35,561 | 35,559 |
| Both-after, ends | 0; 163 | 41; 164 | 81; 165 | 81; 245 | 81; 165 | 163 |
| Both-after, cut | 0; 119 | 41; 120 | 81; 121 | 81; 201 | 81; 121 | 119 |

The calls of the search with a solver are the same in all columns but the last, so the report is made once.

## 7. Time

Median milliseconds of seven interleaved rounds after a warm-up, with 4.0 ms for the start. "A path tried" is CA31B's client with the hunt's guide as its path:

| Question | At once | 1 probe | 2 probes | 16 probes | 128 probes | 2 probes, searched again | A path tried | CA29Q | Ordinary |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Computed, up to 120, cut | 215.9 | 202.5 | 201.6 | 200.7 | 201.9 | 206.9 | 199.7 | 178.6 | **29.0** |
| The same, with a guide that misses | 666.2 | 659.9 | 645.7 | 654.7 | 647.0 | 647.1 | 660.5 | 627.9 | **482.3** |
| Dependent, long, cut | 328.4 | 357.4 | **40.8** | 40.5 | 40.4 | 40.1 | 329.3 | 329.5 | 353.0 |
| Dependent, up to 2, no path, cut | **23.3** | 25.4 | 26.9 | 28.4 | 70.8 | 33.6 | 23.4 | 24.0 | 30.4 |
| Dependent, no answers, ends | **20.9** | 21.7 | 21.2 | 22.1 | 26.3 | 37.9 | 21.9 | 21.2 | 36.4 |
| Dependent, no answers, cut | **8.6** | 8.9 | 8.7 | 10.3 | 14.7 | 13.5 | 8.7 | 8.9 | 11.1 |
| Dependent, 62 answers, cut | 79.5 | 81.5 | 80.5 | 80.1 | 84.8 | 108.9 | 81.1 | 78.4 | **34.1** |
| Both-after, ends | 5.2 | 5.4 | 5.3 | 5.4 | 5.5 | 5.1 | 4.7 | 5.1 | 4.0 |
| Both-after, cut | 4.5 | 4.8 | 5.2 | 5.1 | 5.2 | 4.8 | 4.6 | 4.7 | 4.3 |

- **One probe is the worst choice for the long dependent draw:** it adds 29 ms and finds nothing, and the second finds the path.
- **Settling from the report makes a lost hunt cheap.** Without a path, the two parts together are up to 28 ms faster than CA31C's client, which searches again.
- In the second line the test program itself takes about 450 ms to read the names of the keys, in every column.
- Differences of a few milliseconds are within the spread.

[`measured.txt`](../../agda/ca31q/measured.txt) has the ranges and allocations, [`recorded.txt`](../../agda/ca31q/recorded.txt) the counts and [`raw.csv`](../../agda/ca31q/raw.csv) every sample. No request was stopped by a limit. I didn't measure live memory.

## 8. Limits

- **Two probes fit the queries that I have.** All their paths leave the usual one once at most. Another query may need more, and nothing here says how many.
- **The client can't know beforehand whether a path exists.** To decide that costs a search of its own (CA30B).
- **The bound counts steps, not time.** On a long path one lost probe cost 29 ms for 453 choices. I think that is mostly looking up decided keys in a list, but I didn't measure it by itself.

## 9. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca31q/roots.txt)`: exit 0.
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca31q/run.py check'`: a few minutes, nearly all of it for compiling. `run.py measure 7 <raw.csv>` takes about as long, and `run.py table agda/ca31q/raw.csv` prints the recorded times. I recorded the files with the functions of `run.py` on two builds of these sources that I had kept.
- `python3 agda/caf3/gate.py inventory --base 2856fe775754747092d1dd45cd5fca91e313e60b`: passed.
- `CLEAP_AGDA_BASE=2856fe775754747092d1dd45cd5fca91e313e60b agda/scripts/check.sh` runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. Times: an Intel Xeon at 2.10 GHz, nothing else of mine running.
