# Report: step CA31B (settling from the first report)

28 December 2026 · Claude for Timothy Barbour · Brief CA31B in `doc/TASK-AGDA-CA31.md` (PR 1259) · Builds on [CA30Q](REPORT-CA30Q.md) and [CA30C](REPORT-CA30C.md) · Trace [`doc/trace/CA31B.md`](../trace/CA31B.md) · Base `c0e7d49f` · Sources [`agda/clients/CA31B/`](../../agda/clients/CA31B), [`agda/test/refused/CA31B/`](../../agda/test/refused/CA31B), [`agda/ca31b/`](../../agda/ca31b)

## 1. Answer

**The indexed client can settle a refused path from its own report, and then nothing is searched twice.** CA30Q's desk searched again from the start. For a dependent draw:

| | Calls of the ordinary search: from the report; again | Time: from the report; again |
| --- | --- | --- |
| No answers, the search ends | 38,861; 38,861 | 20.7 ms; 38.3 |
| 62 answers, it ends | 33,735; 40,755 | 88.2 ms; 108.9 |
| **62 answers, it is cut** | **2,622; 35,559** | 76.6 ms; 103.6 |

**The outcome is exactly the ordinary search's:** answers, order, repetitions and status, proved for every offer, solver budget, fuel, earlier decisions and path.

**It is now as fast as CA29Q's client, and no faster, unless a good path is named.** A good path saves the second search: 18.7 ms instead of 338.1. So what is left to gain is in finding such a path, which is CA31C. The ordinary search is still faster for computed numbers, and for the dependent draw with 62 answers.

I propose no adoption.

## 2. What runs

`Settle.whole` makes one list of keys and one report. Then it asks these questions in turn, and stops at the first that tells the status:

1. Did the search itself run out of fuel? Then "cut".
2. Was nothing skipped, or is there fuel for all keys? Then "ended".
3. Is the path a witness (CA30C's test)? Then "cut".
4. Otherwise the ordinary search goes through the skipped subtrees, until one is cut.

`Desk` gives CA30Q's questions and pages this way to answer.

## 3. The theorems

| Statement | Name |
| --- | --- |
| **The outcome is the ordinary search's,** for any route with its tree | `Right.whole-right` |
| The same for every offer, after any decisions, with any path | `Right.tried-settled`, `path-settled` |
| Each reply and page is that of all of CA30Q's policies | `Desk.settling-same`, `page-same` |
| The nodes of the first search and those that it skipped are together the nodes of the ordinary search | `Visits.visited-once`, from CA15E's `work-splits` |
| **Both searches of the client visit at most the nodes that the ordinary search visits alone** | `Visits.never-more` |

None has a premise about the query. The last two are about the model's functions, for a query with its decisions taken. They don't count the solver's work, the list of keys or the test of the path.

## 4. Closed cases and comparison

- **Refused, and the search ends:** `bundle` with 3 units of fuel. **Refused, and it is cut:** the same with 2 units.
- **What each search visits** (`Controls`): in one case the first search visits 14 nodes and skips 23. The ordinary search visits 37, and a client that searches again 51.
- **Two wrong ways** to do without the second search are each wrong in one of the first two cases. Two refused files claim them, each with an accepted neighbour.

**30,360 replies of the compiled program** agree with CA30Q's account in Python, 14,496 of them after decisions. 1,404 of them need the second search. In 278 of these the search ends, and in 1,126 it is cut. For the 1,404 the account also checks that no node is there twice.

## 5. Work

GHC's counts of calls: the search with a solver, then the ordinary search. The first is the same in all three clients, so none makes the first report twice.

| Question | First reply | From the report | Searched again | CA29Q | Ordinary |
| --- | --- | --- | --- | --- | --- |
| Dependent, no answers, ends | 1, unknown | 1; 38,861 | 1; 38,861 | 1; 38,861 | 38,861 |
| The same, cut | 1, unknown | 1; 7,439 | 1; 7,439 | 1; 7,439 | 7,439 |
| Dependent, 62 answers, ends | 7,627, unknown | 7,627; 33,735 | 7,627; 40,755 | 7,627; 33,735 | 40,755 |
| Dependent, 28 answers, ends | 4,802, unknown | 4,802; 35,590 | 4,802; 39,995 | 4,802; 35,590 | 39,995 |
| Dependent, 62 answers, cut | 7,627, unknown | 7,627; 2,622 | 7,627; 35,559 | 7,627; 2,622 | 35,559 |
| Dependent, long, cut | 1, unknown | 1; 29,906 | 1; 29,906 | 1; 29,906 | 29,906 |
| The same, with a good path | 1, cut | 1; 0 | 1; 0 | 1; 29,906 | 29,906 |
| Computed, up to 120, good path | 1, cut | 1; 0 | 1; 0 | 1; 3,781 | 3,781 |
| The same, path refused | 1, unknown | 1; 3,781 | 1; 3,781 | 1; 3,781 | 3,781 |
| The same, 30 keys decided | 1, unknown | 1; 3,781 | 1; 7,411 | 1; 3,781 | 7,411 |
| A chain, cut | 1, cut | 1; 0 | 1; 0 | 1; 0 | 39,651 |

- **Nothing is walked twice, also where the calls are equal.** Where the solver sees at the start that nothing pays, the first search visits no node that the ordinary one would have to visit. So there is nothing to save in calls. The saving in time is then in what is allocated: 16.5 MB instead of 102.4 in the first line.
- **With 30 decisions** the new search also passes the nodes of the decided keys again. The report is about a query without them.

## 6. Time

Median milliseconds of seven interleaved rounds after a warm-up, with 4.0 ms for the start:

| Question | First reply | From the report | Searched again | CA29Q | Ordinary |
| --- | --- | --- | --- | --- | --- |
| Dependent, no answers, ends | 5.1 | **20.7** | 38.3 | 20.5 | 37.3 |
| The same, cut | 5.6 | **8.4** | 11.3 | 8.7 | 11.2 |
| Dependent, 62 answers, ends | 73.9 | 88.2 | 108.9 | 85.3 | **40.6** |
| Dependent, 28 answers, ends | 37.9 | 52.3 | 70.9 | 51.8 | **38.4** |
| Dependent, 62 answers, cut | 76.4 | 76.6 | 103.6 | 77.9 | **37.5** |
| Dependent, long, cut | 10.0 | **330.0** | 359.6 | 327.7 | 355.2 |
| The same, with a good path | 19.2 | **18.7** | 18.1 | 338.1 | 368.7 |
| Computed, up to 120, good path | 186.6 | 187.7 | 192.5 | 168.3 | **29.1** |
| The same, path refused | 632.6 | 648.2 | 654.3 | 618.3 | **480.2** |
| The same, 30 keys decided | 590.5 | 636.3 | 671.5 | 672.9 | **541.4** |
| A chain, cut | 8.6 | **9.9** | 7.6 | 7.5 | 191.2 |

- **In the two lines "path refused" and "30 keys decided" the test program itself takes about 450 ms** to read the names of the keys. That is in every column, so only the differences count there.
- **Differences of a few milliseconds are within the spread.** So is all between this client and CA29Q's, but for the good paths.

[`measured.txt`](../../agda/ca31b/measured.txt) has the ranges and allocations, [`recorded.txt`](../../agda/ca31b/recorded.txt) the counts and [`raw.csv`](../../agda/ca31b/raw.csv) every sample. No request was stopped by a limit. I didn't measure live memory.

## 7. Limits

- **The first reply and the settled one each make a report,** as in CA29Q's client. A user who wants both can share it as in CA29B. That isn't done here.
- **The test of the path is made before the second search,** also where the second search would be cheaper, as for `weighed`.
- **The counts of calls in the compiled program are of these eleven questions.** What is proved is about the model.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca31b/roots.txt)`: exit 0.
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca31b/run.py check'`: a few minutes, nearly all of it for compiling. `run.py measure 7 <raw.csv>` takes as long, and `run.py table agda/ca31b/raw.csv` prints the recorded times. I recorded the files with the functions of `run.py` on two builds of these sources that I had kept.
- `python3 agda/caf3/gate.py inventory --base c0e7d49f9158c8249a417565d5e62a1fa2ca18a7`: passed.
- `CLEAP_AGDA_BASE=c0e7d49f9158c8249a417565d5e62a1fa2ca18a7 agda/scripts/check.sh` runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. Times: an Intel Xeon at 2.10 GHz, nothing else of mine running.
