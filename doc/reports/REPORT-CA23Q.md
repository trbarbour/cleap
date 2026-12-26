# Report: step CA23Q (one price test in the indexed search)

26 December 2026 · Claude for Timothy Barbour · Brief [CA23Q](../TASK-AGDA-CA23.md#ca23q) · Builds on [CA22L](REPORT-CA22L.md), [CA22O](REPORT-CA22O.md), [CA20F](REPORT-CA20F.md) · Trace [`doc/trace/CA23Q.md`](../trace/CA23Q.md) · Base `b3d5096a`, which has both · Sources [`agda/clients/CA23Q/`](../../agda/clients/CA23Q), [`agda/test/refused/CA23Q/`](../../agda/test/refused/CA23Q), [`agda/ca23q/`](../../agda/ca23q)

## 1. Answer

**The estimate of 9 ms holds.** With one test and both indexes `wider` with the sum's keys takes 9.2 ms, where CA20F takes 44.7. The estimate was "about 9 ms where CA20F needs 44".

**The verdict with its reason and the settled outcome are CA20F's**, for every choice of the indexes, every kind of evidence, every route and offer. That is proved.

**The two changes don't get in each other's way.** The steps that one test saves are the same with and without the indexes. For the same query one test alone gives 15 ms, and the indexes alone 31.

**Answers and verdict together cost no more than the answers alone**, as far as I could measure. The verdict alone is cheaper only in one case: all draws are the evidence and have fuel. Then no search is made, and it takes 3 ms.

It is a study in the verified core. No landed package is changed, and nothing is adopted.

## 2. What is proved

| Statement | Name |
| --- | --- |
| **Answers, verdict and reason are CA20F's** | `Right.same-ask` |
| **The settled outcome is CA20F's, and so the ordinary search's** | `same-outcome`, `outcome-one` |
| **The verdict that is asked for alone is the same one** | `same-alone` |
| One test or one for each subtree, with any indexes on either side | `same-tests` |
| The test can wait until something was skipped | `same-late`, `same-settle-late` |

The proofs join those of CA22L and CA22O. No new fact about searches was needed.

**One thing is different from CA22L.** Its rule makes the test whenever the walked part has ended, also if nothing was skipped. Here the test comes last. So it is never more work than CA20F's first test. `Controls.tests-always` is CA22L's order. Its result is proved to be the same (`always-same`), and only a count tells them apart.

**The verdict alone is a function of its own**, `verdict-alone`. With the evidence of all draws it tests first. If the test succeeds, no report is made. If it fails, the result is used again after the search.

## 3. Counts

GHC's counters (`-fhpc`), with a process for each request, for answers and verdict together. A cell has the steps along the counted keys that the tests take, then the bits of keys that are compared in the whole run, in thousands. The solver's own use of the test function is subtracted.

| Query `t u b c`; fuel | Evidence | A test for each subtree, no index | One test, no index | A test for each, both indexes | One test, both indexes |
| --- | --- | ---: | ---: | ---: | ---: |
| `wider 40 20 40 20`; 60 | the sum's | 25,021; 4,952 | 61; 1,042 | 25,021; 4,188 | **61; 277** |
| the same; 80 | all draws | 35,021; 6,386 | 81; 1,102 | 35,021; 5,561 | **81; 277** |
| One unit short; 59 | the sum's | 119; 1,042 | 60; 1,042 | 119; 277 | **60; 277** |
| Low fuel, cut; 30 | the sum's | 0; 749 | 0; 749 | 0; 99 | **0; 99** |
| 200 unused: `wider 40 200 40 20`; 60 | all draws | 320; 4,136 | 61; 4,134 | 320; 278 | **61; 277** |
| Nothing skipped: `wider 0 200 0 0`; 60 | all draws | 0; 0 | 0; 0 | 0; 0 | **0; 0** |
| Carried: `carried 40 20 40 20`; 80 | the sum's | 25,021; 6,013 | 61; 2,103 | 25,021; 4,411 | **61; 500** |
| Carried, cut; 60 | the sum's | 0; 2,096 | 0; 2,096 | 0; 500 | **0; 500** |
| Repeated keys: `weighed-in`, `b` 40, `t` 83; 40 | the sum's | 2,441; 1,886 | 41; 1,404 | 2,441; 788 | **41; 306** |

- **One search is made whatever is asked**, and in whichever order. A control with a search for each part has twice the calls.
- **The answers alone make no test.** Neither does a search that is cut, or one that skips nothing.
- **The test that is always made** takes 61 steps where nothing was skipped, and gathers the 200 unused keys for it.
- **The verdict alone with all draws as evidence** makes no search with enough fuel. With too little it makes one search and one test. But it tests before it knows whether that is needed, so it makes a test also where nothing was skipped or the search is cut.

## 4. Times

An Intel Xeon at 2.30 GHz, nothing else running, normal optimisation, one warm-up and seven interleaved rounds, all combinations in the same build. Each output was compared, and no run was stopped. The numbers are median milliseconds, with the range, for the whole process, about 3 ms of it being the start.

Answers and verdict together:

| Query, evidence | CA20F | A test for each subtree, no index | One test, no index | A test for each, both indexes | One test, both indexes |
| --- | ---: | ---: | ---: | ---: | ---: |
| `wider`, the sum's keys | 44.7 (43.4 to 61.9) | 37.7 (36.3 to 39.2) | 15.3 (14.8 to 16.4) | 31.5 (30.7 to 32.5) | **9.2** (8.6 to 9.4) |
| `wider`, fuel for all draws, all draws | 53.8 (52.2 to 55.2) | 46.7 (46.0 to 47.9) | 15.6 (15.2 to 16.4) | 40.7 (39.1 to 41.3) | **9.0** (8.5 to 10.0) |
| One unit short, the sum's keys | 22.1 (21.3 to 30.5) | 15.4 (14.6 to 19.2) | 14.6 (14.0 to 15.3) | 8.7 (7.9 to 9.8) | **9.2** (7.9 to 9.7) |
| Low fuel, cut, the sum's keys | 18.2 (17.2 to 19.0) | 12.6 (12.1 to 12.9) | 12.5 (11.9 to 13.2) | 7.0 (6.8 to 8.3) | **7.5** (6.9 to 8.4) |
| 200 unused, all draws | 34.8 (33.8 to 35.4) | 28.0 (27.5 to 29.7) | 28.1 (26.2 to 28.4) | 9.7 (9.2 to 13.5) | **9.3** (8.5 to 10.5) |
| 200 unused, the sum's keys | 44.8 (43.8 to 48.4) | 37.7 (36.9 to 38.1) | 14.9 (14.8 to 15.5) | 31.3 (30.2 to 32.9) | **9.2** (8.0 to 22.3) |
| Nothing skipped, all draws | 3.2 (3.2 to 4.0) | 3.2 (3.1 to 3.4) | 3.2 (2.7 to 4.0) | 3.3 (3.1 to 4.0) | **3.3** (2.8 to 3.4) |
| Carried, the sum's keys | 61.9 (60.2 to 62.7) | 47.9 (46.7 to 49.7) | 24.9 (24.2 to 25.9) | 33.1 (32.3 to 35.1) | **10.7** (9.8 to 11.3) |
| Carried, cut, the sum's keys | 39.1 (35.9 to 52.5) | 24.8 (23.4 to 34.4) | 24.9 (24.4 to 25.7) | 10.7 (10.2 to 15.7) | **10.5** (9.9 to 11.3) |
| Repeated keys, the sum's keys | 26.2 (25.3 to 26.9) | 21.6 (20.7 to 28.5) | 18.6 (17.2 to 19.2) | 16.9 (14.7 to 17.4) | **13.8** (12.1 to 14.3) |
| Small, the sum's keys | 3.3 (2.9 to 3.3) | 3.3 (2.8 to 4.1) | 3.3 (3.1 to 3.7) | 3.2 (3.1 to 3.4) | **3.2** (3.1 to 3.3) |
| No package | 238.2 (225.9 to 324.0) | 64.2 (63.3 to 66.1) | 64.3 (63.3 to 64.9) | 65.1 (61.5 to 98.7) | **64.8** (62.0 to 88.6) |

One test and both indexes, by what is asked:

| Query, evidence | Both parts | The answers alone | The verdict from the joint function | `verdict-alone` |
| --- | ---: | ---: | ---: | ---: |
| `wider`, the sum's keys | 9.2 (8.6 to 9.4) | 9.3 (8.0 to 9.4) | 9.1 (7.9 to 9.4) | **9.1** (8.5 to 9.7) |
| `wider`, fuel for all draws, all draws | 9.0 (8.5 to 10.0) | 9.3 (8.5 to 13.0) | 8.7 (8.0 to 9.3) | **3.3** (3.2 to 3.4) |
| 200 unused, all draws | 9.3 (8.5 to 10.5) | 9.2 (7.9 to 9.8) | 9.6 (9.1 to 13.3) | **9.3** (8.7 to 11.0) |
| Low fuel, cut, all draws | 7.4 (6.8 to 8.0) | 7.3 (7.0 to 7.8) | 7.4 (6.8 to 10.0) | **7.4** (6.8 to 9.8) |
| Nothing skipped, all draws | 3.3 (2.8 to 3.4) | 3.2 (2.7 to 4.7) | 3.5 (3.2 to 4.5) | **4.6** (4.4 to 6.0) |
| Carried, the sum's keys | 10.7 (9.8 to 11.3) | 10.8 (9.3 to 11.1) | 10.1 (9.0 to 13.0) | **10.4** (9.7 to 12.9) |
| Carried, fuel for all draws, all draws | 10.5 (10.3 to 11.3) | 10.8 (9.3 to 11.1) | 10.4 (10.1 to 14.5) | **3.4** (3.2 to 4.1) |
| Repeated keys, all draws | 14.1 (13.1 to 14.5) | 13.6 (12.9 to 14.9) | 14.0 (13.5 to 18.7) | **3.8** (3.2 to 4.2) |

- **One test saves time where many subtrees are skipped and the fuel covers the counted keys.** Otherwise CA20F stops at its first test, or makes none, and only the indexes help.
- **The verdict costs nothing measurable beside the answers**, now that it is one test.
- **`verdict-alone` loses one millisecond where nothing is skipped and 200 keys are unused.** It gathers them for a test that nobody needs, and allocates 3.1 MB instead of 0.1.
- **Live memory** is 0.25 MB for `wider`, where CA20F has 1.71. That comes from CA22O's report. One test doesn't change it.
- I timed everything twice, an hour apart. The first run, before PR 803 had landed, gave 8.7 ms for the first row. Only the second is recorded.

## 5. What was checked

- **Outputs before counts.** 8,640 queries, 492,480 requests: `wider`, `carried`, `weighed-in`, and `area` for the ordinary route, three kinds of evidence, all four combinations, CA20F, the verdict alone, and both controls. They agree with CA18B's account in Python, which has its own search and solver.
- **The number of tests and their steps** are predicted by that account, and the runner demands them.
- **Closed cases** in Agda, for all four choices of the indexes: each reason, nothing skipped with too little fuel, a refuted root with its settled outcome, repeated keys, a cut behind the guard, no package.
- **Two refused files**, each with an accepted twin. `ForgetsSkips` calls an ended search unknown. `OneReason` says "too little fuel" where there was no evidence at all.

## 6. Limits

- **The gain needs many skipped subtrees and long keys.** For small inputs, and on the ordinary route, the status costs nothing worth saving.
- **Asking twice still searches twice.** A user who asks for the answers and then for `verdict-alone` pays for both. They should ask for both together.
- **The settled outcome was compared, and not timed.** Where the test fails it searches each skipped subtree, as before.
- **The proofs say nothing about cost.** The counts are of this Agda and this GHC.

## 7. Recommendation for the next design round

1. **Revise CA19F with the whole combination**: CA20F's shorter list, one report, both indexes, and one test that is made last.
2. **Offer the verdict alone as a separate function only for the evidence of all draws.** For the other kinds it is the second part of the joint result.

Changing the landed package is Tim's decision. No decision is needed for this step to land.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca23q/run.py check'`, about eight minutes.
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca23q/run.py measure 7 <raw.csv>'`, on an idle machine. The samples are in `agda/ca23q/raw.csv`, the summary in `measured.txt`.
- `agda/caf2/run.sh roots $(cat agda/ca23q/roots.txt)`: exit 0.
- `python3 agda/caf3/gate.py inventory --base b3d5096a5c1aea4db61688aa3f38826f9064c943`: passed.
- `agda/scripts/check.sh`, all eight parts, runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. Trusted: Agda, GHC, its counters, and the runner's account in Python.
