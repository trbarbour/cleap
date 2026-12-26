# Report: step CA24M (what settlement costs)

26 December 2026 · Claude for Timothy Barbour · Brief [CA24M](../TASK-AGDA-CA24.md#ca24m) · Builds on [CA19F](REPORT-CA19F.md), [CA20F](REPORT-CA20F.md) · Trace [`doc/trace/CA24M.md`](../trace/CA24M.md) · Base `01be3ec8` · Sources [`agda/clients/CA24M/`](../../agda/clients/CA24M), [`agda/test/refused/CA24M/`](../../agda/test/refused/CA24M), [`agda/ca24m/`](../../agda/ca24m)

## 1. Answer

**Settling does the work that pruning saved.** In every query here that settles as `exhausted`, the pruned search and the settling searches together visit exactly the nodes of the search without a package. With 40 and 20 choices for the sum these are 1,191 and 10,630 of 11,821.

**The searches aren't the expensive part. The tests before them are.** CA20F has a test for each skipped subtree, and settling makes all of them. For that query with the keys of all draws, the settled outcome takes 59 ms: 20 for the report, about 32 for the 250 tests, and about 7 for the 10,630 nodes.

**A user of the landed functions pays for the report again.** The quick question and then the settling one make two reports with CA20F, and three with CA19F. That is 75 ms instead of 59, and 114 instead of 67.

**If the status is always wanted, the landed package is mostly slower than no package in these queries.** The exceptions are a payment that is refuted at once, and a search that skips nothing. The search without a package gives answers and status in 13.8 ms, where the clients take 27 to 68 to settle. Even the answers alone take 20 to 29, and at twice the size 177 to 221 against 185. The cause is the comparing of keys, not the pruning: CA22O's indexed form, which is on main and in no package, takes 8.7 ms for the same answers.

**All clients agree.** Whichever is asked, and however the status is settled, answers and status are those of the search. That is proved for every offer, supply, environment, budget and fuel.

This is a baseline. It uses nothing of CA23Q, whose pull request isn't in the base. Nothing landed is changed, and nothing is adopted.

## 2. What is compared

| Client | Keys for the solver | Evidence for the status |
| --- | --- | --- |
| CA19F | All draws | All draws |
| CA20F, no evidence | The sum's | None: unknown where a subtree was skipped |
| CA20F, all draws | The sum's | All draws |
| CA20F, the sum's keys | The sum's | The sum's |

Each is asked for the answers, for the quick verdict with its reason, for both, and for the settled outcome alone. Then there are two ways to have both parts and a status that is settled where the verdict is unknown:

- **Both, then settled** (`Settle.asks-again`): the landed `ask-quick`, and then the landed `ask` if the verdict is unknown. Someone who wants the quick verdict first can't do better with the interface as it is.
- **From one report** (`Settle.one-report`): the same, with the report and the verdict shared.

CA19F gives no reason. It always counts keys, so its unknown status is shown as "too little fuel".

## 3. What is proved

| Statement | Name in `Right` |
| --- | --- |
| **The answers of any two clients are equal** | `same-answers` |
| **Their settled outcomes are equal** | `same-outcome` |
| **Two known verdicts are never different** | `no-contradiction` |
| Each client is right for the search | `answers-of`, `verdict-of`, `outcome-of` |
| Settling by a second question gives the search's status | `again-status` |
| Settling from one report gives the same, with the same answers and verdict | `one-status`, `one-the-same` |
| With CA20F, `exhausted` owes no search and an unknown verdict owes at least one | `exhausted-owes-none`, `unknown-owes-some` |

**The verdicts themselves aren't equal**, and an unknown one tells nothing of the status. `Controls.hidden-cut` and `hidden-end` are the smallest pair: a payment that is refuted before its only draw. Without evidence the verdict is the same for both. The status is `cut` with no fuel, and `exhausted` with one unit.

## 4. Counts

GHC's counters (`-fhpc`), with a process for each request. "All refuted" asks for 81 where 80 is the most.

| Query | Search without a package | Pruned search | Skipped subtrees | Settling searches |
| --- | ---: | ---: | ---: | ---: |
| No budget, so nothing skipped | 11,821 | 11,821 | 0 | 0 |
| All refuted at once | 11,151 | 0 | 1 | 11,151 |
| Partly refuted | 11,821 | 1,191 | 250 | 10,630 |
| Partly refuted, twice the size | 78,841 | 4,381 | 900 | 74,460 |
| One unit of fuel short | 11,737 | 1,191 | 250 | 10,320, then a cut |
| Little fuel, cut at once | 1,751 | 131 | 110 | 0 |
| A skipped subtree cuts | 11,067 | 0 | 1 | 11,067 |
| Repeated keys | 1,864 | 985 | 40 | 879, only without evidence |
| Repeated keys, one unit short | 1,702 | 905 | 38 | 0 |

The last column is for each client whose verdict is unknown.

| Reports made | Answers, verdict, or settled alone | Both | Both, then settled, if unknown | From one report |
| --- | ---: | ---: | ---: | ---: |
| CA19F | 1 | 2 | 3 | 1 |
| CA20F | 1 | 1 | 2 | 1 |

- **No node is searched twice by settling itself.** What is repeated is the report, and with it the whole pruned search.
- **CA19F makes a report for each part.** CA21K found this, and its repair isn't in the package.
- **Without a package a user who wants both parts pays for two searches**, with CA19F and with CA20F: 119,804 nodes instead of 59,902. The settled outcome alone makes one.
- **The test holds for all skipped subtrees or for none**, in all 7,992 queries with a package. CA22L explains it: every choice before the guard's end takes one from the fuel and one from the open keys. So there is no partial evidence to measure with these queries.
- **With the sum's keys an unknown verdict was always a cut here**, in 615 queries of the grid. With all draws 536 of 1,151 were exhausted. That is a property of these draws, which can need every key of the sum. It isn't proved, and shouldn't be used as a rule.

## 5. Times

An Intel Xeon at 2.30 GHz, nothing else running, normal optimisation, a fresh process for each run, one warm-up and seven interleaved rounds. Each output was compared, and no run was stopped. Median milliseconds, about 3 of them being the start. The ranges, the allocation, the live memory, and the rows that are left out here are in `measured.txt`.

| Query | Client | Answers | Verdict | Both | Settled alone | Both, then settled | From one report | No package |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| No budget, so nothing skipped | CA19F | 13.0 | 13.5 | 22.2 | 13.4 | 22.3 | 13.8 | 14.0 (13.4 to 14.8) |
|  | CA20F, the sum's keys | 12.8 | 13.0 | 12.9 | 12.9 | 13.1 | 12.5 |  |
| All refuted at once | CA19F | 3.8 | 3.8 | 4.9 | 11.7 | 13.3 | 11.6 | 12.7 (12.5 to 13.4) |
|  | CA20F, no evidence | 3.5 | 3.3 | 3.2 | 11.1 | 11.4 | 10.9 |  |
|  | CA20F, all draws | 3.7 | 3.8 | 3.7 | 11.4 | 11.8 | 11.4 |  |
|  | CA20F, the sum's keys | 3.2 | 3.8 | 3.8 | 3.8 | 3.7 | 3.8 |  |
| Partly refuted | CA19F | 29.4 | 30.4 | 53.5 | 67.6 | 114.1 | 67.3 | 13.8 (13.2 to 18.1) |
|  | CA20F, no evidence | 20.7 | 20.8 | 19.9 | 27.3 | 42.7 | 26.9 |  |
|  | CA20F, all draws | 20.2 | 20.7 | 20.2 | 59.0 | 75.0 | 59.0 |  |
|  | CA20F, the sum's keys | 20.8 | 43.0 | 43.5 | 43.1 | 43.3 | 43.7 |  |
| Partly refuted, twice the size | CA19F | 220.6 | 221.6 | 436.6 | 922.8 | 1349.6 | 922.7 | 185.1 (181.3 to 190.2) |
|  | CA20F, no evidence | 178.8 | 179.9 | 179.9 | 308.7 | 469.3 | 307.0 |  |
|  | CA20F, all draws | 178.1 | 177.9 | 181.5 | 884.1 | 1051.4 | 877.7 |  |
|  | CA20F, the sum's keys | 176.5 | 682.0 | 683.8 | 684.6 | 687.6 | 684.7 |  |
| One unit of fuel short | CA19F | 30.1 | 29.6 | 53.4 | 67.0 | 114.0 | 66.6 | 14.3 (13.0 to 14.9) |
|  | CA20F, no evidence | 20.8 | 20.2 | 20.0 | 26.4 | 41.1 | 26.8 |  |
|  | CA20F, all draws | 20.5 | 20.2 | 20.8 | 57.9 | 74.2 | 58.6 |  |
|  | CA20F, the sum's keys | 20.9 | 21.1 | 20.7 | 49.9 | 65.2 | 49.9 |  |
| Little fuel, cut at once | CA19F | 14.0 | 13.6 | 23.5 | 13.6 | 23.8 | 13.1 | 5.6 (4.9 to 5.7) |
|  | CA20F, the sum's keys | 9.9 | 10.5 | 10.0 | 10.3 | 10.5 | 10.2 |  |
| A skipped subtree cuts | CA19F | 3.8 | 3.9 | 4.9 | 11.5 | 13.2 | 11.8 | 13.3 (12.2 to 14.5) |
|  | CA20F, no evidence | 3.2 | 3.1 | 3.2 | 10.9 | 11.2 | 10.7 |  |
|  | CA20F, all draws | 3.7 | 3.8 | 3.9 | 11.2 | 11.8 | 11.2 |  |
|  | CA20F, the sum's keys | 3.2 | 3.7 | 3.7 | 10.9 | 11.8 | 11.3 |  |
| Repeated keys | CA19F | 27.3 | 39.3 | 62.1 | 39.9 | 61.8 | 34.7 | 7.5 (7.0 to 10.1) |
|  | CA20F, no evidence | 18.2 | 18.2 | 18.4 | 19.6 | 32.5 | 19.4 |  |
|  | CA20F, all draws | 17.7 | 24.7 | 24.5 | 25.9 | 25.1 | 24.6 |  |
|  | CA20F, the sum's keys | 18.2 | 25.6 | 25.3 | 25.2 | 25.5 | 25.6 |  |
| Repeated keys, one unit short | CA19F | 27.3 | 27.4 | 48.9 | 27.3 | 48.3 | 27.2 | 7.3 (6.8 to 9.0) |
|  | CA20F, the sum's keys | 17.9 | 17.3 | 17.2 | 17.5 | 17.9 | 17.4 |  |
| No package | CA19F | 61.8 | 62.0 | 221.8 | 62.3 | 223.8 | 62.7 | 62.9 (61.2 to 89.4) |
|  | CA20F, the sum's keys | 63.1 | 62.5 | 221.9 | 63.0 | 226.2 | 63.4 |  |

Where the clients differ by less than the range, only two are shown.

- **The tests.** For the query of twice the size, settling with all draws takes 884 ms, and without evidence 309. Both walk the same 74,460 nodes. The 575 ms between them are failed tests.
- **Evidence that holds isn't free either.** The sum's keys save all the nodes there, and still take 683 ms for the verdict where the report takes 177. No evidence and a full settlement is faster than that, with 309.
- **A quick verdict that fails is cheap**, because it stops at the first test. Settling then makes all 250.
- **Without a package, both parts take 220 ms instead of 62**, and hold 98 MB instead of 0.1. That is more than the second search alone. The memory suggests that the whole tree is kept for the second one. That is my reading.
- **From one report is as fast as the settled outcome alone**, in every row. So the answers and the verdict come free with a settlement.

## 6. What was checked

- **Outputs before counts.** 8,640 queries with up to three, two and two units to draw, every target and fuel up to one more than enough, and three budgets: 247,968 requests agree with an account in Python. It holds the tree itself, because a settling search starts inside it. It is compared with CA18B's account, which is another program. Seven malformed requests are refused.
- **The counts are demanded exactly**, for each client and demand in twelve queries. Without a package the nodes are only compared among the clients, since the account doesn't model the multiplication.
- **Closed cases** in Agda: nothing skipped, each reason, repeated keys, a hidden cut and its neighbour, and no package.
- **The live memory was measured after the times**, by a command of its own. In the first attempt one request of the largest query hit the limit of 60 seconds, because memory was looked at after each 64 kB. For that query it is now looked at after each megabyte. All seven timed rounds were complete before, and their samples are unchanged.
- **Two refused files**, each with an accepted twin. `UnknownIsCut` guesses the status instead of settling it. `SameVerdict` takes the verdicts of CA19F and CA20F to be equal.
- **My first shared version made the tests twice**, for the verdict and for the settlement. The nodes were right, and only the times showed it. It now shares the verdict too.

## 7. Limits

- **One guard with small numbers**, a payment, and draws of the form `upTo`. A query with a costly part behind the guard would gain more from a package.
- **The shares of the time in section 5 are differences between clients**, and not a profile.
- **The counts are of this Agda and this GHC.** The proofs don't depend on either.

## 8. Recommendation

1. **Judge a new route by the settled outcome too**, and against the search without a package. This table is the baseline for CA24P.
2. **Give the package an operation that settles from the report it has.** `one-report` shows that its theorem is short.
3. **Don't test each skipped subtree when settling.** CA22L's single test answers for all of them.
4. **Until then, use the package for answers and quick verdicts only**, and the ordinary search where a settled status is always needed.

The second and the third belong together in the next revision of CA19F, which is Tim's decision. This step needs none in order to land.

## 9. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca24m/run.py check'`, about four minutes.
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca24m/run.py measure 7 <raw.csv>'`, about ten minutes on an idle machine, and then `live <raw.csv>` for the live memory. The samples are in `agda/ca24m/raw.csv`, the summary in `measured.txt`.
- `agda/caf2/run.sh roots $(cat agda/ca24m/roots.txt)`: exit 0.
- `python3 agda/caf3/gate.py inventory --base 01be3ec847ba15075c2f918e327ed5881e20bc81`: passed.
- `agda/scripts/check.sh` runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. Trusted: Agda, GHC, its counters, and the runner's account in Python.
