# Report: step CA38A (does the helper rule travel?)

1 January 2027 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA38.md` (PR 1701), CA38A · Trace [`doc/trace/CA38A.md`](../trace/CA38A.md) · Base `ee6f58ca95016c5ff6ebb078d4919f7ee78657e3` · Sources [`agda/clients/CA38A/`](../../agda/clients/CA38A), [`agda/test/refused/CA38A/`](../../agda/test/refused/CA38A), [`agda/ca38a/`](../../agda/ca38a)

## 1. Answer

**CA37Q's rule stays safe on new requests, but its advantage doesn't travel.** Always using the solver for the target does as well, without a rule. 180 untouched requests, 20 of each of nine kinds, most of them chosen to be hard:

| Search | All, ms | Without the 20 large ones | Longest | Greatest loss | Stopped after 10 s |
| --- | --- | --- | --- | --- | --- |
| always ordinary | over 71,255 | 6,840 | over 10,000 | over 9,344 | 2 |
| **always the solver for the target** | 18,557 | 4,339 | 2,414 | 195 | 0 |
| always full pruning | 19,572 | 4,366 | 2,516 | 260 | 0 |
| CA37Q's rule, z ≥ 16 | 19,387 | 4,317 | 2,597 | 265 | 0 |
| a rule that sees the target ("aimed") | 18,496 | 4,024 | 2,455 | 290 | 0 |
| the best of the three searches, known afterwards | 17,463 | 3,729 | 2,414 | 0 | 0 |

The greatest loss is against the best of the three searches for the same request.

**Recommendation: no rule.** If this bundle ever gets a caller, take the solver for the target. It is 6% above the best possible. The aimed rule saves 7% on everything but the large requests, and nothing that can be told from noise on all of them. That doesn't pay for a second rule.

Nothing is installed.

## 2. What is proved

For every request, bound, target, fuel and supply:

- **The aimed rule has CA37Q's reply** (`same-as-before`), also when the fuel runs out, and so its promises (`aimed-kept`).
- **What the solver may spend doesn't matter** (`any-budget`): any two strategies with any two budgets give one reply.

So all numbers here are about time only.

## 3. The two rules

**CA37Q's rule was frozen:** full pruning if z's bound is 16 or more, otherwise the ordinary search.

**One more rule was fitted,** on 180 training requests with a seed of their own. There the ordinary search took time in about the square of z's bound, and the solver in about the square root of the number of pairs that can reach the target. The rule is the simplest inequality of that form:

> the solver for the target if (z's bound + 1)² ≥ 3 · (open pairs + 1)

A pair (x, y) is open if some z up to its bound could reach the target, apart from the remainder by 3. What the request says about x and y isn't used.

| Training requests | ms |
| --- | --- |
| always the solver for the target | 24,059 |
| z ≥ 16, with full pruning | 24,894 |
| aimed, with 2, **3**, 4 as the number | 21,893, **21,586**, 23,049 |
| the best of the three searches | 21,025 |

The number is sensitive, and 10% of gain in training became less than 1% in the test.

**Order of events:** the generators, both seeds and the plan were pushed as commit `57a3ccbb` before anything was timed, and the fitted rule as `64cba2b6` before the test requests were timed. `d485d933` repairs the Python model, still before the test. No request was dropped.

## 4. By kind of request

Sums of 20 requests each, in ms, apart from the contradictions:

| Kind | Ordinary | Target | Full | z ≥ 16 | Aimed | Best |
| --- | --- | --- | --- | --- | --- | --- |
| z up to 15, 16 or 17 | 1,124 | 1,065 | 1,081 | 1,045 | 884 | 853 |
| dense answers | 1,567 | 879 | 897 | 883 | 904 | 865 |
| forced target | 740 | 292 | 298 | 413 | 267 | 247 |
| large, x²z from 12,000 to 48,000 | over 64,415 | 14,218 | 15,206 | 15,070 | 14,471 | 13,734 |
| contradictions, 15 requests | 77 | 110 | 77 | 75 | 104 | 71 |
| meant as contradictions, but y = 0 is left, 5 requests | 39 | 27 | 26 | 39 | 38 | 26 |
| meant as unsupported | 87 | 87 | 87 | 88 | 88 | 84 |
| little fuel | 208 | 450 | 462 | 346 | 324 | 192 |
| little budget for the solver | 2,493 | 1,251 | 1,260 | 1,248 | 1,241 | 1,223 |
| mixed | 505 | 179 | 178 | 180 | 175 | 169 |

- **The edge at 16 is wrong in both directions.** With x up to 25, z up to 15 and target 7, the rule takes 121 ms and the solver 28. With x up to 30, z up to 19 and target 115, it takes 483 ms and the ordinary search 284.
- **Full pruning is hardly ever worth more** than the target alone. It wins on contradictions, by about 2 ms each.
- **One kind of "contradiction" wasn't one.** "y is x less u, or 0" and "y is 0, or not x less u" agree at y = 0. Review found it after the timing. The requests were fixed before the test, so they stay, and the two sorts are shown apart. No other number changes.
- **With little fuel the ordinary search is best.** The fuel cuts it early, and the solver has done its work by then. Neither rule looks at the fuel.
- **CA37Q saw more:** 1,164 ms for the rule against 1,382 on its 60 requests. It left out large requests. So short z with many pairs, where the ordinary search wins, weighed more in its sum. I haven't checked whether that is the whole reason.

**Selection alone** takes at most 5 ms for a process, whose start is 4, on all 180 requests. The aimed rule's own work is at most 84 kB of allocation.

**Memory:** the solver keeps more live, up to 2,094 kB where the ordinary search keeps 745.

## 5. Method

- **A process for each request,** normal optimisation, a warm-up and seven interleaved rounds on an otherwise idle machine. A case is the median of its seven.
- **Noise:** the sums of single rounds go from 18,130 to 19,549 ms for the target alone, 18,800 to 20,876 for z ≥ 16, and 17,986 to 20,443 for the aimed rule. So the three can't be told apart on all requests.
- **Stopped processes:** two requests of the ordinary search took over 10 s. They count as 10 s and aren't run again after the warm-up, so its sums are lower limits. Nothing else was stopped.
- **Identical demand:** every way finds CA37Q's route and prints the whole reply. In the generated code the route and the rule are each made once. With the frozen rule a process allocates at most 112 bytes more than with the search it picks.
- **Checked:** the replies of all searches and rules were equal for each test request, with the rows, order and cuts of an independent Python model. So were 3,000 random small requests, each way with a budget of its own. There 1,314 replies are incomplete, and the two rules differ in 1,296.
- **Live data** are from processes of their own with `-A64k -G1`, for three requests of each kind.

Times are compiled behaviour, not theorems. Percentiles, ranges and allocation are in `times.txt`, raw samples in `raw.csv`, the training samples in `training.csv`, the requests in `recorded.txt`.

## 6. Limits

- One tree (`bundle`), one machine. The sums are mostly about the large requests, which is why the table in section 1 also leaves them out.
- "Meant as unsupported" are kinds of request that one guard seldom says. One of the 20 is supported, and `recorded.txt` shows which.
- Training samples are medians of three runs, not seven.
- **Two refused files,** each with an accepted twin: `TargetIgnored` and `CutIsComplete`.

## 7. Reproducing this

- **File roles:** `Rule` has the aimed rule and its theorems. `Controls` has the closed cases, and no module imports it. `Program` and `ca38a/Main.agda` are for the compiled comparison only. `cases.py` has the requests, `PLAN.md` the plan, and `run.py` the comparison, by hand.
- **The audit:** `agda/caf2/run.sh roots $(cat agda/ca38a/roots.txt)`. Inventory: `agda/caf3/inventory/CA38A.tsv`. A copy of `Controls` with the row (3, 0) for (4, 0) is refused, so that check runs.
- **The study's whole check:** `CLEAP_AGDA_BASE=ee6f58ca95016c5ff6ebb078d4919f7ee78657e3 agda/scripts/check.sh`. CI runs all of it, and the other studies are checked there only.
- No unresolved assumption. CA37Q and what it uses are taken as landed.
