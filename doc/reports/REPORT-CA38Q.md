# Report: step CA38Q (picking the search behind two guards)

1 January 2027 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA38.md` (PR 1701), CA38Q · Trace [`doc/trace/CA38Q.md`](../trace/CA38Q.md) · Base `423ed4cc072f3ca2b330d69b343b52fce10774a7`, which has CA38A and CA38B · Sources [`agda/clients/CA38Q/`](../../agda/clients/CA38Q), [`agda/test/refused/CA38Q/`](../../agda/test/refused/CA38Q), [`agda/ca38q/`](../../agda/ca38q)

## 1. Answer

**The rules for picking the search do extend to two guards, and they save about 5%.** 180 fresh requests, most of them with two excluded pairs, all through CA38B's caller:

| Search | All, ms | Without the 15 large ones | Longest | Greatest loss | Stopped after 10 s |
| --- | --- | --- | --- | --- | --- |
| always ordinary | over 68,237 | 18,715 | over 10,000 | over 9,057 | 1 |
| always the solver for the target | 20,719 | 9,798 | 1,606 | 287 | 0 |
| CA37Q's rule, z ≥ 16 | 19,420 | 8,447 | 1,620 | 298 | 0 |
| CA38A's rule, which sees the target ("aimed") | 19,721 | 8,073 | 1,615 | 683 | 0 |
| the better of the two searches, known afterwards | 18,414 | 7,779 | 1,606 | 0 | 0 |

- **Both rules were frozen,** and both beat the fixed choice in each of the seven rounds. So they pass the test that the plan set. CA38A had found no such gain with one guard.
- **The gain is small:** 5 to 7 ms for a request on average. It comes from requests of middle size, where the aimed rule saves 18%. On the large ones it loses 7%.
- **Refusals gain nothing** from any choice of search. Their whole cost is the selection.

**Recommendation:** over CA38A's 180 requests and these, the aimed rule saves 3% against always the solver, and CA37Q's rule 1%. If a caller is built for requests of middle size, take the aimed rule: it is proved harmless. Otherwise the fixed choice is simpler and nearly as good.

Nothing is installed.

## 2. What is proved

For every request, bound, target, fuel, supply and budget, and for anything that picks the search from the bounds and the target:

- **Two picks have one reply** (`any-pick`), also when the fuel runs out.
- **What CA37Q supports keeps CA37Q's reply** (`earlier-kept`).
- **CA38B's promises hold** (`picked-kept`).
- **A refusal is about the request and x's bound alone** (`always-refused`). Where the selection finds nothing, every pick refuses, for all targets, bounds of z and fuels. So a caller can keep a refusal and use it again.

## 3. Selection and saved work

Sums in ms. Each process starts in 3.8 ms, and that is in all numbers:

| Route found | Requests | CA37Q's selection | CA38B's selection | Whole, ordinary | Whole, solver | Whole, aimed |
| --- | --- | --- | --- | --- | --- | --- |
| names | 13 | 51 | 51 | 594 | 181 | 175 |
| one guard | 11 | 44 | 43 | 4,059 | 481 | 335 |
| two guards | 120 | 482 | 498 | over 62,019 | 18,489 | 17,641 |
| unsupported | 36 | 160 | **1,566** | 1,566 | 1,568 | 1,570 |

- **For two guards the longer selection costs 16 ms more in 120 requests.** The solver then saves over 43,000 ms against the ordinary search.
- **For unsupported requests the selection is all there is.** "y is u" and "y isn't u" make up 1,456 of the 1,566 ms, with 598 ms for the longest. Three excluded pairs cost about 5 ms each.
- **Earlier routes pay nothing** for the second guard.

## 4. By group

15 requests each, sums in ms:

| Group | Ordinary | Solver | z ≥ 16 | Aimed | Better |
| --- | --- | --- | --- | --- | --- |
| two pairs, small x | 3,054 | 1,688 | 1,394 | 1,232 | 1,238 |
| two pairs, large x | 3,672 | 1,714 | 1,276 | 1,195 | 1,208 |
| two pairs and names | 1,208 | 1,314 | 932 | 987 | 916 |
| dense answers | 1,234 | 732 | 727 | 723 | 716 |
| forced target | 911 | 300 | 398 | 261 | 238 |
| large, x²z from 12,000 to 48,000 | over 49,522 | 10,922 | 10,973 | 11,648 | 10,635 |
| little fuel | 776 | 630 | 586 | 587 | 475 |
| little budget for the solver | 1,640 | 1,082 | 980 | 945 | 859 |
| three pairs | 64 | 64 | 64 | 65 | 63 |
| y is u, or isn't | 1,457 | 1,459 | 1,458 | 1,460 | 1,453 |
| one pair or names | 4,361 | 568 | 432 | 412 | 414 |
| mixed | 338 | 246 | 200 | 206 | 198 |

- **Where the solver loses most,** x's bound is large and z's small: x up to 29, z up to 12, target 67 takes 399 ms and the ordinary search 115. Both rules see that.
- **Where the aimed rule loses most** it picks the ordinary search for a large request: x up to 28, z up to 33, target 97 takes 1,469 ms and the solver 786.
- **Memory:** the solver keeps more live, up to 5,359 kB where the ordinary search keeps 500. A selection keeps at most 89.

## 5. Method

- **Order of events:** the requests, their seed and the plan were pushed as commit `0b09885a` before anything was timed. No rule was fitted and no request dropped.
- **The timing ran before CA38B was merged,** on the same sources that then landed. Nothing that the program uses has changed since.
- **A process for each request,** normal optimisation, a warm-up and seven interleaved rounds on an otherwise idle machine. A case is the median of its seven.
- **Noise:** the sums of single rounds go from 20,541 to 21,972 ms for the solver, 19,146 to 20,822 for z ≥ 16 and 19,378 to 21,015 for aimed. These ranges overlap. Within a round z ≥ 16 saves 273 to 1,977 ms, and aimed 796 to 1,407.
- **One stopped process** of the ordinary search counts as 10 s, so its sums are lower limits.
- **Checked:** every reply that was timed, and 3,000 random small requests with a budget of its own for each way. All ways agree, with the routes, rows, order and cuts of CA38B's Python model. 1,404 of the replies are incomplete, and the rules differ in 1,301.
- **Live data** are from processes of their own with `-A64k -G1`, for three requests of each group.

Times are compiled behaviour, not theorems. Percentiles, ranges and allocation are in `times.txt`, raw samples in `raw.csv`, the requests in `recorded.txt`.

## 6. Limits

- One tree (`bundle`) and one machine. The sums are mostly about the large requests, so the table in section 1 also leaves them out.
- Names of groups say what was meant. Three requests of the groups with two pairs need one guard only, and `recorded.txt` shows each route.
- **The slow refusals stay.** A faster proof of refusal would save more there than any choice of search.
- **Two refused files,** each with an accepted twin: `CutIsComplete` and `SupportedIsRefused`.

## 7. Reproducing this

- **File roles:** `Picked` has the caller and its theorems. `Controls` has the closed cases, and no module of the core imports it. `Program` and `ca38q/Main.agda` are for the compiled comparison only. `cases.py` has the requests, `PLAN.md` the plan, and `compare.py` the comparison, by hand.
- **The audit:** `agda/caf2/run.sh roots $(cat agda/ca38q/roots.txt)`. Inventory: `agda/caf3/inventory/CA38Q.tsv`. An earlier draft of `Controls`, whose three pairs two guards do say, was refused, so that check runs.
- **The study's whole check:** `CLEAP_AGDA_BASE=423ed4cc072f3ca2b330d69b343b52fce10774a7 agda/scripts/check.sh`. CI runs all of it, and the other studies are checked there only.
- No unresolved assumption. CA37Q, CA38A and CA38B are used as landed.
