# Report: step CA36Q (a selected guard and its solver in one caller)

30 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA36.md` (PR 1571), CA36Q · Trace [`doc/trace/CA36Q.md`](../trace/CA36Q.md) · Base `36afec8374f7b6b662b882248d63123eb1c74846` · Sources [`agda/clients/CA36Q/`](../../agda/clients/CA36Q), [`agda/test/refused/CA36Q/`](../../agda/test/refused/CA36Q), [`agda/ca36q/`](../../agda/ca36q)

## 1. Answer

**`ask` selects a guard with CA36A's `select` and runs it with CA36B's pruned search.** Its reply is that of the selected route with the ordinary search, for every request, bound, target, fuel, supply, budget and helper (`same-reply`).

**Selection can erase what pruning saves.** It depends on x's bound:

- **Few branches, x up to 2:** selection takes no measurable time, and the whole request falls from 301 to 38 ms.
- **x up to 30:** selection takes about 700 ms and the ordinary search 23 ms, both with the 5 ms start of a process. What pruning saves, about 12 ms, can't be seen in the whole.

Nothing is installed.

## 2. What is proved

- **The same reply, also with little fuel.** `same-outcome` is about rows, order, repetitions and status.
- **The promises hold** (`kept`): "complete" has all rows, "incomplete" some of them in order, "unsupported" has CA36A's `Refusal`.
- **What CA35Q's caller supports gets its reply** (`as-before`).

Names still go to the client that CA35Q uses. Only the guard's route is new.

## 3. Newly supported requests

x up to 2, z = 0, enough fuel:

| Request | Target | CA35Q | Now |
| --- | --- | --- | --- |
| not (2, 1), not (1, 1) | 7 | unsupported | complete, (4, 0) |
| the same | 4 | unsupported | complete, no rows |
| not (1, 1) twice | 7 | unsupported | complete, (4, 0) |
| x is 2, y is 2, not (1, 0), not (2, 2) | 7 | unsupported | complete, no rows |
| not (1, 0), not (2, 2) | any | unsupported | unsupported |

These are CA36A's requests, now with the solver. **3,000 random compiled requests,** with x up to 4 and up to four statements, agree with an independent Python model. It decides what names can say by trying all answers.

- 1,833 are said by names, 556 with a guard, and 611 are unsupported.
- 196 of the supported ones were unsupported before. The others that are supported keep their reply.
- In every request the ordinary search and the three ways with the solver give one reply. 909 replies are incomplete.
- The model checks the rows of a complete reply exactly. For an incomplete one it checks that the rows are some of them, in order, and that the fuel was too little for certain.

## 4. The price of selection

ms for a process, its start of about 5 included, median (range) of seven rounds. The budget is 1,000.

| Case | Selection alone | Ordinary, guard given | Pruned, guard given | Selected, ordinary | Selected, pruned |
| --- | --- | --- | --- | --- | --- |
| x to 2, z to 80, target 4, not (1, 1) | 5 (5 to 6) | 289 (281 to 376) | 38 (36 to 51) | 301 (280 to 371) | 38 (35 to 48) |
| the same with not (2, 1) before it | 5 (5 to 8) | | | 253 (230 to 327) | 35 (34 to 46) |
| x to 20, z to 20, target 40, not (8, 5) | 75 (72 to 90) | 147 (138 to 161) | 204 (195 to 271) | 216 (204 to 320) | 274 (262 to 352) |
| the same with x isn't 19, and not (19, 18) before it | 124 (104 to 144) | | | 249 (228 to 310) | 288 (276 to 299) |
| x to 30, z = 0, target 91, not (30, 30) | 704 (657 to 843) | 23 (20 to 27) | 11 (10 to 13) | 680 (655 to 841) | 693 (655 to 877) |

"Pruned" is with the exclusion when decided. The other two helpers are in `times.txt`.

- **First two rows:** pruning wins, and selection is free.
- **Third and fourth:** pruning loses even without selection, as in CA36B. Selection adds a third to a half on top.
- **Last row:** pruning halves a search that is short anyway. Selection hides it.

**How selection grows:** for not (8, 5) alone it takes 14, 88 and 1,236 ms at x up to 10, 20 and 40, and allocates 16, 211 and 4,284 MB. It compares meanings for all x up to the bound and y up to x, and doesn't look at the target or z.

**One selection can serve many targets,** since it depends on the request and x's bound only. `carry` takes it as an argument. For all 92 targets from 0 to 91 in the last case that takes 2,059 ms with the ordinary search. With the solver it takes 8,206 ms: most of these targets have many rows, and there the solver doesn't pay.

**So the choice of the helper matters more than sharing the selection.** The solver pays with few branches and much behind them. This step has no rule that chooses: the helper stays an argument, and CA36A's caller stays the ordinary route.

**Live data:** selection alone keeps about 0.07 MB, the ordinary search up to 0.5 MB and the pruned one up to 1.5 MB for a single target.

**Method:** normal optimisation, a process for each request. One warm-up and seven interleaved rounds on an otherwise idle machine. No run was stopped. Raw samples in `raw.csv`. Live data in processes of their own with `-A64k -G1`. Times and allocation are compiled behaviour of these runs. Only the equality of the replies is a theorem for all requests.

## 5. Limits

- One guard at most, no statements about z, `bundle` only, as in CA36A and CA36B.
- Names and a path are tried as in CA35Q. The path isn't used for a guard.
- A cheaper `names?` would help most with a large bound for x. That is in CA35B, and wasn't touched.
- **Three refused files,** each with an accepted twin: `CutIsComplete`, `RefusedIsEmpty` and `RestForgotten`.

## 6. Reproducing this

- **File roles:** `Caller` runs and proves. `Controls` has the closed cases, and no module of the core imports it. Two refused files use it. `Program` and `ca36q/Main.agda` are for the compiled comparison only.
- **The audit:** `agda/caf2/run.sh roots $(cat agda/ca36q/roots.txt)`. Inventory: `agda/caf3/inventory/CA36Q.tsv`. A copy of `Controls` with the row (3, 0) for (4, 0) is refused, so that check runs.
- **The comparison:** `agda/ca36q/run.py`, by hand. CI doesn't run it.
- **The study's whole check:** `CLEAP_AGDA_BASE=36afec8374f7b6b662b882248d63123eb1c74846 agda/scripts/check.sh`. CI runs all of it.
- No unresolved assumption. CA35A, CA35B, CA35Q, CA36A and CA36B are used as landed.
