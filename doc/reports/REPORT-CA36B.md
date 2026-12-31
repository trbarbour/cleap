# Report: step CA36B (a private solver for the guard)

30 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA36.md` (PR 1571), CA36B · Trace [`doc/trace/CA36B.md`](../trace/CA36B.md) · Base `001d878051e87f7514eb0b44309bd2989dde4260` · Sources [`agda/clients/CA36B/`](../../agda/clients/CA36B), [`agda/test/refused/CA36B/`](../../agda/test/refused/CA36B), [`agda/ca36b/`](../../agda/ca36b)

## 1. Answer

**The guarded query now has a pruned search, `ask-guard`, with the outcome of the ordinary guarded search.** `guard-right` proves rows, order, repetitions and status for all numbers, supplies, solver budgets, fuel and decisions before the search. `CA19F.Program` is unchanged.

Two things prune, and they are separate:

- **The target.** CA35Q found no package for the guarded query. None is needed: CA18B's hints take any pair behind the test. So the package of `bundle` lends its test, and the guarded pair stands behind it. Agda checks that this is the tree of the generated `except` (`same-tree`).
- **The exclusion.** A subtree is skipped as soon as "x is u and y is v" is forced there.

**Most of the gain comes from the target.** The exclusion takes out one branch. That pays where there are few branches with much behind them, and it doesn't pay among many.

Nothing is installed.

## 2. When the exclusion is forced

`forced` looks at the two lifted numbers under what is known. It says yes exactly if every way that agrees makes them u and v:

- **Yes** gives x = u and y = v on every way that agrees (`forced-right`).
- **No** gives a way that agrees and on which x isn't u or y isn't v (`forced-wrong`).

What is known is either the decisions (`when-decided`), or also the bits that the solver's store has settled (`when-known`). If the answer is no, the search goes on as before. That is the fallback.

"Forced" is about what is known, not about the target. With x up to 2, z = 0 and target 4, only x = y = 1 pays, so nothing is left at the root. But neither the decisions nor the solver's ranges show it there, and the search goes on (`not-at-the-root`).

**Why a second reason to skip, and not one more constraint?** The solver's language (CA13H) has bits, equalities and differences, and no disjunction. "Not both" is a disjunction. So `Walk` asks after the solver has left a branch open. It is CA15E's search with that question added.

## 3. Target 4, and x unknown

x up to 2, z up to 2, without x = y = 1. The row (0, 1) stays. The ordinary search touches 136 nodes.

| Solver's budget | Target only | Exclusion when decided |
| --- | --- | --- |
| 0 | 136 | 108 |
| 1 | 78 | 50 |
| 20 | 58 | 38 |

- **x unknown, the first question about y answered:** not forced (`x-open`). The search goes on and touches 25 nodes of 81.
- **x unknown, but settled by the target:** with x up to 1 and z = 0 only x = y = 1 pays 4. The solver knows it at the root. So `when-known` touches no node, `when-decided` 3, and the ordinary search 18 (`at-the-root`).

## 4. Order, cut and fallback

- `rows-right` needs nothing but `Dead-right`: where the test says yes, no way that agrees has a row. It holds for any such test and any tree with true hints.
- **The status needs care.** The walked part can end where the ordinary search is cut (`unsettled`). If there is fuel for every open key at the start, every search ends, and that is asked once. Else each skipped subtree is asked, and where that doesn't tell, the ordinary search goes through that subtree for its status.
- `guard-work`: nodes touched, and nodes in the skipped subtrees, are together those of the ordinary search. With little fuel settling may visit some of the latter.

## 5. Compiled

3,000 random requests in five ways agree with a table of triples, in rows, order and status. 1,529 of them have too little fuel. The counts below are in `recorded.txt`, which has budgets 0, 1, 2, 5, 20 and 1000.

Nodes touched, how often the exclusion was asked and fell back, and ms for a process: the median of seven rounds.

| Case | Ordinary | Budget | Target only | When decided | Asked, fell back | When known |
| --- | --- | --- | --- | --- | --- | --- |
| x to 20, z to 20, target 40, not (8, 5) | 123,466; 158 ms | 0 | 123,466; 113 | 122,888; 286 | 19,803, all but 1 | 122,888; 335 |
| | | 5 | 11,937; 223 | 11,812; 207 | 2,901, all but 1 | 11,812; 212 |
| | | 1000 | 10,915; 220 | 10,795; 265 | 1,937, all but 1 | 10,795; 190 |
| x to 2, z to 80, target 4, not (1, 1) | 40,930; 326 ms | 0 | 40,930; 281 | 34,116; 242 | 1,635, all but 1 | 34,116; 244 |
| | | 5 | 16,334; 127 | 11,111; 89 | 903, all but 1 | 11,111; 95 |
| | | 1000 | 604; 56 | 350; 39 | 102, all but 1 | 350; 43 |
| x to 30, z = 0, target 91, not (30, 30) | 12,372; 25 ms | 0 | 12,372; 25 | 12,363; 76 | 3,003, all but 1 | 12,363; 70 |
| | | 5 | 12; 12 | 3; 13 | 5, 4 | 0; 10 |
| | | 1000 | 12; 13 | 3; 11 | 5, 4 | 0; 11 |

- **First case:** the solver touches a tenth of the nodes and takes longer than the ordinary search. Differences among the variants at budgets 5 and 1000 are within the ranges. At budget 0 the question about the exclusion more than doubles the time.
- **Second case:** the exclusion saves about 30% of the time on top of the target's solver.
- **Third case:** the target forces the exclusion at the root, so `when-known` touches nothing. In ms the start of the process, about 5, is a large part.
- **CA35Q's caller** takes as long as the ordinary search, as expected without a package.
- **Live data:** the pruned searches keep up to 4.8 MB where the ordinary one keeps 0.5 MB, since the report holds rows and skipped subtrees. Fuel was enough in all timed cases.

The question costs a walk through both numbers with a lookup in the list of decisions for each key. It's asked after every new decision, also those about z, which can't change the answer. Asking only after decisions about x and y would save most of it. That wasn't built.

**Method:** normal optimisation, a process for each request, the start included. One warm-up and seven interleaved rounds on an otherwise idle machine (Intel Xeon, 2.1 GHz). No run was stopped. Raw samples in `raw.csv`. Live data with `-A64k -G1`, in processes of their own, so that every collection sees all of it. The node counts are compiled behaviour of these runs. Only `guard-work` is a theorem for all requests.

## 6. Limits

- One exclusion, and `bundle` only. Another query needs its own point, as in `Guard`.
- Decisions before the search are told to the solver, but its ranges are computed without them.
- The three refused files, each with an accepted twin: `NotYetForced`, `WalkedIsAll`, `OnlyX`.

## 7. Reproducing this

- **File roles:** `Forced`, `Walk`, `Guard` run, `Right` and `GuardRight` prove. `Controls` has the closed cases, and no module of the core imports it. `Program` and `ca36b/Main.agda` are for the compiled comparison only.
- **The audit:** `agda/caf2/run.sh roots $(cat agda/ca36b/roots.txt)`. Inventory: `agda/caf3/inventory/CA36B.tsv`. A copy of `Controls` with 37 for 38 is refused, so that check runs.
- **The comparison:** `agda/ca36b/run.py`, by hand. CI doesn't run it.
- **The study's whole check:** `CLEAP_AGDA_BASE=001d878051e87f7514eb0b44309bd2989dde4260 agda/scripts/check.sh`. CI runs all of it.
- No unresolved assumption. CA15E, CA18B, CA19F, CA20F, CA35A and CA35B are used as landed. CA36A isn't used.
