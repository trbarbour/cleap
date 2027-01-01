# Report: step CA38B (a second guard)

1 January 2027 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA38.md` (PR 1701), CA38B · Trace [`doc/trace/CA38B.md`](../trace/CA38B.md) · Base `ee6f58ca95016c5ff6ebb078d4919f7ee78657e3` · Sources [`agda/clients/CA38B/`](../../agda/clients/CA38B), [`agda/test/refused/CA38B/`](../../agda/test/refused/CA38B), [`agda/ca38b/`](../../agda/ca38b)

## 1. Answer

**A second guard is a real gain from x up to 2 on, and it can be found quickly.** A guard takes one pair (x, y) out of the search. The caller first does what CA37Q does. Where CA37Q refuses, it looks for two pairs and names beside them.

- **The smallest case:** x up to 2, "(x, y) isn't (1, 0) and isn't (2, 2)". CA37Q refuses it, and now it has its rows.
- **Below that a second guard adds nothing** (`one-is-enough`): with x up to 1, one guard is enough for every condition.
- **With x up to 2, two guards are enough for every condition** (`two-are-enough`). Eight of the 64 conditions need both.
- **"Unsupported" is a proof:** no names, no guard and no two guards say the request.
- **Finding two guards takes under 1 ms** in the requests measured with x up to 30. A refusal can cost up to 0.6 s there (section 5).

Nothing is installed.

## 2. The class

A request is supported if names together with guards at no more than two pairs say it, for all pairs that the search meets (`Guarded-by-two`). The names may say any condition M.

**One question per two pairs decides it.** If guards at two pairs work with some M, then M says "the request, or one of the two pairs". So each two unwanted pairs are tried once, in the order of x and then y:

- **The same pair twice** is one guard, and CA37Q has tried that (`later-differs`, `no-two`).
- **A pair that the request wants** can't be guarded, so it isn't tried.

## 3. What is proved

For every request, bound, target, fuel and supply, and each strategy:

- **CA37Q's successes keep their reply** (`as-before`), because they are tried first.
- **The reply has the wanted rows** in order and with their repetitions: all if it is complete, a part in order if it is cut (`kept`). "Unsupported" means `Beyond-two`.
- **All strategies give one reply** (`no-difference`), that of the route's ordinary search, also when the fuel runs out (`same-reply`).
- **With enough fuel no reply is cut** (`settled`).
- **Requests of one meaning get one reply** with enough fuel (`same-answer`). For little fuel nothing is proved.
- **What runs finds what the specification finds** (`quick-two-is`): the same first two pairs and the same names.

For two guards there is one solver, the one for the target. CA37Q's setting for more pruning is ignored there.

## 4. Against a separate model

The Python model lists the triples and tries all answers by depth as bit sets. x is up to 4, with up to four statements.

| Requests | Names only | One guard | Two guards | Refused |
| --- | --- | --- | --- | --- |
| 3,000 random | 1,765 | 989 | 147 | 99 |
| 1,000 with a statement twice | 423 | 428 | 83 | 66 |
| 1,000 contradictions | 0 | 1,000 | 0 | 0 |

- **The kind, the two pairs, the rows and the order agree** in all 5,000. 1,341 of the replies are cut.
- **Of what CA37Q refused,** 147 of 246 random requests are now answered. So the gain is 5% of all random requests.
- **Two presentations:** 273 meanings that need two guards, each written in two ways, got the same route and the same reply at every fuel tried.

**With a larger bound two guards say less and less** (model only, all conditions):

| x up to | Conditions | One guard at most | Two at most | Three at most |
| --- | --- | --- | --- | --- |
| 1 | 8 | 8 | 8 | 8 |
| 2 | 64 | 56 | 64 | 64 |
| 3 | 1,024 | 408 | 720 | 940 |
| 4 | 32,768 | 2,660 | 7,048 | 13,664 |

## 5. Time

One process each, seven interleaved rounds after a warm-up, medians in ms. Starting alone takes 3.7. x is up to 30:

| Request | CA37Q's selection | This selection | Whole, ordinary | Whole, solver |
| --- | --- | --- | --- | --- |
| names | 3.9 | 3.9 | 36.4 | 182.1 |
| one guard | 4.1 | 4.0 | 39.3 | 219.1 |
| two, near the start | 4.0, refused | 4.1 | 38.2 | 217.0 |
| two, at the end | 4.4, refused | 4.5 | 42.5 | 220.8 |
| refused: three pairs | 4.4 | 4.7 | 4.9 | 4.8 |
| refused: "y is 1" | 7.8 | **591.2** | 586.3 | 591.0 |
| a contradiction | 4.0 | 4.1 | 4.4 | 10.5 |

- **The price of a refusal depends on how many pairs are unwanted.** "y is 1" has 466 unwanted pairs, so 108,345 twos are tried. With x up to 20 it takes 77 ms, and with x up to 10, 8 ms.
- **The caller's work after the selection is as before.** The solver loses here because z is at most 4. CA38Q compares the searches.
- **Live data** is at most 91 kB for a selection, and 470 kB for the ordinary search and 1,876 for the solver.

Ranges, allocation and all cases are in `agda/ca38b/times.txt`, and the samples in `raw.csv`. No run timed out. These are measurements and not bounds.

## 6. Limits

- Two guards at most, and the same bundle as in CA37Q.
- **No limit on the time of a refusal.** A caller with large bounds may want one, and "not found in time" would then be another reply than "unsupported".
- **Three refused files,** each with an accepted twin: `OneGuardForgotten`, `CutIsComplete` and `OneIsEnoughAtTwo`.

## 7. Reproducing this

- **File roles:** `Two`, `Searched`, `Solver` and `SolverRight` are the search behind two guards. `Choose` is the specification and `Fast` what runs. `Caller` joins them. `Hidden` reaches four private lemmas of CA35B by reflection. `Small` and `Controls` are computed cases. `Program` is for the compiled comparison only.
- **The audit:** `agda/caf2/run.sh roots $(cat agda/ca38b/roots.txt)`. Inventory: `agda/caf3/inventory/CA38B.tsv`. A copy of `Controls` with 9 for 8 conditions is refused, so that check runs.
- **The comparison:** `agda/ca38b/run.py check`, `measure`, `live` and `table`, by hand. CI doesn't run it. The table of section 4 on all conditions comes from `agda/ca38b/count.py`.
- **The study's whole check:** `CLEAP_AGDA_BASE=ee6f58ca95016c5ff6ebb078d4919f7ee78657e3 agda/scripts/check.sh`. CI runs all of it.
- No unresolved assumption. CA35B, CA36A, CA36B, CA37A, CA37B and CA37Q are used as landed.
