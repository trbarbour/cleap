# Report: step CA36A (which single guard is enough)

30 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA36.md` (PR 1571), CA36A · Trace [`doc/trace/CA36A.md`](../trace/CA36A.md) · Base `001d878051e87f7514eb0b44309bd2989dde4260` · Sources [`agda/clients/CA36A/`](../../agda/clients/CA36A), [`agda/test/refused/CA36A/`](../../agda/test/refused/CA36A), [`agda/ca36a/`](../../agda/ca36a)

## 1. Answer

**`select` tries every exclusion of a request as the one guard, and asks CA35B's `names?` for the rest.** CA35B tried the first exclusion only.

- **A success is a plan of CA35B,** so CA35B's and CA35Q's theorems hold for it.
- **A refusal is a proof** (`Refusal`): there are no names for the request, and no names for the rest, whichever of its exclusions is taken out.
- **The order and extra copies don't matter for a refusal.** Requests with the same statements are refused alike (`refused-alike`). The guard that is chosen may still depend on the order.
- **CA35B's plan does depend on the order.** The smallest case that something meets has x up to 2 and two exclusions.

Nothing is installed.

## 2. The class, exactly

The candidates are the exclusions written in the request, as `not-both u v`. For each, `without u v` takes out all its copies.

- **Sound:** the guard and the rest mean the request (`guarded`), with names for the rest.
- **Complete:** `None-of` covers every written exclusion. `one-copy` shows that taking out just one copy is no better.
- **Route:** names first, then the guard CA35B would take, then the others in the request's order. What CA35B answers is answered in the same way (`same-route`, `as-before`).

**The class isn't "any single guard".** "y isn't 1" with x up to 2 has the guard (1, 1), but the request doesn't write that exclusion, so `select` refuses. `Wider.decide` settles the larger question for every condition: names, or a guard at any pair, or a proof that no pair works. It only decides. CA35B's plans want a request for the rest, and here the rest is a condition. Said branch by branch, the same question has a plan (`written`).

## 3. Where the order mattered

| Request | x up to | CA35B's plan | `select` |
| --- | --- | --- | --- |
| not (1, 1), not (2, 1) | 2 | guard (1, 1) | the same |
| not (2, 1), not (1, 1) | 2 | refused | guard (1, 1) |
| not (0, 0), not (1, 0) | 0 | guard (0, 0) | the same |
| not (1, 0), not (0, 0) | 0 | refused | guard (0, 0) |

Nothing meets the request at x = 0, so its search is complete with no rows. The case at x up to 2 is the smallest for a request that something meets:

- With x up to 1, every such request has names (`up-to-0`, `up-to-1`), so no guard is needed.
- With one exclusion, CA35B's plan refuses only what has to be refused (`one-exclusion`). So two are needed, or two copies of one.

Of the 36 requests with two exclusions in range at x up to 2, CA35B's plan refuses 14 and `select` refuses 2 (`sweep`). Those two are not (1, 0) with not (2, 2), in both orders. No single guard at all works there (`two-needed`).

## 4. Replies

`Caller.ask` is CA35Q's caller with `select`. `kept` holds for all requests, bounds, targets, fuel, supplies, solver budgets and paths. `unsupported` now promises a `Refusal`. In CA35Q it only said what had been tried.

| Request, x up to 2 | Target, fuel | Reply |
| --- | --- | --- |
| not (2, 1), not (1, 1) | 7, enough | complete, (4, 0) |
| the same | 7, 3 units | incomplete, (4, 0) |
| the same | 4, enough | complete, no rows |
| not (1, 1) twice | 7, enough | complete, (4, 0). CA35B's plan refuses it |
| x is 1, x is 2 | any | unsupported |
| x is 2, y is 2, not (1, 0), not (2, 2) | 7, enough | complete, no rows |
| not (1, 0), not (2, 2) | any | unsupported |

A contradictory request is unsupported unless one of its exclusions makes the contradiction. Names always leave something, so they can't say "nothing".

**Three refused files,** each with an accepted twin: `FirstOnly`, `RefusedIsEmpty` and `OneLeftOut`.

## 5. Limits

- One guard at most, no statements about z, numerals as arguments, as in CA35B.
- At a refusal, `select` has run `names?` once for the request and once for each exclusion, and CA35B's plan once more. Nothing was compiled or timed.
- `Same` compares statements, not meanings. Two requests with the same meaning can differ: section 2 has an example.

## 6. Reproducing this

- **File roles:** `Select`, `Same`, `Wider` and `Caller` hold the theorems. `Controls` and `Others` are computed cases, and no module of the core imports them. `FirstOnly` and `RefusedIsEmpty` use `Controls`.
- **The audit:** `agda/caf2/run.sh roots $(cat agda/ca36a/roots.txt)`. Inventory: `agda/caf3/inventory/CA36A.tsv`. A copy of `Controls` with 13 for 14 in `sweep` is refused, so that check runs.
- **The study's whole check:** `CLEAP_AGDA_BASE=001d878051e87f7514eb0b44309bd2989dde4260 agda/scripts/check.sh`. CI runs all of it.
- No unresolved assumption. CA35B and CA35Q are used as landed.
