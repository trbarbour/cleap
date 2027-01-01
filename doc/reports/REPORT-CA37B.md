# Report: step CA37B (a guard that the request doesn't write)

31 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA37.md` (PR 1637), CA37B · Trace [`doc/trace/CA37B.md`](../trace/CA37B.md) · Base `d9903a84b871aaf2d4d1d959928b16f54725d6b1` · Sources [`agda/clients/CA37B/`](../../agda/clients/CA37B), [`agda/test/refused/CA37B/`](../../agda/test/refused/CA37B), [`agda/ca37b/`](../../agda/ca37b)

## 1. Answer

**`ask` now runs the guards that CA36A.Wider could only decide.** "y isn't 1" with x up to 2 was unsupported and gets all its rows.

- **CA36Q's route comes first,** and what it supports keeps its reply at every fuel (`as-before`).
- **Only after a refusal** every pair (u, v) is tried as the one guard, also a pair that the request doesn't write. The names then say "the request, or this pair", and the guard takes the pair out.
- **"Unsupported" is now a proof for the whole class:** no names, and no single guard at any pair with names for any condition (`Beyond`).

**Most of the gain is contradictions.** In 3,000 random requests, 625 are newly supported, and 535 of those have no pair at all, such as "x is 0 and x is 1". Such a request is never refused now, for any bound (`contradiction`). It gets "complete" with no rows.

Nothing is installed.

## 2. What is proved

For every request, bound, target, fuel, supply, budget and helper:

- **The rows** (`kept`): "complete" has exactly the requested rows, "incomplete" some of them in order.
- **The status** (`same-reply`): the reply is that of the route's ordinary search, with rows, order, repetitions and status.
- **Enough fuel** (`settled`): with fuel of at least twice x's bound plus z's bound, no reply is incomplete.
- **Two requests of the same meaning get one reply** if there is enough fuel (`same-answer`). They need to agree only for x up to the bound and y up to x. Whether they are supported also depends on that meaning only.

## 3. Little fuel

**Two requests of the same meaning can get different guards.** With x up to 2, "y isn't x less 1, not (2, 0)" is run with a guard at (2, 0), and "not (2, 1), not (2, 0)" with one at (2, 1).

**No theorem here says that their replies agree when the fuel runs out,** and none is promised. No difference was found either:

- Compiled, with x up to 2, 3 and 4, every fuel from 0 to 7, targets to 13 and z up to 1. The requests have up to two statements, or two or three exclusions in any order. Three meanings at each bound have more than one guard.
- In a separate count of the questions left open, for all 397 such meanings with x up to 5. This count isn't part of the study.

## 4. Newly supported requests

x up to 2, z = 0 unless said:

| Request | Target | CA36Q | Now |
| --- | --- | --- | --- |
| y isn't 1 | 7 | unsupported | complete, (4, 0) |
| y isn't 1 | 4 | unsupported | complete, no rows |
| y isn't 1, z up to 1, fuel 3 | 7 | unsupported | incomplete, (4, 0) |
| x is 0, x is 1 | 4 | unsupported | complete, no rows |
| not (2, 1), not (1, 1) | 7 | complete, (4, 0) | the same |
| not (1, 0), not (2, 2) | 7 | unsupported | unsupported |

**One guard is still little when x grows.** The model counts the sets of pairs:

| x up to | All sets | Said by names | More with one guard |
| --- | --- | --- | --- |
| 1 | 8 | 7 | 1 |
| 2 | 64 | 35 | 21 |
| 3 | 1,024 | 155 | 253 |
| 4 | 32,768 | 651 | 2,009 |

"y isn't 1" is one of them with x up to 2, and is beyond the class from 3 on. "y isn't b", with b x's bound, always is in it: it takes out one pair.

**3,000 random compiled requests** with x up to 4 agree with an independent Python model that tries all answers: 1,829 by names, 298 with a written guard, 625 with another guard and 248 unsupported. The ordinary search and the three helpers give one reply each time. 936 replies are incomplete, 158 of them with a new guard.

## 5. What the decision costs

ms for a process, its start of about 4 included, median (range) of seven rounds:

| Request | x up to | CA36A's selection | With all pairs |
| --- | --- | --- | --- |
| y isn't x's bound (the last pair tried) | 10 | 10 (8 to 12) | 18 (17 to 22) |
| | 20 | 66 (66 to 73) | 185 (154 to 215) |
| | 30 | 347 (339 to 378) | 1,011 (821 to 1,296) |
| x is 0 and x is 1 (the first pair tried) | 10 | 5 (4 to 6) | 7 (7 to 9) |
| | 20 | 5 (4 to 6) | 37 (30 to 39) |
| | 30 | 6 (5 to 7) | 190 (184 to 200) |
| y is 1 (beyond, most pairs tried) | 10 | 5 (4 to 6) | 12 (11 to 13) |
| | 20 | 5 (5 to 6) | 101 (99 to 107) |
| | 30 | 7 (6 to 8) | 532 (420 to 693) |
| y isn't 1 (beyond, few pairs tried) | 30 | 8 (7 to 9) | 64 (54 to 77) |

- **Names and written guards** don't pay for the new part: 642 ms (555 to 753) against 657 (642 to 865) for not (30, 30).
- **A pair that fails is cheap,** because its answers miss early. The two or three tests that succeed cost most.
- **It's CA35B's `names?` that is slow,** as in CA36Q. A cheaper selection isn't used here, because no step may use a sibling that is still under review. CA37Q is to join the two.

**Whole request,** "y isn't 1", x up to 2, z up to 80, target 4: the solver for the guard takes 33 ms (27 to 35) and the ordinary search 232 (229 to 285). So CA36B's pruning also works for a guard that the request doesn't write. For "y isn't 10" with x up to 10 and one target, nearly all of the 17 ms is the selection.

**Live data:** the decision keeps at most 86 kB, against 53 for a process that does nothing. The searches keep up to 561 kB.

**Method:** normal optimisation, a process for each request, one warm-up and seven interleaved rounds on an otherwise idle machine. No run was stopped. Raw samples in `raw.csv`, summary and live data in `times.txt`, the latter in processes of their own with `-A64k -G1`. Times are compiled behaviour, not theorems.

## 6. Limits

- One guard at most, no statements about z, `bundle` only.
- The first pair that works is taken, in the order of u and then v. No attempt is made to find the best one.
- **`Hidden` reaches three private lemmas of CA35B.Run** by reflection, as CA18A did. They already speak about any condition, but CA35B exports them for requests only. It adds no assumption.
- **Three refused files,** each with an accepted twin: `GuardForgotten`, `CutIsComplete` and `BeyondIsEmpty`.

## 7. Reproducing this

- **File roles:** `Choose` picks the route, `Caller` runs it, and both prove. `Rows` and `Hidden` are for proofs. `Controls` has the closed cases, and no module of the core imports it. The refused files use it. `Program` and `ca37b/Main.agda` are for the compiled comparison only.
- **The audit:** `agda/caf2/run.sh roots $(cat agda/ca37b/roots.txt)`. Inventory: `agda/caf3/inventory/CA37B.tsv`. A copy of `Controls` with the row (3, 0) for (4, 0) is refused, so that check runs.
- **The comparison:** `agda/ca37b/run.py`, by hand. CI doesn't run it.
- **The study's whole check:** `CLEAP_AGDA_BASE=d9903a84b871aaf2d4d1d959928b16f54725d6b1 agda/scripts/check.sh`. CI runs all of it.
- No unresolved assumption. CA35A, CA35B, CA35Q, CA36A, CA36B and CA36Q are used as landed.
