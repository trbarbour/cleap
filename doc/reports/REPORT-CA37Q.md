# Report: step CA37Q (one caller, with a rule that picks the search)

1 January 2027 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA37.md` (PR 1637), CA37Q · Trace [`doc/trace/CA37Q.md`](../trace/CA37Q.md) · Base `464081702d59badc3065e2cc0e5b19bd8c7f4da6` · Sources [`agda/clients/CA37Q/`](../../agda/clients/CA37Q), [`agda/test/refused/CA37Q/`](../../agda/test/refused/CA37Q), [`agda/ca37q/`](../../agda/ca37q)

## 1. Answer

**One caller now has CA37B's wider class at about the price of CA37A's selection.** With x up to 30, finding the route took CA37B up to 645 ms. It takes at most 8 now, 4 of them the start of the process.

**The search is picked before it runs, by one number:** if z's bound is 16 or more, the solver with full pruning, and otherwise the ordinary search. On 60 unseen requests:

| Search | ms, all 60 | The longest | Within 2 ms of the best |
| --- | --- | --- | --- |
| **the rule** | 1,164 | 192 | 55 |
| always ordinary | 4,417 | 1,016 | 40 |
| always for the target only | 1,382 | 187 | 44 |
| always full pruning | 1,430 | 191 | 40 |
| the best of the three, known afterwards | 1,051 | 187 | 60 |

**No strategy changes a reply,** and that is proved. So the rule can only cost time. Nothing is installed.

## 2. What is proved

For every request, bound, target, fuel, supply, budget and strategy:

- **The route is CA37B's** (`wide-is`): the same names, the same pair for the guard, and the same names for the rest. It is refused exactly where CA37B proves that no one guard works.
- **The reply is that of CA37B's caller** (`same-reply`), with rows, order, repetitions and status. So its promises hold here too (`kept`): "complete" has exactly the requested rows, "incomplete" some of them in order, and "unsupported" stands for a proof.
- **Any two strategies have one reply** (`no-difference`), also when the fuel runs out.
- **Earlier successes stay** (`as-before`): what CA36Q supports has its reply.
- **Enough fuel** (`settles`): no reply is incomplete with fuel of at least twice x's bound plus z's bound.

**Why the selection is cheap:** the answers for the whole request are put in one table. To try a pair as the guard, only its place in the table changes (CA37A). `wide` does so for every pair that isn't wanted, in CA37B's order.

**The proof object isn't built.** `wide` returns the route only. A user who wants the evidence of a refusal calls CA37B's `choose`, at its price.

## 3. Selection and total

ms for a process, its start of about 4 included, median of seven rounds. The four middle columns include this step's selection:

| Request (x up to, z up to) | Selection, CA37B's | Selection, now | Rule | Ordinary | Target only | Full | CA37B's caller |
| --- | --- | --- | --- | --- | --- | --- | --- |
| few branches, a long z (2, 80) | 4 | 4 | 34 | 234 | 48 | 34 | 34 |
| names only (10, 40) | 9 | 4 | 36 | 262 | 38 | 37 | 41 |
| in between (14, 14) | 23 | 4 | 31 | 33 | 46 | 49 | 68 |
| in between (14, 22) | 24 | 4 | 86 | 92 | 80 | 87 | 100 |
| many branches (22, 26) | 278 | 4 | 304 | 327 | 292 | 311 | 582 |
| many branches, a short z (24, 2) | 145 | 4 | 14 | 13 | 104 | 110 | 257 |
| forced by the target (30, 0) | 645 | 5 | 21 | 21 | 10 | 9 | 654 |
| a contradiction (30, 30) | 192 | 5 | 7 | 7 | 14 | 7 | 191 |
| unsupported, "y is 1" (30, 30) | 535 | 8 | 8 | 8 | 8 | 8 | 532 |

- **Selection no longer matters** beside the search in any of these.
- **The solver loses with many branches and few z.** It then works at each branch for next to nothing. The ordinary search loses when it has to go through a long z.
- **Memory goes the other way.** The solver keeps up to 1,908 kB live, the ordinary search 730 for the same request.

## 4. The rule

**It was fixed before the unseen requests were drawn.** The number 16 comes from 320 other random requests. There the rule took 6,994 ms, and the best search for each request 6,470. Rules that also look at x's bound did no better, so they were left out.

**Where it loses:**

- x up to 23, z up to 17, target 91: 167 ms for the ordinary search's 117. It has many branches, and z is just past the edge.
- x up to 18, z up to 15, target 12: 56 ms for the solver's 19. It is just before the edge, and the target leaves few answers.
- The request in the table that the target forces: 21 ms for 9.

So the rule is good on the whole and not the best for each request. Two of its losses depend on the target, which it doesn't look at.

**The unseen requests** are random: x's bound from 2 to 24, z's from 0 to 60, one to three statements, supported ones only. Requests that would take the ordinary search very long are left out (x's bound squared times z's bound over 12,000), which favours the ordinary search. `recorded.txt` lists all 60.

## 5. Checked against a model

3,000 random compiled requests with x up to 4 agree with an independent Python model that tries all answers: 1,746 by names, 1,016 with a guard and 238 unsupported. CA37B's route and this one are printed and are equal. CA37B's caller, the rule and the four strategies (ordinary, and the solver with each of its three helpers) give one reply each time, 933 of them incomplete.

**Method:** normal optimisation, a process for each request, one warm-up and seven interleaved rounds on an otherwise idle machine. No run was stopped. Ranges, allocation and live data are in `times.txt`, raw samples in `raw.csv`. Live data are from processes of their own with `-A64k -G1`. Times are compiled behaviour, not theorems.

## 6. Limits

- One guard at most, no statements about z, `bundle` only, as in CA37B.
- The rule is for this tree and this solver. The number 16 has no meaning elsewhere, and no bound on time is proved.
- **`Hidden` reaches private helpers of CA36A.Wider and CA37B.Choose** by reflection, for the proof only. It adds no assumption.
- **Three refused files,** each with an accepted twin: `WantedPair`, `CutIsComplete` and `SolverAlways`.

## 7. Reproducing this

- **File roles:** `Wide` finds the route, `Same` proves that it is CA37B's, and `Caller` has the rule, the strategies and the theorems. `Hidden` is for proofs. `Controls` has the closed cases, and no module of the core imports it. `Program` and `ca37q/Main.agda` are for the compiled comparison only.
- **The audit:** `agda/caf2/run.sh roots $(cat agda/ca37q/roots.txt)`. Inventory: `agda/caf3/inventory/CA37Q.tsv`. A copy of `Controls` with the row (3, 0) for (4, 0) is refused, so that check runs.
- **The comparison:** `agda/ca37q/run.py`, by hand. CI doesn't run it. The 320 requests behind the number 16 aren't part of the study.
- **The study's whole check:** `CLEAP_AGDA_BASE=464081702d59badc3065e2cc0e5b19bd8c7f4da6 agda/scripts/check.sh`. CI runs all of it.
- No unresolved assumption. CA36A, CA36B, CA36Q, CA37A, CA37B and what they use are taken as landed.
