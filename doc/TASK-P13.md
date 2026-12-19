# Task brief: step P13 (key consistency by its sufficient condition; a shared guard)

19 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-S11-V12-G1-P12-E6.md` (its section on P12, items 1, 4 and 5), `doc/reports/REPORT-P12.md` (F3, F6), and `doc/DESIGN.md` Q24, L19

## Goal and scope

Step P12's report proposes to state that the superset direction of a pair's posts never rejects a generated program. The review narrows that: a raw-term refutation and examples with disjoint sites don't make a theorem about everything the lifter emits. This step states the sufficient condition, proves the two ways of meeting it, and leaves the generator invariant unclaimed. It is small.

Parts, in stop order:

- **P13.1** The condition and its two sources.
- **P13.2** The scoped demand law's premises, recorded.
- **P13.3** A literal continuation in the legality walk.

You may edit `Cleap/Std/ProdDemand.lean`, `Cleap/Std/ProdGen.lean`, `Cleap/Meta/Keys.lean`, `Cleap/Meta/Legal.lean` (the `cleap_legal` tactic only) and `Cleap/Bridge/P12Tests.lean`. `doc/TASK-E7.md` removes one instance from `Cleap/Std/ProdGen.lean`; whichever merges second merges `main` first.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** A change that adds generated declarations merges `main` and re-pins `Cleap/Bridge/AuditAll.lean` before review. Do not edit `doc/DESIGN.md`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| K1 | The condition | At a fixed valuation: every key that occurs in both fields' selected post lists carries the same atom in both. With each field's own key consistency this gives the pair's. |
| K2 | Disjoint regions | Fields that are independent calls under distinct supply sites have no common key. From `Disj.sites`. |
| K3 | A shared guard | A guarded computation bound once by `let` and used in both fields has common keys with one payload. This case passes, and it is the case K2 doesn't cover. |
| K4 | What isn't claimed | "A generated program is never rejected by key consistency." It would be an invariant of the lifter, quantified over its output; it is recorded as open, with K2 and K3 as the known cases. An unproved capability is reported as unproved, never as "cannot be lifted". |
| K5 | The scoped law | The doc comment of `posts_mem` and of the pair's agreement lemma lists the premises actually used (`ScopeSat σ Γ`, a valid branch, a holding valuation), and says that inclusion of actual posts in the list isn't the converse. No statement changes. |
| K6 | `LegalHole` | Stays a separate class. Not folded into `LegalShape`. |
| K7 | Literal continuation | `cleap_legal` may apply the typed narrowing lemma once when the continuation is syntactically a lambda, with a bound on the applications. It doesn't unfold a lift. The raw-term theorem of P12 stays, proved without the tactic. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| L1 | K1 | Required for P13.1 |
| L2 | K2 | Required for P13.1 |
| L3 | K3, for one generated query: `let g := (guarded computation); (g, g)`, or the nearest form the surface accepts, with generated `keyCons` | Required for P13.1 |

## Tests

| Id | Test |
| --- | --- |
| T1 | L3's query when the left field fails before the right is probed: key consistency still holds, by K1. |
| T2 | Two independent calls in the two fields: K2. |
| T3 | P12's raw term (one key, two atoms): still refused. |
| T4 | K7: a raw term with a lambda continuation, closed by the tactic; and the same theorem by hand beside it. |

## Acceptance criteria

1. No statement of P12 changes.
2. The owner scan and the contract check pass.

## Out of scope

The lifter invariant of K4. A second record owner and the positional rule. `p.1 =:= p.2`.

## What to report back

`doc/reports/REPORT-P13.md`: whether K3's query needed anything the generator lacked; a proof sketch or a counterexample for K4's invariant, if one turned up. `doc/TRACE.md` section 110 is reserved.
