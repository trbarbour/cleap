# Task brief: step V12 (reachable support as the general rule; a region check that looks at parents)

19 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-NEG2-S10-V9-V10-E5-P10-P11.md` (its section on V10, and step 4 of its order), `doc/reports/REPORT-V10.md`, and `doc/DESIGN.md` Q25, D38

## Goal and scope

Step V10 left two forms of support side by side (`Supp`, `SuppR`) and a region table whose check compares regions pairwise. Astra chose reachable support as the general rule and asked that the check look at the parent it is given.

Parts, in stop order:

- **V12.1** The region check.
- **V12.2** Agreement of reachable environments.
- **V12.3** The consumer of one step of the iteration.
- **V12.4** The recursion theorem on reachable support.
- **V12.5** The lift equation's shape restrictions, recorded; sort and owner in the typing theorem.

You may edit `Cleap/Bridge/Regions.lean`, `Cleap/Bridge/ReachSupp.lean`, `Cleap/Bridge/ReadSetTerm.lean`, `Cleap/Bridge/RecSupply.lean`, the allocating-recursion modules and `Cleap/Bridge/V10Tests.lean`. `doc/TASK-V11.md` edits `Cleap/Bridge/PairEnv*.lean`; don't edit those.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** A change that adds generated declarations merges `main` and re-pins `Cleap/Bridge/AuditAll.lean` before review. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

On Lean 4.25.0 at `b87b655`, both evaluate to `true`:

```lean
#eval (check [{ owner := 0, suffix := [1], site := .branch, parent := some 99 }]) matches .ok ()
#eval (check [{ owner := 0, suffix := [1], site := .branch, parent := some 0 }]) matches .ok ()
```

A parent that doesn't exist passes, and so does an entry that is its own parent. (These are evaluations; `decide` didn't reduce the proposition.)

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| Z1 | Parents | `check` requires: a declared parent is an owner in the table; it isn't the entry itself, and the parent relation has no cycle; the parent's region strictly contains the child's. Each failure has its own message. |
| Z2 | Delegation is a call | For generated tables, each parent edge corresponds to a call in the lifted term: the generator emits the edge from the call site, and a test compares the table's edges with the call sites found by walking the term. |
| Z3 | The general rule | `SuppR`. `Supp` stays as a derived form through `supp_iff_suppR`, whose premise is `TailFail t` (every out-of-range alternative is `.fail`). Without that premise there is no conversion from `SuppR` to `Supp`: `tailT_no_read_set` has reachable support and no full support. |
| Z4 | Direction | Where a support hypothesis sits to the left of an arrow, the conversion goes the other way. So the order is fixed: V12.2, then V12.3, then V12.4. No theorem is migrated by rewriting with `Supp.toR` under a higher-order premise. |
| Z5 | Shape restrictions | `IsRecLS` is generated for one syntactic recursive call. Two calls are refused with a pinned message until modelled. The restriction is written in the generator's doc comment and tested. |
| Z6 | Sort and owner | `typed_every_fuel` states the sort of each allocated site and the owner whose region holds it, not only that some typing exists. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| A1 | `check es = .ok ()` implies Z1's three properties | Required for V12.1 |
| A2 | Two environments that agree on reachable support give equal readings | Required for V12.2 |
| A3 | `iterS_cmp`'s step consumer on `SuppR` | Required for V12.3 |
| A4 | `CmpF.recNatS` on `SuppR`, with the present theorem derived | Required for V12.4 |
| A5 | Z6 | Required for V12.5 |

## Tests

| Id | Test |
| --- | --- |
| T1 | The two entries above, a two-cycle, and a parent whose region equals the child's: four refusals. |
| T2 | V10's layout still passes. |
| T3 | Z2: a table with one edge removed, and one with an edge to a non-caller, both refused. |
| T4 | Z5's refusal. |
| T5 | The separating case is a tail that does **not** fail: out-of-range alternatives that are numerals of every size (`tailT`). A4 applies on `SuppR`; the `Supp` form has no finite read set (`tailT_no_read_set`). Pin both. And a term with `TailFail`: both forms apply and agree. |

## Acceptance criteria

1. No statement of step V10 is weakened; each is derived or kept.
2. `lake build KicsLean Cleap` passes; axioms unchanged.

## Out of scope

Allocation in recursive steps in the emitter. A bound on running time from fuel. The binding search.

## What to report back

`doc/reports/REPORT-V12.md`. Design findings matter most: where the direction of the conversion bit; whether Z2 is checkable for a higher-order callee; whether `Supp` still has a caller. `doc/TRACE.md` section 103 is reserved.
