# Task brief: step V13 (region tables: exact roots, a sharing identity, call summaries)

19 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-S11-V12-G1-P12-E6.md` (its section on V12, and step 4 of its order), `doc/reports/REPORT-V12.md` (F3), and `doc/DESIGN.md` Q25, D38

## Goal and scope

Step V12's checks establish that a region table is well formed and that its parent edges are those of a supplied list of call sites. They don't establish that the list represents the program. Three gaps are named in the review; this step closes the first two and generates the summary for the shapes the model covers.

Parts, in stop order:

- **V13.1** Exact roots.
- **V13.2** A sharing identity that survives inlining.
- **V13.3** Call summaries: delegation against local allocation.
- **V13.4** The summary proved from the model for one recursive call.
- **V13.5** A summary supplied at instantiation for a higher-order callee.

You may edit `Cleap/Bridge/Regions.lean`, `Cleap/Bridge/AllocRec.lean`, `Cleap/Bridge/V10Tests.lean`, and `recToRefS` with its neighbours in `Cleap/Meta/PairTarget.lean`. `doc/TASK-V11.md` edits the pair source modules; `doc/TASK-P13.md` edits the key generators. Don't edit those.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** A change that adds generated declarations merges `main` and re-pins `Cleap/Bridge/AuditAll.lean` before review. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

On Lean 4.25.0 at `5b82050`, both evaluate to `true`:

```lean
#eval (check (layout [1] 3 ++ [{ owner := 99, suffix := [2], site := .branch }])) matches .ok ()
#eval (edgeCheck ⟨[0], [1]⟩ [1] 3 (layout [1] 3 ++ [{ owner := 99, suffix := [2], site := .branch }])) matches .ok ()
```

A fresh, parentless owner at `[2]` beside the three-level table rooted at `[1]` passes the table check and the edge check. It meets no existing region and it changes the context at `[2]`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| G1 | Three claims | Kept as three: the table is well formed (`check_ok`); its edges are the summary's (`edgeCheck_ok`); the summary represents the program's sharing and each exposed site's intended owner and sort. This step adds what it can to the third and says what remains per instance. |
| G2 | Roots | A generated table is exact: `edgeCheck` takes the permitted roots and refuses a parentless entry outside them. A hand table may declare additional roots explicitly; an undeclared one is refused. |
| G3 | Identity | Each call in the summary carries an identity fixed before inlining (the source binding, or the call's position in the uninlined body). Two occurrences with one identity may share a supply. Two with different identities may not, whatever the summary looks like after duplicates are removed. |
| G4 | The walker | The test walker stops removing duplicates by supply alone; it groups by G3's identity and reports a supply used under two identities. |
| G5 | Two kinds of site | A summary entry is a *delegation* (a subregion handed to a callee, with what remains to the caller) or a *local allocation*. `CallSites`' two lists become this, or are derived from it. |
| G6 | From the model | For the one-recursive-call shape, the summary is proved from `recLS`: a theorem, not a table compared with a walk. |
| G7 | Higher order | A higher-order callee has no summary at its definition. One is supplied where it is instantiated and checked there. An unknown callee is still refused, by name. |
| G8 | Sort | `typed_every_fuel` gives the innermost entry's sort. That it is the sort the program requires stays an obligation per instance; the generator emits it as a named goal, and the report says where it was discharged. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| I1 | `edgeCheck` passing implies: the parentless entries are exactly the permitted roots | Required for V13.1 |
| I2 | A summary whose identities are distinct has pairwise disjoint supplies (from `Disj.sites`), and conversely the check refuses a shared supply under two identities | Required for V13.2 |
| I3 | G6, for `addC` | Required for V13.4 |
| I4 | G7's check is sound: a checked instantiation yields a table that passes I1 | Wanted |

## Tests

| Id | Test |
| --- | --- |
| T1 | The extra root above: refused. The same entry declared as an additional root of a hand table: accepted. |
| T2 | Two independent calls mutated to use one supply: refused, though the summary after removing duplicates by supply is unchanged. Pin the old walker's acceptance in the report, once. |
| T3 | `addTwo`: one call that appears twice after inlining still passes. |
| T4 | A delegation recorded as a local allocation, and the reverse: two refusals. |
| T5 | A higher-order callee with a correct summary, with a summary that delegates too much, and with none: accepted, refused, refused by name. |
| T6 | V10's and V12's tests, unchanged statements. |

## Acceptance criteria

1. No statement of V10 or V12 is weakened.
2. `lake build KicsLean Cleap` passes; axioms unchanged.
3. The two-call refusal of V12 (Z5) stays until two calls are modelled; this step doesn't lift it.

## Out of scope

Two recursive calls in the model. Moving other completeness rules to the support notion. A bound on time from fuel.

## What to report back

`doc/reports/REPORT-V13.md`. Design findings matter most: where the identity can be taken from, and whether the lifter has it without a new record; what of the third claim is still owed per instance; whether a summary composes across two generated functions. `doc/TRACE.md` section 109 is reserved.
