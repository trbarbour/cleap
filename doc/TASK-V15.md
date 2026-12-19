# Task brief: step V15 (an instantiated summary is checked as a table; a callee at its delegated root)

19 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-B8-V11-G2-NEG3-P13-S12-E7-V13.md` (its section on V13), `doc/reports/REPORT-V13.md` (in pull request 207), and `doc/DESIGN.md` Q25

## Goal and scope

**Start this step when step V13 (pull request 207) has merged.**

Step V13's `instantiate_exact` is true as stated and weaker than it looks: an instantiation that succeeds, with identities and roots checked, can still build a table that isn't well formed.

Parts, in stop order:

- **V15.1** The counterexample, as a test; the table check before use.
- **V15.2** The representation: a callee that allocates at the root it receives.
- **V15.3** Repeated identical uses.
- **V15.4** A summary tied to its closure.
- **V15.5** Function-valued arguments behind a wrapper.

You may edit `Cleap/Bridge/Regions.lean`, `Cleap/Bridge/V10Tests.lean` and the checks around `recToRefS` in `Cleap/Meta/PairTarget.lean`. No other brief edits these.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** A change that adds generated declarations merges `main` and re-pins `Cleap/Bridge/AuditAll.lean` before review. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

On Lean 4.25.0, on pull request 207's head `3064c76`, with V13's `hoSum` and the callback's summary changed from path `[0, 0]` to `[0]`:

```lean
def hoRoot : SumEnv := [(.param "k", [{ ident := [0], path := [0], kind := .alloc }])]
```

`instantiate hoRoot hoSum` succeeds; `identCheck` and `rootCheck [[5]]` on the result pass; `check (flatTable flat [5])` fails with "the region of owner 2 does not strictly contain the region [0, 5] of its child, owner 3". The suffixes are `[5]`, `[1, 5]`, `[0, 5]`, `[0, 5]`. With `hoGood` all four pass.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| W1 | Before use | Every consumer of an instantiated table runs `check` on it. `exactCheck` is either made to call `check` or renamed so that its name doesn't suggest it; choose, record. |
| W2 | The shape, meanwhile | Until W3 is built, an instantiation whose callee allocates at the delegated root is refused by name at instantiation, not later at the table. |
| W3 | The representation | A callee that allocates at the very root it receives is recorded as a *use of the delegated root by that owner*. No second owner of one region is created. Nesting between distinct owners stays strict. If this can't be done without changing `Entry`, the alternative is to require proper descent when child entries are built; say which was done and why. |
| W4 | The stronger theorem | After W3: a successful instantiation, with identities checked, yields a table that passes `check`. If it still fails, the report gives the next counterexample. |
| W5 | Canonical uses | Repeated identical uses are merged before one owner is assigned per list entry; or unique identities are an input invariant, checked. |
| W6 | Summary and closure | A summary looked up in a list is data. Each callee has a unique binding, and a checked relation ties the callee, captured supply included, to its summary. `resolved` is produced only by a validated instantiation; a raw tag isn't accepted as one. |
| W7 | One level of composition | A caller's proof reuses a callee's theorem quantified over all supplies, without unfolding the callee's recursion. One example. |
| W8 | Coordinates | Caller coordinates for closures, relative coordinates for named callees. Unchanged. |
| W9 | Obligations | The lift equation, the identity check, root and edge checks, parent validity and `SortGoal` stay separate obligations, each named where it is discharged. `recLS_covers` bounds where sites occur; it gives neither unique origins nor exact use. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| E1 | W4 | Required for V15.2 |
| E2 | W6: a validated instantiation is sound for the closure it names | Required for V15.4 |
| E3 | W7's example | Wanted |

## Tests

| Id | Test |
| --- | --- |
| T1 | `hoRoot`: refused by name (W2), then accepted with a well-formed table (W3). `hoGood` unchanged. |
| T2 | A summary with one use listed twice: canonical, one owner (W5). |
| T3 | A raw `resolved` tag with no validated instantiation behind it: refused. |
| T4 | A function-valued argument passed to an unmodelled consumer as an explicit lambda, behind a wrapper, and as a partial application: the production check and the test walker agree on all three; each is refused or has a checked explanation that the value is a shared result. |
| T5 | V13's tests, unchanged statements. |

## Acceptance criteria

1. No statement of V12 or V13 is weakened.
2. The wide walker stays a test instrument; no production path depends on its acceptance policy.
3. Axioms unchanged.

## Out of scope

Two recursive calls in the model. Emitting identities with the lift. Moving other completeness rules to the support notion.

## What to report back

`doc/reports/REPORT-V15.md`. Design findings matter most: which representation W3 took and what it cost; whether the production check and the walker differed on T4 before the change; what emitting identities with the lift would replace. `doc/TRACE.md` section 117 is reserved.
