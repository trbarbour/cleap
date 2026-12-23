# Task brief: step A12 (a function's binder that is another name for a variable)

23 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/reports/REPORT-A11.md`, [the review of the Lean work](REVIEW-LEAN-THROUGH-399.md) (section 3) and `doc/DESIGN.md` D3, D27

**Near the root:** `Cleap/Meta/LetNames.lean`, under the lifter; lands alone. Small.

## Goal and scope

`n |> fun k => f k` calls the recursion at `n` under another name. Step A11 resolves such a name when a `let` gives it. This step does so for a lambda that is applied where it stands, and for nothing wider.

One part. Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Read, not run: `resolveCalls` keeps a list of what each bound name stands for. A `let` over a variable adds that variable. A lambda adds “unknown”, on purpose. The function of a call is found by its constant head, which an applied lambda doesn't have.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| L1 | What is recognised | A visible lambda applied to a local variable, or to a name that is already known to be one. Several binders with as many arguments are the same case, taken one at a time |
| L2 | What isn't | A lambda applied to anything computed; a function that happens to return its argument (`id n`); a lambda passed as an argument. Each keeps its message |
| L3 | The shape | First look at what Lean's elaborator leaves of the pipe, and pin that. The rule is about this shape and not the notation |
| L4 | Binders | The indices are shifted by a tested function. A name is resolved by its binder and not its printed form |
| L5 | The redex | Only the structural argument is replaced. The redex stays, since reducing it would copy a choice (D27) |
| L6 | One function, two readers | Planner and extractor share `resolveCalls`, so a wrong rewrite would be wrong in both alike. The tests therefore compare with a program written out by hand and with its results, and don't go through the shared function |

## Tests

| Id | Test |
| --- | --- |
| T1 | `n \|> fun k => f k` and the program with `n` written: the same graph, keys and results, and the same number of runs of a choice in the argument that isn't structural |
| T2 | An inner binder with the outer one's name; a binder between the lambda and the call; `let` inside lambda and lambda inside `let`; two binders, the second one structural |
| T3 | A second use of `k`, not structural: it stays as written |
| T4 | Refused, with today's words: `(coin) \|> fun k => f k`, `(id n) \|> fun k => f k`, `(n.succ) \|> fun k => f k` |
| T5 | A mutant that shifts one index wrongly is caught by T2 |

## Acceptance criteria

1. No program of the tree changes its generated code, by the scan of step A11.

## Out of scope

Unfolding any constant; functions as values.

## What to report back

`doc/reports/REPORT-A12.md`, short, and `doc/trace/A12.md`.
