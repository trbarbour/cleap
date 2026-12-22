# Task brief: step A9 (a recursion that calls itself one below a pattern of two successors: refused by name)

22 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-I12-V23-P22-G13-M7-A8.md` (section 3), `doc/reports/REPORT-A8.md` P1, and `doc/DESIGN.md` Q26

**Near the root:** yes: `Cleap/Meta/Lift.lean` or `CaseTree.lean`. One small pull request, **after I14.1**.

## Goal and scope

A user who writes Fibonacci today is told about termination, in names they never wrote. The lifter knows better: it has just read the pattern and the call.

Parts, in stop order:

- **A9.1** The refusal by name.
- **A9.2** The two counterexamples that keep the general forms closed, as tests.

You may edit the two modules above, `Reason.lean`, and new `Cleap/Bridge/A9*.lean`.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

**What a user sees now**, at `822cc30`, for `fib` with alternatives `zero`, `succ zero` and `succ (succ n) => add (fib n) (fib (succ n))`: "fail to show termination for `FibX.fib.G` … `Cannot use parameter #3: failed to eliminate recursive application G k✝ lvl✝ (Cleap.Supply.site 1 s✝) n_3`". With the call at `succ n` alone the message is the same.

**Which Fibonacci?** Run, with `coin` for the result at one and zero at zero, written out for input three:

| Program | Results |
| --- | --- |
| `add (add coin zero) coin`: each call evaluated by itself | 0, 1, 1, 2 |
| `let one := coin; add (add one zero) one`: adjacent results computed together | 0, 2 |

So a rolling pair is another program, and answers fewer. The same example answers P3 of REPORT-A8: two calls at one argument may not be made one, even where the step itself allocates nothing, since the base does.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| F1 | Where | Before the level is declared, so that Lean's message never appears for this shape. |
| F2 | What is recognised | A recursive call whose argument is, by origin, the inner variable of a double successor with fewer successors taken off than the pattern took. The argument may be written `succ n` or be a name for the whole of the inner pattern. |
| F3 | The message | The function, the call as written, the alternative it stands in, the argument that is supported there (`n`), and that the present translation has no justification for this shape. It doesn't say that the program doesn't terminate. |
| F4 | What else changes | Nothing. Every other refusal, and every accepted program, is as it was. A termination failure for another reason keeps Lean's message. |
| F5 | The general forms | Closed. Two calls at one argument may be made one only by a law: one bound result read twice equals two applications, in the environments that occur, with bases, callees and captured values included, and with support and fuel accounted for. A strict pair also changes demand: an unused failing component would fail. |

## Tests

| Id | Test |
| --- | --- |
| T1 | The call at `succ n` alone; beside a call at `n`; in a helper's argument; under a `let`; with a parameter before and after; in a `mutual` block, or a statement that it can't get there. |
| T2 | `half`, `parity` and the programs of `A8Tests` as before. |
| T3 | A recursion that really doesn't shrink, `f (succ (succ n))`: Lean's message, unchanged. |
| T4 | The two programs of the table with their answers, and a pair whose unused half fails, against the direct program. |

## Acceptance criteria

1. T1 to T4. No name with a generated part appears in the message.
2. The rebuild set and the time are in the report.

## Out of scope

Lifting `fib`. A duplication law.

## What to report back

`doc/reports/REPORT-A9.md`, `doc/trace/A9.md`: which syntactic criterion might discharge F5's law, and which programs of the tree would meet it.

## Appendix: as run

```lean
open Cleap Cleap.Std Cleap.Tests
@[logic] def coin : N := N.zero <|> N.succ N.zero
@[logic] def add : N → N → N
  | .zero, y => y
  | .succ x, y => N.succ (add x y)
-- fib 3 = fib 2 + fib 1, fib 2 = fib 1 + fib 0, with fib 0 = 0 and fib 1 = coin
@[logic] def calls3 : N := add (add coin N.zero) coin
@[logic] def pair3 : N := let one := coin; add (add one N.zero) one
#guard Cleap.Tests.answersAre (calls3.L 8 []) [n 0, n 1, n 1, n 2]
#guard Cleap.Tests.answersAre (pair3.L 8 []) [n 0, n 2]
```
