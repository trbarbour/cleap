# Task brief: step I20 (modules: `Printing` and `Core`, and what clients need of `Search`)

23 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/reports/REPORT-I18.md` (section 6), `doc/REVIEW-LEAN-THROUGH-373.md` (section 5), `doc/TASK-MODULES.md` and `doc/DESIGN.md` L25, L26

**Near the root:** all of it. Two landings, the second without a code change.

## Goal and scope

The interval closers are modules. The next destination is `Equality`: of its five definitions only one is unfolded by a file above it. Six files are on the way, and two of them, `Search` and `Meaning`, would today expose nearly every body. So this step converts the two at the bottom and finds out whether `Search` can have a header that hides something.

Parts, in stop order:

- **I20.1** `Printing` and `Core` become modules.
- **I20.2** For each of the 43 definitions of `Search` that a file above unfolds: what does the client need?

You may edit `KicsLean/Printing.lean`, `Core.lean`, import lines and attributes in their clients, `Cleap/Tests/I15Client.lean` and its neighbours, and new files. In I20.2 nothing of `Search` changes.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

From the table of step I18, made by `scripts/closures.lean`: `Printing` has 83 lines and nothing unfolded above it; `Core` has 340 lines and needs only `Printing`, with 6 of its 19 definitions unfolded above. The table reads names in `simp`, `rw` and `unfold`, so it is a guide. It doesn't see `decide` or `rfl`, which also need bodies. **Not run:** a conversion of either file.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| N1 | A body in the header | Only where a client computes with it, in a type or in the kernel, with the reason beside it. Where a client needs a fact, it gets a law |
| N2 | `N.L` and the other lifted types of `Core` | Data types: constructors and recursors are public by nature. That isn't counted as exposure |
| N3 | Proofs by `decide +kernel` in the tests | They run the program, so they need bodies. Count them apart from the library's own needs. A test that needs a body isn't a reason to expose it to every client; it may import all of the file |
| N4 | The table of I20.2 | One row for each definition: the clients that use it, and for each client one of *computes*, *needs this fact* (stated), or *incidental* (a tactic unfolds it, and another proof avoids that). Read and then tried: for ten rows of the kind *needs this fact*, the law is stated and one client proved with it, in a scratch copy; and for five of the kind *incidental*, the other proof |
| N5 | The verdict on `Search` | If more than half of the 43 are *computes*, `Search` stays as it is, and the report says whether a smaller interface of it lies on the road to `Equality`. If none does, the road ends here until a client asks for it: that is a good result of the step too |
| N6 | The three questions of step I18 | Can the client unfold it? Does the public file change when the body does? Must the client run it? Each has its test for `Core` |

## Tests

| Id | Test |
| --- | --- |
| T1 | A client outside the library that uses `Core` by its laws, and is refused a hidden body, with the message |
| T2 | Three edits of `Core`, each apart: of a private proof, of a private implementation, of a public law. Which files are built again after each, before and after the conversion |
| T3 | The behavioural tests, the audit and the axiom pins are unchanged |
| T4 | No reader of the audit loses a body: the subjects and their axioms are compared before and after, by name |

## Acceptance criteria

1. No statement and no axiom changes. Clean and incremental builds agree.
2. The report says how many bodies are exposed and for whom.

## Out of scope

`Search`, `Lifted`, `Order` and `Meaning` as modules; any claim about build times beyond T2.

## What to report back

`doc/reports/REPORT-I20.md`, with the table of I20.2 and a recommendation, and `doc/trace/I20.md`.
