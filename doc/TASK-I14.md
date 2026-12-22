# Task brief: step I14 (the import graph: the absence theory apart from the lifter, and a shorter longest chain)

22 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-I12-V23-P22-G13-M7-A8.md` (section 4), `doc/TASK-MODULES.md` (A1, G), and `doc/DESIGN.md` D29, L26

**Near the root:** yes: `Cleap/Std/Bool.lean`, `Cleap/Std/ProdCore.lean`. **I14.1 lands first, in a pull request of its own,** before V24, A9 and P23, which edit generators and gain from it at once.

## Goal and scope

A change to the lifter rebuilds 459 modules. Among them is the theory of absence and of graphs, which contains the slowest file of the tree (`AbsCases.lean`) and uses nothing from the lifter. It is rebuilt because a few files at the bottom import more than they use. This step removes those edges and then shortens the longest chain. It needs no Lean modules and no change of any checker.

Parts, in stop order:

- **I14.1** Cut the edges from the absence theory to the lifter, with a check that keeps them cut.
- **I14.2** Split `AbsCases.lean`.
- **I14.3** Test files that import test files.
- **I14.4** A1 of `doc/TASK-MODULES.md`: fixtures that rebuild because an inventory list was touched.

You may edit import lines anywhere, the files named below, `scripts/`, and new files that take parts of old ones. No statement, no proof beyond what a move needs, no message.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

**Tried on a copy of `822cc30`, the default targets built, all but `AuditEqual`.** Each edit is an import line:

| File | Change |
| --- | --- |
| `Cleap/Std/Bool.lean`, `Cleap/Std/ProdCore.lean` | `Cleap.Meta.Surface` becomes `Cleap.Meta.Connect`: they need the deriving handler, not the lifter |
| `Cleap/Bridge/BitType.lean` | the root `Cleap` becomes `Cleap.Meta.Connect` |
| `Cleap/Bridge/PairRoute.lean` | `PairLetF` becomes `PairCompleteF` and `Cleap.Source.Recursion` |
| `Cleap/Std/Add.lean`, `Cleap/Tests/Basic.lean`, `Cleap/Tests/P19Fixtures.lean` | gain `Cleap.Meta.Surface`, which they use |
| `Cleap/Bridge/PairGenRules.lean`, `ChoiceBind.lean` | gain `PairLetF`; `KicsLean.NegProjection` |
| `Cleap/Bridge/GraphGenPair.lean`, `FirstPage.lean` | gain `Cleap.Std.Prod` |
| `Cleap/Tests/E11RogueNumber.lean`, `E11ClientAB.lean`, `E11ClientBA.lean` | the pinned number of instances in scope falls by eleven |

**What it gives** (import graph; seconds are those of the build of 324, four modules at a time, a module that wasn't built there counted as one second):

| Edit of | Modules before | after | Seconds in all before | after | Longest chain before | after |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `Meta/Lift.lean` | 459 | 377 | 3399 | 2798 | 647 | 416 |
| `Meta/CaseTree.lean` | 461 | 379 | 3406 | 2805 | 654 | 423 |
| `Meta/Surface.lean` | 457 | 375 | 3375 | 2774 | 623 | 392 |
| `Bridge/Extract.lean`, `Meta/PairTarget.lean` | 317, 197 | the same | | | 608, 362 | the same |

So the chain falls by more than a third for the lifter and not at all for `Extract`, whose chain goes through the absence theory by right. That is what I14.2 is for.

**The surprise of the trial.** With the edges gone, about twenty client files stopped getting their evidence, and most said so only as "missing (the query has no generated goodness and typing)". The generator for pairs (`Cleap.Std.Prod`) had reached them through the root `Cleap`, by way of `BitType`. They compiled; the pinned messages caught it. A client's evidence may not depend on an import that nobody chose (E2 below).

**Not finished in the trial:** the audit executables, the inventory and coverage pins. `AuditAll` was built.

**Seen, not tried:** `A6Tests` imports `A5Tests`, that `A4Tests`, that `E9Tests`, that `R1Tests`. `E4Boundary` imports the whole audit's module and takes 56 seconds after it. Estimates by the integrator, from the same build: 751 seconds of longest chain in all, 631 if no part of `AbsCases` takes over 30 seconds, 690 without edges between test files, 570 with both.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| E1 | Which edges | Those of the table, and any other of the same kind. The aim: no import path from `AbsCases`, `ValRule`, `AbsRules`, `WitnessLaw`, `M5Fibre`, `Graph`, `NegTable` to `Cleap.Meta.Lift`. |
| E2 | A generator that registers evidence | The module that offers a public command imports the generators that its requests rely on. A client never has to know. Where a request finds no evidence **and the generator that would have made it isn't in scope**, the message names the generator's module, if that can be told without a list kept by hand. |
| E3 | The check | A check in `scripts/checks.d/` with a list of prohibitions, each with its reason: these modules may not reach that one. It prints the path. It reads the same graph as `rebuild-sets.py` does. Broken once on purpose. |
| E4 | The split of `AbsCases` | Along its headings: coefficient rows and refutations; divisibility; certificates and exclusions; the checker; proposers and the search; support two; the directed search and the inventory. A chain of parts gains less than parts side by side, so measure the parts before fixing them. |
| E5 | Names and namespaces | Unchanged by a move. A private name used across a new boundary becomes visible with a doc comment that says for whom. |
| E6 | Tests that import tests | What is shared moves to a file of fixtures, or the test states what it needs. A test never imports another for its order. |
| E7 | `E4Boundary` | Look why it needs the audit's module. If it is the verdict that it tests, leave it. |
| E8 | A1 | As in `doc/TASK-MODULES.md`: the operation on a policy apart from the project's whole policy, and a small policy for each fixture. The global check stays as complete as it is. |
| E9 | Pinned numbers of what is in scope | The three `E11` pins say how many instances were seen. They should say which ones are wrong, and not how many there are. |

## Tests

| Id | Test |
| --- | --- |
| T1 | E3's check passes; with one edge put back it fails and prints the path. |
| T2 | A comment added to `Lift.lean`: `lake build Cleap.Bridge.ValRule` builds nothing of the absence theory again. |
| T3 | The inventory, the coverage report and the audit's verdict are unchanged, apart from module names of what moved. |
| T4 | A1's omission tests, as `doc/TASK-MODULES.md` states them. |

## Acceptance criteria

1. E1's aim, and T1 to T3.
2. For one edit of `Lift.lean` and one of `Extract.lean`, before and after: modules built, the longest chain, on the same class of runner and with the store in the same state.
3. No message, no statement and no verdict changes, except E9's.

## Out of scope

Lean modules (step I15). Splitting generators (G), until these figures are known. A2.

## What to report back

`doc/reports/REPORT-I14.md`, `doc/trace/I14.md`: the graph's figures before and after, and which edge is the most expensive one left.
