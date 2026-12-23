# Task brief: step V25 (who may lift the refusal G3)

23 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-I13-I14-I15-V24-P23-A9-G14-M8.md` (section 3), `doc/reports/REPORT-V24.md`, and `doc/DESIGN.md` Q25

**Near the root:** yes: `Cleap/Meta/PairTarget.lean`. One pull request. **After stage A of step I17,** and before any program gains from the exception.

## Goal and scope

The refusal G3 asks whether two recursive calls of a level could be given one identity. Step V24 lets a checker lift it for one class. The checker is a function that a module puts into a mutable cell when it is loaded, and it answers by returning nothing. So what is refused depends on what was loaded and on who wrote to the cell last, and whoever writes there decides.

- **V25.1** The policy is an argument.
- **V25.2** The checker comes from the environment that is being checked.
- **V25.3** The answer is evidence, and the caller checks it.

You may edit `PairTarget.lean`, `V24Checker.lean`, `V24Exception.lean`, `V24Decide.lean`, `V24Evidence.lean`, `V20G3Class.lean`, the callers in `V18Tests`, and new `Cleap/Bridge/V25*.lean`.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Read at `7af40ee`. `g3CheckerHook` is an `IO.Ref`. `withoutG3Exception` saves it, clears it, and restores it at the end. Two overlapping uses can end with the cell empty, or run the second with the checker that it wanted to be without: the first saves the checker and clears; the second saves the empty cell; the first restores the checker while the second runs; the second restores the empty cell. **Not observed,** and no test of one run after another can exclude it.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| H1 | The policy | A value of a small type, `ordinary` or `withException`, given to the one validator. The comparisons of steps V18, V20 and V22 say `ordinary`. There is no global state to save, and `withoutG3Exception` goes. |
| H2 | Which checker | One entry point, by a fixed name written beside the validator. It is looked up in the current environment once for each validation, and its type is checked. If the name isn’t there, the ordinary refusal stands, in the ordinary words. |
| H3 | Rejected | An extension where modules register a checker: any import could then give itself the authority. A second cell with a lock: it keeps the dependency on history. |
| H4 | The answer | Not the absence of an objection. The checker returns the name of a registered theorem, or why not. The validator checks that the theorem is generated and registered for this unit, that its type is the obligation for this unit’s term and table, and its axioms. The checker proposes, the validator decides. |
| H5 | Layers | The validator is below the obligation’s definition. Either it is given the obligation as an expression by a function of the same entry point, and the comparison is made there with the unit’s own term, or the trusted step moves up into one file that production calls. Choose after trying, and say in one paragraph what is trusted. |
| H6 | The literal sites | Checked in either case, as now. |
| H7 | Cost | One look-up for a validation, none for a program that isn’t refused. |

## Tests

| Id | Test |
| --- | --- |
| T1 | A client with the checker’s module imported before the unit, after it, and not at all: granted, granted, and today’s refusal word for word. |
| T2 | The environment put back to before the import: the refusal is back. |
| T3 | A checker that throws, one that runs out of heartbeats, one that returns another unit’s theorem, one that returns an unregistered theorem of the right type, and one that returns a theorem with an extra axiom. None lifts the refusal; each reason is its own. |
| T4 | Two validations with different policies, interleaved step by step: each gets its own answer. With the policy as an argument this should be plain from the types; the test records it. |
| T5 | The literal-site check refuses even when the evidence is good. |
| T6 | The four units of step V24 keep their exception, and no other unit gains one. |

## Acceptance criteria

1. No mutable cell takes part in the decision.
2. No program’s acceptance changes, except by T1’s third case, which is as it was.

## Out of scope

The rule for recursion over lists. It comes next and starts from a source judgement and a runtime model on partial lists, with fuel; `map` and `zipWith` are extensions of their own (Q25).

## What to report back

`doc/reports/REPORT-V25.md`, `doc/trace/V25.md`: the paragraph of H5, and what the rule for lists would need of this interface.
