# Task brief: step E2 (checked conditionals that test their condition first)

16 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-39-53.md` §1, and `doc/DESIGN.md` D35, D20, D31, Q19

## Goal and scope

PR 47 (parts E1.5 and E1.6 of `doc/TASK-E1.md`) added checked preconditions, written as Lean's `if h : p x then f x h else failed`. The feature stays. Two things about its meaning change before it merges (D35):

1. **Demand.** The conditional must test its condition first. PR 47 emits the strict call `rigidDec2` for the whole conditional, which makes every argument known before the test.
2. **Guard identity.** The written condition must be the callee's predicate applied to local variables. PR 47 compares the two up to definitional unfolding, which can drop a demand.

Both were checked by running PR 47 at `f132a64`:

```lean
@[logic] def zeroDivisor : N :=
  let a : N := free
  let b := zero
  if h : 0 < toNat b then divP a b h else failed
-- run zeroDivisor.L k = ([], false), with narrowingCut, for k = 0 … 4.
-- A condition-first reading never inspects `a`: exhaustive and empty at fuel 0.

def keep (b _ignored : N) : N := b

@[logic] def hiddenDemand : N :=
  let b := two
  if h : 0 < toNat (keep b failed) then predP b h else failed
-- accepted today; run (prog hiddenDemand.L) k = ([some 1], true).
-- In logic code `keep b failed` is a tier 2 call, strict in `failed`: no answer.
```

Parts, in stop order:

- **E2.0** Integrate: merge `main` into PR 47's branch. The one textual conflict is the end of `KicsLean.lean`: keep both `import KicsLean.Constrained` and `import KicsLean.Grounding`. Check that both test families and both module lists (`scripts/check-classical.sh`, the test root) stay active.
- **E2.1** Guard identity (K2).
- **E2.2** Condition-first demand (K1), with its laws and generated evidence.
- **E2.3** Tests and documents.

Work on PR 47's branch and update that PR. Two tasks run in parallel:
- `doc/TASK-C1b.md` edits `KicsLean/Constrained.lean`, `Solver.lean`, `Fair.lean` and their tests;
- `doc/TASK-S3.md` edits `Cleap/Source/`, `Cleap/Bridge/` and `Cleap/Meta/Capability.lean`.

You may edit `Cleap/Meta/Lift.lean`, the evidence walkers, `KicsLean/Rigid*.lean`, `KicsLean/Grounding.lean`, `Cleap/Tests/Precondition.lean`, `Cleap/Tests/Grounding.lean`, and the documents PR 47 already touches. Don't edit the files of the other two tasks.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above**: with E2.1 done and E2.2 not, restrict the accepted syntax as K3 says, so that the PR can still merge.

## Inputs

- **Design:** `doc/DESIGN.md`: Lifting existing definitions (tier 2 calls), Evidence, D20, D31, D35.
- **Review:** `doc/REVIEW-39-53.md` §1.
- **Code:** PR 47: `liftDite`, `liftRigid` and `preconditionOf` in `Cleap/Meta/Lift.lean`; `known`, `rigidDec`, `rigidDec2` in `KicsLean/Rigid.lean`; `doc/reports/REPORT-E1-tier2.md`.
- **Lean:** 4.25.0, core only. Every check of `doc/CHECKS.md` must pass on the integrated branch.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| K1 | Demand of `if h : p ys then f xs h else failed` | Make known the arguments in `ys`, in argument order, once. Decide `p` on each ground alternative. On failure, `fail`. On success, make the remaining arguments of `xs` known, then call `f`. Every argument is a let-bound local, so the decisions are shared with every other use. When `ys` is all of `xs`, this is `rigidDec`/`rigidDec2` as emitted today; prove that by `rfl` (it is T6f of PR 47). |
| K2 | Which conditions are accepted | The written condition must be, syntactically after instantiating metavariables and before any unfolding, the callee's predicate applied to local variables that are value arguments of the call. Compare with reducible transparency at most, for instance arguments only. Any other condition is refused with a message that names the offending subterm. `hiddenDemand` must be refused. |
| K3 | Fallback if K1 isn't finished | Accept the form only when the condition mentions every value argument of the call, where the strict call and the condition-first reading agree; refuse the rest with a message that says the form is not yet supported. |
| K4 | The direct call | `f xs proof` with a proof Lean accepts stays `rigidDec`/`rigidDec2`: strict in every argument (D20). A proof may exist for an unknown argument, such as a reflexive obligation; the placeholders' opacity only prevents assuming facts about a choice. Correct REPORT-E1-tier2's wording on this, and test one such call. |
| K5 | The decider | D31: the instance decided at run time is the one the source elaborated. Test a nondefault `Decidable` instance and pin the generated term, including the `embed` of the result. |
| K6 | The `else` branch | `failed` only. A general `else` waits for source rules for dependent conditionals (D34). |
| K7 | Evidence | A query using the form still gets `iterates` and `good` from the generator, by lemmas for the new shape in the walkers (`cleap_mono`, `cleap_good`), or reports the missing capability with its reason (D32). |

## Theorems

Without `sorry`; axioms at most `propext` and `Quot.sound`, pinned. For the new shape, whether it is a new combinator in `KicsLean/Rigid.lean` or inline `known` calls:

| Id | Statement | Requirement |
| --- | --- | --- |
| A1 | Adequacy on embedded arguments: the result is `embed (f …)` when the condition holds, and `fail` when it doesn't | Required |
| A2 | Monotonicity in fuel and arguments | Required |
| A3 | Goodness preserved | Required |
| A4, A5 | Soundness and completeness under a coherent valuation, with the fuel bound: only the arguments the condition mentions when it fails; all arguments when it holds | Required |
| A6 | Agreement with the strict call when the condition mentions every argument, by `rfl` | Required |
| A7 | Refinement of the strict call otherwise: every value of the strict form is a value of the condition-first form, and where the condition fails on a ground alternative the condition-first form is `fail` without inspecting the other arguments | Required |

## Tests

In `Cleap/Tests/Precondition.lean` and `Cleap/Tests/Grounding.lean`.

| Test | Check | Expected |
| --- | --- | --- |
| P1 | `zeroDivisor` at fuel 0, 1, 4 with adequate nodes | `([], true)`: exhaustive and empty, at every fuel |
| P2 | `hiddenDemand` | refused, message pinned |
| P3 | A shared successful control: an argument outside the condition is a choice also used elsewhere in the result | both uses see one decision; the answers are pinned |
| P4 | Condition on the second argument, which is a choice between zero and two; the first argument free | the zero branch fails without narrowing the first argument; the other branch enumerates numerators and keeps a narrowing cut |
| P5 | K4: a direct call with a proof about an unknown argument | accepted, strict in every argument |
| P6 | K5: a nondefault decider | the generated term uses that instance, pinned |
| P7 | Every test of PR 47 (T6a–T6g, and the grounding tests `failFirst`, `freeFirst`) | unchanged, or changed with the reason stated |
| P8 | `#logic_capabilities` for `zeroDivisor` and P3's query | `iterates` and `good` present, or the reason shown |

## Acceptance criteria

- [ ] PR 47 is mergeable, with every check of `doc/CHECKS.md` passing on the integrated branch.
- [ ] K2 is implemented; P2 passes.
- [ ] K1 is implemented with A1–A7, or K3's restriction is in place and the report says what remains.
- [ ] P1–P8 pass.
- [ ] `doc/reports/REPORT-E1-tier2.md` is updated: K8′ is replaced by D35's reading, and K4's wording is corrected. `doc/TRACE.md` gains section 22.

## Out of scope

- A general `else` branch, and dependent conditionals over other callees' results.
- Emitting the checked closed specialisation of D31.
- Anything in `KicsLean/Constrained.lean`, the solver, or the source layer.

## What to report back

Update `doc/reports/REPORT-E1-tier2.md` with: the status of each criterion and theorem; **design findings** against D35 and K1–K7, with evidence (this matters most); choices this brief didn't fix; and what a source rule for the dependent conditional would have to say, for the source slice that follows `doc/TASK-S3.md`. Don't edit `doc/DESIGN.md`; put proposed changes in the report.
