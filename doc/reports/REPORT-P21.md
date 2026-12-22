# Report: step P21 (a match's continuation named by its alternative)

22 December 2026 · brief: `doc/TASK-P21.md` · design: `doc/DESIGN.md` Q24 · code: `Cleap/Meta/Ext.lean` (`SourceMatch`, `Pattern`, `Alternative`, `BinderOrigin.branch`), `Cleap/Meta/CaseTree.lean` (`registerMatch`, `enterAlt`), `Cleap/Meta/Plan.lean` (`branchOf`, `splitMatcher`), one call in `Cleap/Meta/Lift.lean` · tests: `Cleap/Bridge/P21Tests.lean` · trace: `doc/trace/P21.md`

**Both parts are delivered.** A reason about a match's continuation now names the branch the user wrote, with the coordinate beside it: "the branch `succ (succ w)` of the match in `f` (local 2 introduced in phase 2 of case succ)". All 94 such reasons in the tree name one alternative; before, none did. No generated statement and no classification changed.

## 1. How it works

**The alternatives.** Step P20 already tags each `fun` of the source with its position. Each alternative of an elaborated `match` starts with a `fun`, so its tag gives its position, and the match's position follows from it. The patterns are read off the type of Lean's matcher and take the variables' names from the source.

**The correspondence.** The lifter walks the compiled match and reduces it. When it removes the first `fun` of an alternative, that alternative has been entered. Each right-hand side so has the list of alternatives entered on the way to it. A continuation stands for the alternatives of its own match that its right-hand sides are under. No term changes: only binder names are read.

**The record.** `BinderOrigin.branch` holds the match (definition and position), the alternatives (number and pattern), the constructors that lead to the continuation in the generated matcher, and its ordinal. The number and the position are compared; spellings aren't.

## 2. Criteria and tests

| Item | Status | Evidence |
| --- | --- | --- |
| P21.1, R1 | Done | `P21Tests` T1 |
| R2 | Done | `P21Tests` T1 (`pairs`); §4 |
| P21.2, R3 | Done | `P21Tests` T1, T2; `P20Tests` T3 |
| R4, T3 | Done | §3; `P21Tests` T3 on four fixtures |
| R5 | Done | the documentation of the origins in `Ext.lean` states the two identities |
| R6 | Done | the pilot's tests (`P20Tests` T4) are unchanged |
| T1 | Done | two-way, three-way, nested, wildcard, and alternatives not told apart |
| T2 | Done | `way3` and `way3r`: same origins and causes; one text differs |
| T4 | Done | §4 |
| Acceptance 1 | Done | no existing pin moved; new pins only for `P21Tests` |

`P20Tests` had three expected texts that said "generated continuation"; they now give the branch. That is this step's purpose.

## 3. The comparison

Three trees were built: `main` at edd2eb9, this step, and this step with the origins erased (`cleap.test.eraseOrigins` on by default, without the two test modules that check origins). The dump is step P20's (types, values, proofs, and every attempt and classification without its shown text), over the same environment, without `P20Tests` and `P21Tests`: 78,325 lines.

**With and without origins, 1 line differs; against `main`, 1 line differs.** Both are among the two that step P20 reported: the types of `Cleap.Bridge.AbsRules.rootCert?.eq_9` and `eq_10`, equation lemmas that Lean derives for a hand-written function. Each has shown the same two hashes over the six builds of P20 and P21, in combinations that don't follow the change: `eq_10` has one value on `main` in P20 and the other on `main` now. P20 found that the two forms differ only in a number inside Lean's internal name for one hypothesis. So this looks like variation between builds and not an effect of either step; I haven't traced its cause in Lean. Everything the lifter generates is identical.

## 4. T4: what the reasons about a binder show

Every failed attempt in that environment:

| Coordinate | Source parameter | Source binder inside a body | One alternative | Several alternatives | Generated role |
| --- | --- | --- | --- | --- | --- |
| a binder of the statement | 11 | 0 | 0 | 0 | 2 |
| a local of a proof script | 4 | 0 | 94 | 0 | 0 |
| a local of the walk | 0 | 1 | 0 | 0 | 0 |

On `main`, the 94 say "generated continuation". Step P20 counted 71; the steps merged since then added the rest. The two generated roles left are recursion knots.

**The ambiguous cases.** Of the parameters recorded in the tree, 494 are continuations. 490 stand for one alternative, 16 of them sharing it with another continuation. 4 are ambiguous, all in test fixtures (`P20Tests.mix`, `P21Tests.pairs`). A continuation is ambiguous when the match inspects several values and the compiled match decides on them one at a time. For `match f x, f (f x) with | zero, zero | zero, succ b | succ a, _`, the generated matcher on the first value has one continuation under `zero`, which stands for the first two alternatives. The reason lists both. No failing reason in the tree is at one.

## 5. Deviations and choices

1. **Files outside the brief's list.** `Plan.lean` creates the continuations, so the record is made there. `P20Tests.lean` has three texts updated. `Reason.lean` and `MonoTac.lean`, which the brief lists, needed no change.
2. **An alternative with several continuations is named, not called ambiguous.** R2 lists alternatives that Lean split among the ambiguous ones. A wildcard `_` can have two continuations, and each stands for exactly one alternative, so calling it ambiguous would hide a known fact. The reason names the branch and adds the constructors that lead to it: "the branch `_` of the match in `f`, for `succ` then `zero`".
3. **A match's position** is that of the matcher applied up to its last alternative. A match applied to further arguments has the same position either way.
4. **A pattern is stored flat**, as its parts outermost first with each constructor's arity. A nested type would derive recursive functions that the audit's rule R2 rejects in `Ext.lean`.

## 6. A limit

A definition with several matches shows "the match in `f`" for each of them. The record tells them apart by position (`P21Tests` T1, `nested`), and the text doesn't.

## 7. Rebuild set

`scripts/rebuild-sets.py --touch` on the changed library files: 445 of 641 modules. Per file: `Ext` 445, `CaseTree` 411, `Plan` 410, `Lift` 409.

## 8. Proposals for the design

1. **Q24:** record that a continuation is named by its source match and alternative.
2. **Tell a definition's matches apart in the text**, for example by what each one inspects ("the match on `f x` in `g`"). It would be small, since the match's position is already recorded.
