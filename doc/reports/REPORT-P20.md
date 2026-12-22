# Report: step P20 (the source of a lifted binder)

22 December 2026 · brief: `doc/TASK-P20.md` · design: `doc/DESIGN.md` Q24 · code: `Cleap/Meta/Ext.lean` (origins, `binderOriginExt`), `Cleap/Meta/CaseTree.lean` (tags, `newLocal`, `originRecords`), `Cleap/Meta/Lift.lean` (rows, `liftGroup`), `Cleap/Meta/MonoTac.lean` (`BinderRef.origin`, `BinderNote`), `Cleap/Meta/Reason.lean` (`attemptTyped`); small edits in `Atomic.lean`, `Plan.lean`, `Keys.lean`, `Evidence.lean` (§5) · tests: `Cleap/Bridge/P20Tests.lean` · trace: `doc/trace/P20.md`

**All three parts are delivered.** A reason that is about a binder now starts with the source binder and keeps the coordinate beside it. For `P17Tests.rf` it says "the parameter `f` of `Cleap.Bridge.P17Tests.rf` (local 6 introduced in phase 0 of case succ)". Before, it gave the coordinate alone. No generated statement, record or pin of the existing tree changed.

## 1. How it works

**The record.** `binderOriginExt` maps each lifted declaration (`f.L`, `f.G`) to one origin per parameter. An origin is either a source binder or a generated role with an ordinal. A source binder is the owning definition, the binder's position in its value (`Lean.SubExpr.Pos`) and its spelling. `SourceBinder.same` compares the definition and the position, never the spelling (R4).

**Where origins come from.** Before lifting, the lifter tags the name of every `fun` and `let` in the source value with its position. Every local of the lifter is created by `newLocal`, which takes the tag off and records it. A local with no tag gets the role its creation site passes. The role is an argument of `newLocal`, so a new site can't forget it. Tags never reach a generated declaration.

**Merged binders.** Reducing a `match` substitutes locals for binders. Each such merge is recorded before the reduction. A local the lifter made up takes the source binder merged into it when there is exactly one. With several it is ambiguous, and every candidate is kept.

**Presentation.** When a walk fails at a local, its coordinate is looked up in the statement under proof: the origin is that of the lifted parameter the binder is passed as. The result travels as data under the reason's tag, and `attemptTyped` prints it. Nothing is looked up while proofs succeed.

**The pilot (R6).** When the keys walk goes under a binder, it keeps the goal as the lemma left it, before beta reduction. After a failure, the lambda applied to the walk's local is read from that goal and looked up in the recorded lambdas of the lifted body.

## 2. Criteria and tests

| Item | Status | Evidence |
| --- | --- | --- |
| P20.1, R1, R2 | Done | every parameter of the tree's 1131 lifted declarations has an origin (§4); `P20Tests` T5 checks this for the declarations it imports |
| P20.2, R5 | Done | §3, second table; `P20Tests` T3 |
| P20.3, R6 | Done as a pilot | `P20Tests` T4; §6 |
| R3, T2 | Done | §3 |
| R4, T1 | Done | renaming, shadowing, two parameters of one name, continuations before a parameter; also a type parameter with its instance, and a mutual group |
| T3 | Done | `t3a`, `t3b`, `t3c`, `t3r`, `t3w`, `rf`; the renamed `t3r` shows `g`, with the classification step P19 tests |
| T4 | Done | `dup` (a lambda used twice), `dis` (a lambda discarded), `mix` (two source binders merged into one: ambiguous) |
| T5 | Done | the command touched is `@[logic]`: an injected failure leaves no origin and the retry records them; its registration fixtures (step E5) are unchanged |
| Acceptance 1 | Done | no existing pin moved; new pins only for `P20Tests` |

## 3. Erasing the origins, and the comparison with `main`

Three trees were built from scratch: `main` at 632a8b3, this step, and this step with `cleap.test.eraseOrigins` on by default. From each, one environment (`Cleap.Bridge.AuditAll`) was dumped to 70,343 lines:

- the type (binder names included) and the value's hash of every constant outside `Cleap.Meta`;
- the type and value of every generated declaration, binder names included;
- every generated proof;
- every attempt and classification of the five connections, without the shown text.

**With and without origins, the two dumps are the same file.** Against `main`, 2 lines of 70,343 differ. Both are types of equation lemmas that Lean itself derived for a hand-written function (`Cleap.Bridge.AbsRules.rootCert?.eq_9` and `eq_10`). Read out binder by binder, only the numbers inside Lean's internal name for one hypothesis differ (`heq…_hyg.56`, now `_hyg.50`). The lifter doesn't make these lemmas, and I didn't trace why Lean numbered them differently.

What the reasons about a binder now show, over every failed attempt in that environment:

| Coordinate | Source parameter | Source binder inside a body | Generated role | No origin |
| --- | --- | --- | --- | --- |
| a binder of the statement | 11 | 0 | 2 | 0 |
| a local of a proof script | 4 | 0 | 71 | 0 |
| a local of the walk | 0 | 1 | 0 | 0 |

The 71 are match-site units whose proof fails at a continuation, for example "generated continuation 0 of `f`".

## 4. Cost (R7)

| | `main` | this step |
| --- | --- | --- |
| Whole build from scratch, 4 cores (one run each) | 11 min 13 s | 11 min 36 s |
| CPU time | 34 min 2 s | 35 min 7 s |
| Compiled data (`.olean`) outside `Cleap/Meta` | 583,842,016 bytes | 584,166,600 bytes (+0.06%) |

The 23 s (3%) are one run against one run, so part of it may be noise. The extension has entries in 162 modules: 1131 declarations, 3279 parameters (658 source binders, the rest generated; none ambiguous or missing) and 212 lambdas (134 of them source binders). It is a `MapDeclarationExtension`: importing it does no work, and a lookup is a binary search in the declaring module.

## 5. Deviations and choices

1. **Files outside the brief's list.** `Plan.lean`: its two `newLocal` calls pass a role. `Evidence.lean`: one line in `addTheorem` says which statement is under proof. `Keys.lean`: its two throw sites attach the note. `Atomic.lean`: the test option is declared there, as check E9 W5 requires.
2. **More roles than the brief's four.** The lifter also makes a recursion knot, a suspended sibling call, a matched value, a constructor field, an eta parameter and a type parameter's instance. Calling them "captured value" would have been false.
3. **The path alone doesn't say "parameter".** `SubExpr.Pos` gives a function's body and an application's argument the same step, so `SourceBinder.param?` records the parameter's index at creation.
4. **A copied binder has a known origin.** R6 lists "copied" among the cases with a missing or ambiguous origin, and R2 lets several lifted binders point to one source binder. When reduction copies a lambda, each copy still comes from exactly one source binder, so the reason names it. It doesn't say which copy.
5. **A refused lift runs again without tags**, so its message shows the user's names. The second run decides. This costs time only when a lift is refused.
6. **A walk's local without an origin says "of no recorded origin"** (R6). Any other binder without one shows the coordinate alone (R5).

## 6. Is the pilot worth widening?

**Not now.** Over the whole tree, one failure is at a local of the keys walk, and it is step P19's fixture `t3w`. The other four connections have none. Widening is one flag (`introsCarried`'s `note`), so it can wait for a program that needs it.

## 7. Rebuild set

`scripts/rebuild-sets.py --touch` on the changed library files: 426 of 619 modules. Per file: `Atomic` 426, `Ext` 424, `MonoTac` 409, `Reason` 408, `CaseTree` 388, `Plan` 387, `Lift` 386.

## 8. Proposals for the design

1. **Q24:** record that a reason names the source binder, with the lifted coordinate as its identity.
2. **Name a continuation's alternative.** The most frequent case is "generated continuation 0 of `f`" (71 of 89). The lifter knows which alternative of which `match` it is, so a later step could show it.
