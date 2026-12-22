# Report: step P22 (a returned function's call, and a match's scrutinee)

22 December 2026 · brief: `doc/TASK-P22.md` · design: `doc/DESIGN.md` Q24, Q25 · code: `Cleap/Meta/CaseTree.lean` (`CallOcc`, `FnBaseRec`), `Cleap/Meta/Lift.lean` (`placeCalls`, `matchTextsOf`), `Cleap/Meta/PairTarget.lean` (`returnedBase`, `callFault`), `Cleap/Meta/Ext.lean` (`MatchText`), one field in `Cleap/Meta/Plan.lean` · tests: `Cleap/Bridge/P22Tests.lean` · trace: `doc/trace/P22.md`

**Both parts are delivered.**

- **The lifter records which call returned a function.** The validator compares it, and refuses a body in which the results of two calls of one function are exchanged. Before this step it accepted that body.
- **A reason says which match it is about**: "the branch `succ q` of the second match on `f x` in `same`".

No generated declaration changed, no existing pin moved, and no program is refused now that was accepted before.

## 1. How it works

**The call's place.** The brief asks for the call's structural place in the body, by step V22's scheme. The lifter writes syntax, so it doesn't know where a call ends up in the elaborated body. It therefore writes a mark around each call that returns a function. If the record names a marked call, the command is elaborated once with the marks, their places are read, and that elaboration is undone. The declarations that stay are elaborated from the same syntax without marks. This happens only for the few groups that apply a returned function.

**An argument that comes back.** The lifter notes when a unit returns one of its parameters, and at a call of that unit it records the argument's own origin, with no call named (R3). The validator finds the same fact from the callee's definition and never from the record. An argument written in the call itself (a lambda, an under-applied call) has no other name, so there the call identifies it.

**The match.** Before lifting, the definition's matches are listed in the source's order with the text of what each inspects. The number is shown only where several matches have the same text. A text over 60 characters is cut.

## 2. Criteria and tests

| Item | Status | Evidence |
| --- | --- | --- |
| R1 | Done | `P22Tests` T2: another call added later in the body moves no place |
| R2, T1 | Done | `P22Tests` T1, below |
| R3, T2 | Done | `P22Tests` T2 |
| R4, T5 | Done | §4 |
| R5, T3 | Done | `P22Tests` T3; `P20Tests`, `P21Tests`, `A6Tests` and `A7Tests` show the new text |
| R6, T4 | Done | `P22Tests` T4 |
| R7 | Can't arise | §5 |
| R8 | Done | §3 |
| Acceptance 1 | Done | no existing pin moved; new pins only for `P22Tests` |
| Acceptance 2 | None | the verdict of every recorded unit is unchanged (the `records` pins) |

**T1.** `P22Tests.exchanged` is the body of `two` with the results of its two calls of `keep` exchanged where they are used. By callee the validator accepts it against `two`'s record, as it did before. By call it refuses, and names both functions. The body is written by hand: no lifted program in the tree has the fault, so the comparison guards against a fault in the lifter.

## 3. The comparison

Step P20's dump was taken from three trees: `main` at c62ed17, this step, and this step with the calls and texts erased (`cleap.test.eraseOrigins` on by default). It holds types, values, proofs, and every attempt and classification without its shown text, apart from the test modules of P20 to P22.

| Compared | Lines | Different |
| --- | --- | --- |
| this step and `main` | 89,776 | 1 (`rootCert?.eq_9`) |
| this step and this step erased | 89,776 | 1 (`rootCert?.eq_10`) |

The two lines are the types of equations that Lean derives for a hand-written definition (`Cleap.Bridge.AbsRules.rootCert?`). Lean numbers a hidden name in them differently from one build to the next, as reports P20 and P21 found. Nothing that the lifter or a connection generates differs. For the erased tree, the messages quoted in `A6Tests` and `A7Tests` were dropped, because they show the text.

## 4. T5 and the counts

- **Returned functions.** In the whole tree, 33 bodies hand 69 sites to functions that calls returned. The record and `V22CallRead` both name all 69, and agree. After forwarding, 61 are a call's own function, 7 a lambda and 1 a parameter. No call is without a place. `#calls_agree` prints this and fails on a disagreement.
- **Reasons.** 174 failed attempts in the tree show a match's continuation, and all of them now show what the match inspects. In 27 the match also has a number, because its definition has another match with the same text. Before this step those 27 couldn't be told apart from another match of the definition by their text.
- **Continuations.** All 830 recorded continuations have a text, and 132 have a number. 22 of the 135 definitions have several matches.

## 5. Deviations and choices

1. **R7 can't arise.** A match's position is its place in the definition's elaborated value (P21). Two matches made by one macro are two subterms there, so they never share a position, and the reason tells them apart by number (`byMacro`). They would share a position only in the editor's file, which this step leaves out.
2. **R5's position** is the coordinate that a reason already shows, "(local 0 introduced in phase 2 of case succ)". The match's own position is a path in the elaborated value, which would tell a reader nothing, so it is recorded and not shown.
3. **The bridge's name for a returned function still has only the callee.** `Regions.FnBase` appears in the generated summaries and in the theorems of steps V20 to V22, and changing it would change generated statements. The call is compared beside it.
4. **Where V22 disagrees.** The validator is upstream of `V22CallRead` and can't call it. It has its own reading of the places, and refuses when the record differs from that. `V22CallRead` is compared with the record by `#calls_agree`, which is an error on a disagreement.
5. **A call without a place** is compared by callee only. That happens with the origins erased, or if the elaboration with marks fails. `#calls_agree` fails if there is one.
6. **Files outside the brief's list.** `Plan.lean` creates the continuations and passes the text on. Four test modules quote a reason and have the new text. `Reason.lean` needed no change. `zetaSupplies` moved from `PairTarget.lean` to `CaseTree.lean`, under the same name, so that the lifter and the readers number places alike.

## 6. Limits

- A unit that returns its parameter from inside a `match` is recorded by the call. Two such calls given one function then count as two. That is the safe side, and step V22's reading doesn't name such a function either.
- The scrutinee's text is Lean's printing of the elaborated term, so notation that unfolds during elaboration is shown unfolded.

## 7. Rebuild set

`scripts/rebuild-sets.py --touch` on the changed library files: 469 of 668 modules. Per file: `CaseTree` 435, `Lift` 433, `PairTarget` 183.

## 8. Proposals for the design

1. **Q24:** record that a reason names its match by what the match inspects and its number, and that both are only shown.
2. **Q25:** record that a returned function is identified by its call, or by its argument's origin when the callee returns that argument. `doc/TASK-V23.md` W11 can use this record: `Cleap.Meta.PairGen.callsOfRun` gives it for a unit.
