# Report: step V29 (every arm of a unit, compared)

24 December 2026 · `doc/TASK-V29.md` · All three parts done. Started from main 68e2d394, which has no change to the validator or its writers since the reviewed base a851fdc.

Steps V27 and V28 let the validator compare the arm of a unit that makes calls, and the matcher that the calls are handed to. The level's other arms and the unit's fuel function still rested on the class's own checks. The validator now compares them too. With those checks switched off, one at a time and together, each of 37 altered units is refused by the comparison. The four units that had the exception to refusal G3 keep it, and no other gains it.

## 1. What each old check says, and what enforces it now

| Fact | Checked before by | Compared now by |
| --- | --- | --- |
| `nil`, `fail` and `cut` run nothing | `V21Read.checkArms` | The written arm for that constructor |
| A choice keeps its name and arities, and goes on with the level at the same supply, once for the alternative taken | `checkArms` | The same |
| A guard keeps its name and constraint, and its value goes on with the level once | `checkArms` | The same |
| A hole narrows, and goes on with the level below at the level's own supply | `checkArms` | The same |
| At no fuel the level is called once, with a cut below it | `V21Read.fuelFault` | The arm written for `Nat.zero` |
| At fuel `n + 1` the level is called once at `n + 1`, with the fuel function at `n` below it | `fuelFault` | The arm written for `Nat.succ` |
| Nothing is computed around the match, and it is on the right variable | `V21Exact.armOf`, for both | `functionArms`, and `G3Function.on` |

`cons` is compared as in step V27, with its condition on how often an operation uses its results.

## 2. What changed

- **The class writes the rest of the unit.** `V29Write.levelArms` and `fuelArms` make the arms from two names and from types. They don't look at a body, and they aren't made from the equations that the old checks use.
- **The validator asks for the unit by name.** `requiredFault?` wants the level `u.G` and the fuel function `u.L` of that very unit, whatever the writer offers, and refuses a function written twice. A statement that doesn't mention `u.L` is refused as well. The search for functions that a call is handed to (step V28) now covers the new arms.
- **A written function says which variable it matches on.** Before, the validator checked only that there was one match on some variable.
- **One rule of step V28 became finer.** A level hands its predicate to the level below, which is one of its variables. A variable that a function is given stands for what its caller handed over, and the caller is compared too. So handing on such a variable counts only if it carries a site, or something bound by a `let`.

No reduction was added. The comparison ignores what it did before: names of binders, metadata, and the mark that shows a `let` as `have`.

## 3. What is trusted

| | Before | After |
| --- | --- | --- |
| Lean's unfolding equation of a function, and the validator's reader of it (`functionArms`) | Yes | Yes, for more functions |
| The comparison (`functionFault?`, `armFault?`) | Yes | Yes |
| Completeness of the list of functions | The validator, for what a call is handed to | The validator, for the whole unit |
| The writers | Arm and matcher | Arm, matcher, other arms, fuel function. For the text alone |
| The dispatcher, and the names it derives for a unit | Yes | Yes |
| What the class's obligation says (`oblType`) | Yes | Yes |
| The obligation's proof | No: Lean's kernel and the register of generated proofs | The same |
| The class's checks of the other arms and the fuel function | **Yes** | **No.** They give better reasons |
| The class's reading of the source, and its check of the matcher | No, since steps V27 and V28 | No |

**Still with the class:** that the unit's functions have the class's types (`misfit?`, and the type of `u.L`). A wrong type makes the obligation fail to elaborate, but I haven't tested that apart from the class's check, so it stays on the list.

## 4. Why the old checks have nothing more

Altered units can't show this, so here is the argument. Each old check unfolds the function at one constructor and compares the arm with the right side of an equation, from `IsFilterG` or `IsFilterL`. It accepts an arm that is that right side as an expression, whatever types the arm's binders are written with (`V21Exact.sameRuns`).

1. `V29Tests` compares the written arms with those right sides, up to the types of binders: all eight are the same.
2. A unit that passes the comparison has the written arms.
3. The old check also wants one match on variables and nothing around it. `functionArms` wants that too, and that the match is on the written variable.

So passing the comparison entails passing both checks. The converse fails on the safe side:

- **`_` in place of `.cut`** is refused, though it runs what it should, as for the matcher in step V28.
- **Another spelling of a type or a number** in an arm is refused, where the old checks compare such parts up to definitional equality.

No unit of the tree is written in either way.

## 5. Tests

The test's own copy of the class's decision can leave out either check. No option of production does. The unaltered unit, and the same one with other binder names, pass in all four modes. For each altered unit the test asserts that the answer is the same with its check off and with both off, and that it is the comparison's. It also asserts, where the kernel takes the unit's evidence, that nothing but the validator's reading of its text refuses it.

| Family | Altered units | Result |
| --- | --- | --- |
| Other arms, values | 14: `nil`; failure and cut exchanged; a choice's name, arities and alternatives; a guard dropped, renamed, with another constraint or no value; four of a hole | Refused. The kernel rejects the evidence for each |
| Other arms, runs | 8: a call beside `nil`, failure, hole or cut; a choice's alternative, a guarded value or a hole's level below run twice; a call bound and never run | Refused. The kernel takes the evidence for each, so no value shows them |
| Fuel function | 14: another cut, fuel, input, supply or predicate; the call lost; nothing below, or another unit's function; the call or the level below twice; another unit's level | Refused. The kernel takes the evidence for the three that repeat a call and for another unit's level |
| Catch-all | 1 | Refused, and the class accepts it (section 4) |
| Small observation | One alternative changed from the third on | Agrees with `List.filter` on a choice of two, and is refused |
| Writer | The level or the fuel function left out; another unit's; a function or arm twice; a constructor left out, added or exchanged; the wrong variable; a statement about another unit's fuel function | Refused. Another unit's fuel function beside the right one is refused too |

All the pins of steps V24 to V28 stand, diagnostics included.

## 6. Choices

1. **The fuel function's arms take the types of their binders from the declared type of `u.L`.** The lifter and a hand-written unit spell the predicate's type differently. Only the declared type is read, as the writer of step V27 does.
2. **Three hand-made levels got a fuel function** (`V21Twin.twice`, `V23Tests.both` and `sameSite`), since a unit without one is refused now. The hand-made checkers in the older test modules write whole units.

## 7. Runs, choices and cost

"Runs" are the events of step V27's evaluator, at sites of a unit's supply. They aren't the choices that a source program demands (step C6), and they aren't a cost of compiled code. The lemma about them covers one step of the recursion. The comparison of the other arms says that a unit has the text whose steps the obligation speaks of; it doesn't extend the evaluator to them.

## 8. What is left

With this, no decision of the class about what a unit runs is trusted by itself. The writers and the statement of the obligation are. Before the exception is extended to another class, that class needs a writer for the whole unit, and the argument of section 4 for any check of its own that is to leave the list.

## 9. Checks

On Lean 4.36.0, at this step's sources: `lake build --wfail` (1,826 jobs), `lake exe audit` (which `lake test` runs), `lake exe coverage --repin` and `lake exe coverage`, `lake exe inventory --write` and `lake exe inventory`, `scripts/check-{forbidden,trace,guard-order,classical,owner-imports}.sh` and `scripts/import-bounds.py`. All passed. No theorem was added, so there is no new axiom profile. The checks' own self-tests are left to CI.
