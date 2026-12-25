# Report: step V33 (both repairs of the filter exception, in production)

24 December 2026 · [`REVIEW-LEAN-DURING-478.md`](../REVIEW-LEAN-DURING-478.md) section 1, on P1 and P2 of [`REPORT-V31.md`](REPORT-V31.md) section 6 · Tim approved the change on 24 December. Started from main b2224f3c.

**The three failures that step V31 found are closed.** Production refuses the matcher that runs an alternative twice. It takes no theorem about another unit as evidence. And a good unit keeps its exception, whatever of the declarations tried here the asking module adds. The four units admitted before are admitted, and no other level is.

## 1. What changed

| Before | Now | Where |
| --- | --- | --- |
| The matcher was compared with its class at the instance for lists found in scope | The instance is named: `List.L.instNonDet`, for the level and for the fuel function | `V21Read.checkMatcher` |
| The obligation was elaborated in the asking module | A template, elaborated once, with the unit's five names put in; its types are checked | `V33Statement.statement`, by `V24Decide.oblType` |
| Nothing compared the whole statement with the unit | The dispatcher does, for whatever a class states, with the term and the table handed over | `V33Statement.directFault?`, in `UnitClass.obligation` |
| The unit was written by elaborating the class's text in the asking module | The templates of step V31, with names put in | `V31Write.write`, in `V24Checker.filterClass` |

**No check was dropped.** `decideUnit` is as it was: the types, the arms, the matcher, the fuel function and the two readings. The class is closed as before.

**Why the statement is made from a template, and not only compared with one.** Comparing alone would close the wrong theorem and still refuse the honest one after a macro. Step V32 ([PR 512](https://github.com/trbarbour/cleap/pull/512)) proposed the same from its own evidence. The comparison stays as a postcondition: it would find a slip in a class's own statement.

`#logic_occurrences` states what it proves through the same function. So its theorem is the direct one too, whatever is in scope.

## 2. The acceptance cases

All by production's own path: the checker looked up in the environment, the dispatch on the unit, and `g3Exception`. A hand-written unit is entered in the lifter's record for this. The pins are in `Cleap/Bridge/V33Tests.lean`.

| Case | Answer | Before |
| --- | --- | --- |
| The four units | accepted | accepted |
| The four units after a later instance for lists; after a macro for a choice, for `n + 1` or for the obligation | accepted | refused |
| The four units after an instance for every type, or a coercion | accepted | not tried |
| Evidence made after each of these declarations | made, and accepted | not tried |
| **A matcher that runs a choice's alternative twice**, the lifter's own unit | refused, by the matcher's check | **accepted** |
| The later instance in the matcher's level alone; in its fuel function alone | refused; the second by the written arm | refused |
| **A theorem about `List.filter` under another unit's name**, with the macro in scope | refused, by its type | **accepted** |
| A theorem about an alias, an eta-expansion, or another unit's functions | refused, by its type | refused |
| No data; no theorem | refused | refused |
| A result in a box; two calls at one site; an arm or the level run twice | refused | refused |
| `Nat.succ n` for `n + 1`, written so | refused | refused |
| The same, by a macro that is in scope for the unit and the validator | **refused** | accepted |

**The last row is a cost, and no bad run.** The kernel takes the unchanged unit's evidence for that unit, and both run alike. The comparison is of texts. No unit in the tree is written so.

**Stale imports**: `scripts/v31/stale.sh` compiles a unit again without its evidence. Production accepts the unchanged unit and refuses each of the four changed ones.

## 3. The matcher's two comparisons

The instance matters for the level and not for the fuel function. For the level, the comparison with the instance found in scope takes the bad matcher and refuses the good one, and with the instance named it is the other way round. For the fuel function both comparisons pass in each test. Its class has the instance in the cut at fuel 0 alone, which runs nothing and is compared by conversion. A fuel function with the other instance there is refused all the same, by the written arm, which is compared as text. I named the instance in both, as the review asks.

## 4. The earlier experiments

Steps V30 and V31 asked the validator about texts elaborated in scope. Their results stand, so those texts are kept for them, outside production: `V33Before.oblType`, `V28Write` and `V29Write`. In `V31Tests` only the lines for production (`current`) changed. Each change is one of the failures closed, or the last row of the table above.

**An independent cross-check.** I ran the tests of step V32 (PR 512, at a273e10f) on these sources. Its inspector reads a statement's names and shares no code with this change. Production now agrees with it in every test that this change moves. The four good units and the honest theorem, which production had withheld beside a later instance or a macro, are accepted. The theorem about `List.filter`, which production had accepted, can no longer be stated as the unit's evidence. Those pins of PR 512 record production as it was, and have to change when the two meet.

## 5. Limits

- The declarations tried are instances, macros and a coercion. I tried no changed reducibility and no unification hint. The class's checks, `isDefEq` and the readers still run in the asking module's environment.
- The tests are finite. REPORT-V31 section 4 has what is proved about the written arms.
- Messages are printed with the notation in scope. Nothing is decided by them.
- Trusted by name: the templates, `statement`, `write`, the class's checks, the readers, and Lean's unfolding equations and conversion.

## 6. Texts

The comment above `G3Policy` (`PairTarget.lean`) and [`BOUNDARY-G3.md`](../BOUNDARY-G3.md) section 7 now say what the comparisons rest on. `DESIGN.md` is for its own round. **Proposed for Q25**, in place of the last sentence of the status of V28:

> *Status (V33):* what stays trusted is the templates of the obligation and of the unit's text, the two functions that put names into them, the class's checks of the types and of the instances, and the validator's readers. Agreement of two texts elaborated in one scope is no evidence for their meaning (steps V30 and V31), so neither is elaborated in the asking module.

## 7. Checks

On Lean 4.36.0, 24 December, at this step's sources on b2224f3c.

| Command | Outcome |
| --- | --- |
| `lake build --wfail` | passed, 1,942 jobs |
| `lake exe audit` (which `lake test` runs) | passed: 38,111 declarations, no violations |
| `lake exe coverage --repin`, `lake exe coverage` | passed: 613 pin files agree, none of them changed |
| `lake exe inventory --write`, `lake exe inventory` | passed: 866 modules, no excepted edge |
| `scripts/check-{forbidden,trace,guard-order,classical,owner-imports,source-deps,compat}.sh`, `scripts/import-bounds.py`, `scripts/value_readers.py` | passed |
| `bash scripts/v31/stale.sh` | the unchanged unit accepted; each of the four changed ones refused by production |

The self-tests of the checks are left to CI. No timing was measured.
