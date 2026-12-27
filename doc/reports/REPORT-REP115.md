# Report: step REP115 (an unknown drawn in one branch)

27 December 2026 · Claude for Timothy Barbour · Brief [REP115](../TASK-LEAN-AFTER-1033.md) (PR 1147) · Base `b19ded70` (PR 1143), which has [REP97](REPORT-REP97.md) and [REP101](REPORT-REP101.md) · Lean 4.36.0 · New modules `Cleap/Bridge/REP115Local.lean`, `Cleap/Bridge/REP115Rules.lean` · Tests `Cleap/Tests/REP115Queries.lean`, `Cleap/Tests/REP115Client.lean` · Trace [REP115](../trace/REP115.md)

## 1. Answer

**A query that draws an unknown in one branch now has a typed world and exact counts**, although the generator gives that unknown another label than the text does. In `oneSide` the unknown `y` has the label 2 in the text and 3 in the generated program. The generator gives 2 to the equality in the other branch.

* **The bijection** (`place`) moves the label `k` of the text to the generator's.
* **The typed world moves with it** (`world_moved`), and so does everything the client reports (`count_moved`): numbers, flags and costs are equal, and the answers have moved names.
* **The premises of [REP96](REPORT-REP96.md)'s judgement hold** (`late_setting`), so all that builds on them applies too.
* **The client `countLate`** compares the caller's list of unknowns with the generator's world. A count that it accepts and calls exact is the text's (`countLate_exact`). From the text's node bound on it is exact (`countLate_enough`).

**The unused alternative counts.** The branch for `false` never draws `y`, and yet `y` is in the world. So the one answer there counts for both values of `y`, as in the text.

**The first gap in the agreement is one rule.** [REP76](REPORT-REP76.md)'s rule for a match gives the first labels to the branch for `true`. The generator gives them to the branch for `false`. For `oneSide` that proof stops at `y` (`first_gap`), and no other proof of the same agreement exists (`not_old`).

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. How far the theorems go

The brief asks to extend a private copy of REP101's fragment by a draw in one branch. No such copy was needed. REP115's theorems ask only that the generated program agrees with its text up to the generator's labels (REP101's `LateFollows`). They hold wherever the unknowns are drawn. In REP101's own fragment the world stays the same, and `countLate` is REP91's client (`late_common`, `countLate_common`).

The key is `labels_setting`: any source with fresh labels has the premises, in the world of its own draws. The order of the labels doesn't matter, as long as program and world have the same one.

**The agreement** is proved by rules in the generator's order (`LateSim`). Three of REP76's rules change:

* a match labels the branch for `false` first;
* a choice and an equality label their operands first, and then themselves.

The rules are proved. They are applied by hand, one for each construct of the query.

## 3. The tests

Exact counts of `true` and `false` at fuel 1, with budget 60. The text gives 4 and 2 for `oneSide`, 5 and 1 for `deeper`.

| Query | World | Raw client of REP69 | `countLate` |
| --- | --- | --- | --- |
| `oneSide` | the generator's: 0, 1, 3 | 4 and 2 | 4 and 2 |
| `oneSide` | the text's: 0, 1, 2 | **6 and 4, called exact** | refused: 3 is missing |
| `oneSide` | without `y`: 0, 1 | **3 and 2, called exact** | refused: 3 is missing |
| `oneSide` | another order: 0, 3, 1 | not run | refused: order |
| `deeper` | the generator's: 0, 1, 3 | not run | 5 and 1 |

* **The names can be told apart** (`traces`). The answers of the generated program and of the text differ in their maps. For `oneSide` one list is the other one, moved by the bijection.
* **Swapped labels** (`swapped`). The program with the text's labels is right in the text's world and wrong in the generator's.
* **The wrong world has no proof** (`no_wrong_setting`): REP96's premises are contradictory there.
* **All fuels** (`one_always`): 4 and 2 at every positive fuel, from 15 nodes on, by the theorem and without a run.
* **Fuel 0** (`judged`): REP96's judgement says `explored` with 0 and 0, so it doesn't call the cut count the text's.
* **`inside` of REP101** draws in both branches. REP101 moved its unknowns to the front by hand. Here it is counted as it stands: 6 and 2.

## 4. What is not claimed

* **No automatic agreement in the generator's order.** `agreement%` still refuses these queries, as it should.
* **The root only.** `place` moves names at the root.
* **REP76's constructs only.** There are no calls, and `source%` doesn't read a match on a `let` with a match inside.
* **Trusted:** Lean's kernel, `source%` as the reader of the queries, and the meaning of the text.
* **First unmet obligation:** a program that applies the rules of `LateSim`, as `agreement%` applies those of REP76. The rules it needs are here.

I propose no change to the library or the generator.

## 5. Checks and reproduction

On the base above, all with success: `lake build --wfail` (3,151 jobs), `lake build --no-build --wfail`, `lake test` (rule R9 checked 95,358 declarations), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `import-bounds.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP115Client
```

The four modules are registered as examples, by their own entry files. The generated queries have pins of their own under `Audit/pins`. No line in `CleapTests.lean`, and no library module, command, setting or CI file changed.
