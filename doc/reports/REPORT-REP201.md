# Report: step REP201 (counting paths of a program with two fuels)

31 December 2026 · Claude for Timothy Barbour · Brief REP201 of the work packages after #1570 (`TASK-LEAN-AFTER-1570.md`, #1635) · Base `760a398e65128c5bd86aa11e3c1992fbda7462f2` (`main` with #1643), which has [REP168](REPORT-REP168.md), [REP179](REPORT-REP179.md) and [REP190](REPORT-REP190.md) · Lean 4.36.0 · New module `Cleap/Bridge/REP201Paths.lean` · Test `Cleap/Tests/REP201Client.lean`, with the query in `REP201Queries.lean` · Trace [REP201](../trace/REP201.md)

## 1. Answer

**The paths of `callingDeep` can be counted, with an unknown number and an unknown bit.** The query is

```lean
@[logic] def anyDeep : Bool :=
  let n : N := free; let b : Bool := free; (match callingDeep n b with | true => true | false => false)
```

For the numbers 0 to 3 it has 4 solutions, 8 answers `false` and 18 failures, together all 30 assignments. One search finds them, and a theorem says that they are exact (`exact`). For every number, fuel and budget the answers and failures found are bounds (`between`, `failures`).

It uses step REP190's text `deepT`, written by hand, and nothing of REP200.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. How it works

**The fuels don't matter for the assignments.** `Text.plain` drops them from a text and gives one of step REP157, with the same labels and the same meaning. So the draws, tags and weights of steps REP168 to REP190 serve here unchanged.

**The fuels matter for the paths in one place**: an opened bit goes on with another fuel than its match, or is cut. So `Kept` has a rule for a match in which these branches are terms of their own, and it asks that the property holds for `cut`. `Kept.text` then holds for any two fuels.

**The counts need no fuel at all.** They hold for every term that `Reads` as the text: under each assignment it asks only for the number and the draws, and it says what the text means or is cut. `Ask.reads` shows this for the program at every fuel. A later text with more fuels needs only that one theorem again.

## 3. Cuts, failures and what waits

The assignments for 0 to 3, by fuel:

| Fuel | `true` | `false` | Failed | Cut |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 0 | 0 | 30 |
| 1 | 1 | 1 | 0 | 28 |
| 2 | 1 | 8 | 14 | 7 |
| 3 | 2 | 8 | 17 | 3 |
| 4 | 3 | 8 | 18 | 1 |
| 5 | 4 | 8 | 18 | 0 |

* **No path for `d` is cut from the fuel `found d` on** (`uncut`): 1, 3, 4 and 5 for the numbers 0 to 3. One unit less cuts a path for each of them (`sharp`).
* **A cut isn't a failure** (`cut_refused`). At fuel 1 the number 1 has 2 failures by its text and none found, and its 4 assignments are cut.
* With a small budget the rest waits, which is a column of its own (`budgets`).
* **The text with one fuel for all matches counts wrong** (`one_fuel_fails`): at fuel 2 it has a solution that the program has cut.

## 4. Positions and valuations

A list counts by position. For `[1, 1, 2]` the count is 3, as in `total`, and without the repetition 2. The path for the number 1 is found once and has two equal tags (`repeated`).

**The 4 and the 15** come back, from step REP190's query through the new theorems (`older`, `four_fifteen`). `anyDeep` has the same pair. Each solution counts once for its own number. If each path also gets the draws of the other numbers, the four paths count for 8, 4, 2 and 1.

## 5. Where the label condition enters

Step REP190 asks for `Spare`: the label of the call is above 0, and no argument is drawn at the label 0. **Only the second half is needed.** It is the same as `Free`: the place of the number is no draw (`free_iff`).

It enters where an assignment of the draws and the number are put together. The number must not replace the bit of a draw. Then the text means the same with the number there (`gives_with`), and a decision on a path belongs either to the number or to a draw (`sat_iff`). What a single path says of an assignment on it needs no such premise (`says_right`, `fails_right`).

* **`clash`** gives the number's own unknown as the bit. Its counts for 0 and 1 are 0 and 3, and those of the text 2 and 2, with nothing open (`clash_wrong`). `clash_step` shows that `gives_with` is what fails.
* **`low`** is called at the label 0. `Spare` forbids it, and its counts are right.

## 6. What is open

**First unmet obligation:** two unknown numbers in one call. The number has one place here, and the world of the draws depends on its value.

The numbers of the list have to be given. For all numbers together there is no finite count, since step REP168 showed that an unknown number has no world.

I propose no change to the library, and there is no decision for Tim.

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail` (4,262 jobs), `lake build --no-build --wfail`, `lake test` (rule R9 checked 119,917 declarations), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```sh
lake build Cleap.Tests.REP201Client      # under 10 s after its imports
```

The modules are registered as examples, by their own entry files. No library module, command, setting or CI file changed.
