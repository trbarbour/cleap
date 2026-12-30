# Report: step REP179 (choose the recursive input inside the world)

30 December 2026 · Claude for Timothy Barbour · Brief REP179 of the work packages after #1440 (`TASK-LEAN-AFTER-1440.md`, #1508) · Base `9af8c3685439b64c221a5cb0a1358998bd9e1d58` (`main` with #1504), which has [REP168](REPORT-REP168.md) (#1470) · Lean 4.36.0 · New module `Cleap/Bridge/REP179Chosen.lean` · Tests `Cleap/Tests/REP179Client.lean` · Trace [REP179](../trace/REP179.md)

## 1. Answer

**One search can choose the number and count for the whole list, and its count is the sum over the list.** That is proved for every recursive text of step REP157, every finite list of numbers and all arguments (`pick_setting`, `counts_add`).

* **The world is one unknown with a constructor for each position of the list. The fields of a constructor are the draws that its number makes.** So a path with fewer draws has fewer fields, and nothing is padded. The counting steps already allow such types, so no new counting is needed.
* **Repeated choices are counted, and told apart from distinct valuations.** A number that stands twice in the list is counted twice (`total_repeated`). If no number is repeated, no two assignments have the same number and draws (`tag_inj`).
* **Naive padding overcounts.** With k draws too many every answer is counted 2^k times (`padded_count`). For `gate` on 0 to 3 that gives 15 solutions instead of 4.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The program

`pick ds` opens the unknown and goes on with REP168's program for the number at the chosen position. Each draw is a field of the constructor there. **At every fuel it means for a position and its draws what REP168's program means for that number** (`pick_same`). Everything else follows from this: values, failures (`pick_fails`) and cuts.

**No generated program has this form.** The generator gives each draw a place of its own and no type that depends on the number. What carries over is the meaning: for `gate`, REP168's program with an unknown number gives the same tally at fuel 4 (`counts_unknown`), and step REP168 showed that the generated query agrees with that program.

## 3. The tests

The calls are those of step REP168. One search at fuel 1:

| Call | List | Draws of each number | Assignments | `true` | `false` | Failing |
| --- | --- | --- | --- | --- | --- | --- |
| `gate` | 0 | 0 | 1 | 1 | 0 | 0 |
| `gate` | 0, 1, 2, 3 | 0, 1, 2, 3 | 15 | 4 | 0 | 11 |
| `step` | 0, 1, 2 | 1, 3, 5 | 42 | 25 | 17 | 0 |
| `two` | 0, 1, 2 | 1, 2, 4 | 22 | 3 | 3 | 16 |
| `gate` | empty | | 0 | 0 | 0 | 0 |

Plain functions of the draws give the same sums for `gate` and `step` (`counts_plain`).

**Budget** (`budgets`), for `step` on 0, 1, 2 at fuel 1:

| Budget | `true` | `false` |
| --- | --- | --- |
| 0 | 0 to 42 | 0 to 42 |
| 20 | 11 to 37 | 5 to 31 |
| 40 | 23 to 25 | 17 to 19 |
| 60 | 25 | 17 |

**Cut and failure** (`cuts`), for `gate` on 2 and 0. At fuel 0 the number 0 has its value, since it draws nothing, and the 4 assignments for 2 are cut. At fuel 1 one of them is `true` and 3 fail. From fuel 1 on no search reports a cut, for any text and list (`pick_cut_free`).

**Repeated numbers** (`repeated`, `tags`). `gate` on 1, 1, 2 has 3 solutions, and 2 without the repetition. The 3 have 2 different tags. A tag is the number with its draws.

**An outside value** (`outside`). For the number 4 the text gives `true` when all four draws are `true`. The program for the list 0 to 3 fails there at every fuel, because no constructor stands for 4. The count is 4, and with 4 in the list it is 5. So a count says nothing about other numbers, and that failure isn't one of the text.

## 4. Padding

The naive world has the choice of the number as one unknown, and beside it every draw that any number of the list makes (`overcounts`). The search reports no cut and no error.

| Call | List | Right | Padded |
| --- | --- | --- | --- |
| `gate` | 0 to 3 | 4, 0 | **15, 0** |
| `step` | 0 to 2 | 25, 17 | **52, 44** |
| `two` | 0 to 2 | 3, 3 | **104, 104** |
| `shared` | 0 to 2 | 3, 1 | **12, 4** |

Each count is the sum of the right ones, each times 2^k for the k draws that its number doesn't make. **In `shared` every number makes one draw, but at a place of its own.** So equal lengths don't help if the places differ.

The padded count can't be repaired by one division, since k depends on the number.

## 5. What is not claimed

* The numbers come from a given finite list. An unknown number without a list has no such world (REP168, `no_world`).
* Failures are found by going through all assignments, as in step REP168.
* Nothing is said of speed. The world grows with the list, and one search shares its budget between the numbers.
* **First unmet obligation:** the same for a generated program with an unknown number, whose search opens the number step by step and whose draws have places of their own. The proof would have to turn a path of that search into a position and its fields.

I propose no change to the library.

## 6. Checks and reproduction

On the base above, all with success: `lake build --wfail` (3,926 jobs), `lake build --no-build --wfail`, `lake test` (rule R9 checked 113,573 declarations), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP179Client
```

Both modules are registered as examples, by their own entry files. No library module, command, setting or CI file changed.
