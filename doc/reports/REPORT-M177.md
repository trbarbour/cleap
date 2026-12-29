# Report: step M177 (explanations by cases from the tables' own evidence)

29 December 2026 · brief: `doc/TASK-LEAN-AFTER-1314.md`, M177 (PR 1379) · base: main 5a3df3da, Lean 4.36.0 · theory: `Cleap/Bridge/M177Tree.lean`, `M177Never.lean` · conversion: `M177Adapt.lean` · command: `M177Client.lean` · tests: `Cleap/Tests/M177Tests.lean` · measurement: `scripts/m177` · trace: `doc/trace/M177.md`

**The tables' evidence by cases can be turned into step M168's explanations, at any depth.** Step M168 had the proof for one split and evidence written by hand. Now the evidence comes from answers that the tables give today. 2,145 requests about 55 queries gave 1,046 answers with evidence. **282 of them became trees that the kernel accepts, and none says anything wrong**, compared with trying every case without Lean.

> `5x ≤ a ≤ 5x + 1`, asked for `a = 3`. The table says that guard 1 fails from `a = 3` and `x = 1` on. As a tree: if `a ≤ 2`, nothing from 3 up is a result. If `a ≥ 3` and `x ≤ 0`, guard 2 fails. If also `x ≥ 1` and `a ≤ 4`, guard 1 fails, and with `a ≥ 5` nothing from 3 down is a result. So **only 3** is excluded. 1 and 5 are results.

- **A side is excluded only if every leaf excludes it** (`joint_iff`, for any depth). The shown guards are enough, and equal guards keep their own places.
- **Evidence with rounded bounds can't become such a tree**, however deep (`no_tree`). `2a = 2b + 1` has no solution, but `a = b + 1/2` satisfies all that a tree could use. This isn't a limit of the conversion.
- No command, message, rule or default changes. Whether `#logic_neg_show` should say how much is excluded is Tim's to decide.

## 1. From a climb to a tree

The tables' evidence has no multipliers. It names the guards to share out, and its check climbs in between: it raises least numbers until a guard can't hold.

| The table's check | The tree |
| --- | --- |
| raises unknown `u` to `b`, since a guard needs it | a split at `b - 1`. Below it, that guard and the least numbers so far contradict each other |
| shares a guard out between `u` and `w` | a row of splits, one for each number of `u`, and in each `w` is raised |
| finds a guard that nothing can raise | a leaf with that guard |

**Splits that aren't needed go** (`Tree.prune`). If one branch never uses its own assumption, it holds for all numbers. That matters for what is said: the climb often raises the result to the requested value on its way, and before this step such a tree excluded only the value itself.

**The conversion isn't trusted.** It is a program, and the kernel computes the check of its tree on the query's own term, input and value (`explain_ok`, `explainAll_ok`).

## 2. What is proved

| Theorem | It says |
| --- | --- |
| `reached` | Numbers belong to a leaf, and keep to all that its branch assumes |
| `joint_iff` | Together the leaves exclude exactly the values that each of them excludes |
| `shorter_tree`, `original_tree`, `others_tree` | That much is excluded, with the shown guards alone, for the query, and with any other guards beside the shown ones |
| `rest_accepts` | The same check accepts what is left for the term with the shown guards |
| `between_only`, `only_sides` | Between two results it is always "only this value", and then two leaves exclude opposite sides |
| `nothing_tree`, `nothing_others` | A tree of the guards alone leaves no result at all |
| `no_tree` | If fractions satisfy the guards with all unknowns as large as one likes, no tree is accepted |

## 3. What the tables' evidence becomes

The requests are about every query with a table and one number as result in the clients of steps M6 to M11, M13, M15 and M38 and in `M177Client`, with the values 0 to 9 and with any result.

| Evidence | Answers | Converted | Says as much as is true | Says less |
| --- | --- | --- | --- | --- |
| `guardsTree`: the guards alone, by cases | 113 | 113 | 113 | 0 |
| `guardsClash`: the guards alone, one climb | 13 | 13 | 13 | 0 |
| `valueTree`: the guards and the value, by cases | 42 | 42 | 42 | 0 |
| `valueClash`: the same, one climb | 122 | 106 | 81 | 25 |
| `valueGuard`: a guard on the result | 19 | 8 | 8 | 0 |

- **How it was judged**: a program without Lean looks for results, once with all guards and once with the shown guards alone. For 249 of the 282 it covers every solution, because the guards bound every unknown. For the other 33 it tries the first few numbers of the unbounded ones, so there it could miss a result, and the kernel's proof is the only full evidence. It found no result in what a tree excludes.
- **25 trees say less than is true.** All are for `under`, whose guards allow nothing at all at these inputs. The table answers for the one value that was asked, so the tree does too. For the other 257 a result on the other side, or an exclusion of everything, shows that no tree could say more. The first version of the program stopped at 12 for every unknown and counted a 26th, for `twoWays`, which was wrong: 13 is a result there.
- The middle tree has 3 leaves. The largest has 35, and at most 10 assumptions are in one branch.
- After the first run the rule `valueGuard` was added and one reason was worded better. The numbers are from the second run, which asked everything again. The counts of the other forms stayed the same.

## 4. What isn't converted, and why

| Evidence | Answers | Why |
| --- | --- | --- |
| `fibreCover`, `outsideImage` | 325 | They go over the numbers that give the value. There is no climb to follow |
| `guardsCycle`, or a cycle below cases | 220 | A cycle may use bounds that are divided and rounded. No sum of rows does, and `no_tree` shows that it can't be repaired by more splits |
| `alternatives` | 126 | One piece of evidence for each side of a choice, and each side has its own guards |
| absence rules | 66 | They have no rows |
| `valueClash`, `valueGuard` | 27 | The result is `a + a`, or one more. The tables make rows only for a result that is an unknown, or one more or less |

**A cycle isn't always hopeless.** For `chase` the guards add up to a contradiction in one leaf (`chase_sum`). But the table's cycle doesn't give the multipliers, and for `parity` there are none.

## 5. The cases of the brief

| Case | Where |
| --- | --- |
| A gap between results | `gap` at 3: only 3 |
| A common excluded side | `least` at 1: every result up to 1 |
| Opposite directions | `gap`; `twoWays` at 4: only 4 |
| Positions through duplicates | `repeated`: guards 2, 3 and 6, where 4 is the same as 3 and 5 the same as 2 |
| A malformed branch | the last leaf of `gap`'s tree damaged in seven ways: all refused (`malformed`), also wrong splits and leaves with both rows of the value |
| Evidence with a wrong node | not converted (`nodes_wrong`) |
| No synthetic proof counted | the count has only answers of the tables. The damaged trees are in the tests, under their own headings |

## 6. Time

Reading the table's answer, the conversion and the kernel's check together, for every tenth converted request (29), five rounds, one process alone: **51 ms in the middle and 86 ms at most**, from the medians of the five rounds. The first round was the slowest for each of the 29, 331 ms at most. None of the 29 medians is above 100 ms. Nothing that exists today gets slower.

## 7. What isn't shown

- **First unmet obligation: that every certificate of the class is converted.** It was so for all in the count, but it isn't proved. Where it fails, nothing is said, since the tree is checked.
- Results that are sums, such as `a + b`, have no rows for a value in these tables. For them only "no result at all" is converted.
- The size of a tree can grow with the numbers, as the tables' evidence does: one split for each way to share a guard out.
- The words of `#logic_m177` are for the tests.

## 8. How to check it

`lake build Cleap.Tests.M177Tests Cleap.Bridge.M177Never` checks the proofs and computes the replies again. For the count: `lake build` in the project, then in `scripts/m177`, and `python3 scripts/m177/run.py ask DIR`, ten minutes with four processes. `python3 scripts/m177/run.py tables scripts/m177/runs.jsonl scripts/m177/times.jsonl` judges the recorded answers again in a second and prints `summary.txt`.
