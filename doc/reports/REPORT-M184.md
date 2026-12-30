# Report: step M184 (how much a table's evidence excludes, said on request)

29 December 2026 · brief: `doc/TASK-LEAN-AFTER-1379.md`, M184 (PR 1440) · base: main 792233c3, Lean 4.36.0 · command: `Cleap/Bridge/M184Explain.lean` · tests: `Cleap/Tests/M184Tests.lean` · measurement: `scripts/m184` · trace: `doc/trace/M184.md`

**`#logic_neg_show` could say on request how much its evidence excludes.** A private copy, `#m184_show`, did it for all 282 answers that step M177 can convert, among 2,145 requests about 55 queries. **None says anything wrong**, compared with trying every case without Lean. The other 1,863 get one line with the reason.

- **Nothing changes without a request.** All 2,145 replies are those of `#logic_neg_show`, byte for byte. With a request the lines come after the same reply.
- **Shortening the evidence helps.** It takes 1,316 cases instead of 2,070, and for 17 answers it excludes more: a whole side, or everything, and not only the value.
- **An explanation takes 43 ms in the middle and 68 ms at most**, beside a reply of 115 ms.
- No command, message, rule or default changes. Whether the command gets this is Tim's to decide.

## 1. What it says

`5x ≤ a ≤ 5x + 1`, asked for `a = 3`, where 1 and 5 are results:

```
how much is excluded: 3 is no result. This evidence says nothing about any other number
by guards 1 and 2 alone:
  guard 1: 5·x ≤ a
  guard 2: a ≤ 5·x + 1
in 4 cases:
  if a ≤ 2: none is 3 or more
  if a ≥ 3 and x = 0: no result, by guard 2
  if 3 ≤ a ≤ 4 and x ≥ 1: no result, by guard 1
  if a ≥ 5 and x ≥ 1: none is 3 or less
checked by the kernel on the query itself
```

- **The first line is what every case shows** (step M177's `joint_iff`). If one case excludes only what is above, and another only what is below, it is "3 is no result" and no more.
- **The guards have their places in the source.** With a repeated guard one of them is named, at its own place (`repeated`).
- What a case assumes about an unknown is one condition: `3 ≤ a ≤ 4`. `range_iff` proves that it says the same as the splits.
- A query written by hand has no names, so its unknowns are numbered, as in the rest of the reply.
- Of more than eight cases the first eight are shown, and the number of the others.

## 2. No explanation, and why

| Answers | Evidence | Reason in the reply |
| ---: | --- | --- |
| 1,099 | none | the table has no evidence at this request |
| 325 | `fibreCover`, `outsideImage` | it goes over the numbers that give this one value |
| 220 | `guardsCycle`, and 11 of `guardsTree` | the guards contradict one another in a cycle, and that may take exact integer bound tightening, which adding up guards can't show |
| 126 | `alternatives` | it has a part for each alternative of a choice |
| 66 | `absence` | it is an absence rule, which has no guards to add up |
| 27 | `valueClash`, `valueGuard` | the result isn't one unknown, or one more or less |

- **Each kind of evidence has one reason**, the one of step M177's record.
- **Exact integer bound tightening** is what `2a = 2b + 1` needs: from `2b + 1 ≤ 2a` follows `b + 1 ≤ a` for whole numbers. Step M177's `no_tree` proves that no tree of splits shows it. Not every cycle needs it, so the reply says "may".
- **Where Lean's heartbeats or recursion depth run out**, the reply says only that. No side, guard or case is shown (`M184Tests`).

## 3. Full and shortened evidence

The full tree is the table's climb, step by step. The short one drops splits whose assumption isn't used, and shows only the guards that are left. The kernel accepted all 564 trees, the full one on the query's term and the short one on the term with the shown guards alone.

| Full | Short | Answers |
| --- | --- | ---: |
| everything | everything | 129 |
| this value and above | this value and above | 84 |
| this value and below | this value and below | 33 |
| only this value | only this value | 19 |
| **only this value** | **this value and below** | **15** |
| **this value and above** | **everything** | **2** |

- Cases: 5 in the middle and 111 at most for the full trees, 3 and 35 for the short ones. 72 of the 282 get shorter.
- **The guards are the same** in both for all 282. So shortening saves cases here and no guards.
- The longest explanation has 17 lines.

## 4. How it was judged

The rules were committed before the run (`PROTOCOL.md`), and none was changed after it. The numbers are from a second run: a review found that the guards of a query written by hand lost their unknowns' names, and that a limit could cost the finished reply. Both are repaired and tested, and every request was asked and timed again. The answers were the same, byte for byte. The first timing had 46 ms in the middle and 93 ms at most.

- **The text is read back.** `run.py` takes the printed lines and nothing else: what is excluded, the guards, and each case. It looks for results that should be excluded, without Lean. At 300 random choices of numbers for each explanation it also compares every printed guard with the one at that place in the source, and checks that the numbers keep to exactly one case.
- **For 33 answers the guards leave an unknown unbounded**, so not every case can be tried. There the program tries numbers up to 40, and the kernel checked the statement about the original term once more, by itself. It accepted all 33.
- **Can the judge fail?** It noticed all 571 wrong explanations that were made from the right ones: 132 with the other side, 38 with one side instead of the value alone, 119 with two guards exchanged, 282 with a changed number in a case.

## 5. Time

One process with nothing beside it, five rounds in turn, the median of each request, in ms: middle, 95% and slowest.

| Requests | | `#logic_neg_show`'s reply | On request, besides |
| --- | ---: | --- | --- |
| With an explanation | 35 | 115, 206, 210 | 43, 68, 68 |
| With a reason only | 20 | 127, 2,904, 2,904 | 4, 5, 5 |

No explanation takes more than 100 ms, and without a request nothing more is computed. The slowest replies are the table's own (`round3H`, 2.9 s).

## 6. What isn't shown

- **First unmet obligation: evidence for a choice.** Each alternative's part could be a tree of its own, but its places aren't those of the whole query. 126 answers need it.
- 25 explanations say less than is true, as in step M177: they are about `under`, where the guards allow nothing at all and the table answers for the one value.
- Whether readers like the cases isn't known. Nobody but the program has read them.

## 7. How to check it

`lake build Cleap.Tests.M184Tests` computes the replies again and stops if one changes. For the count: `lake build` in the project, then in `scripts/m184`, and `python3 scripts/m184/run.py ask DIR`, 18 minutes with four processes. `python3 scripts/m184/run.py tables scripts/m184/runs.jsonl scripts/m184/times.jsonl` judges the recorded texts again in ten seconds and prints `summary.txt`.
