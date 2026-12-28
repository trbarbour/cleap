# Report: step M168 (what evidence with one case split excludes)

28 December 2026 · brief: `doc/TASK-LEAN-AFTER-1258.md`, M168 (PR 1314) · base: main be9e3a71, Lean 4.36.0 · theory: `Cleap/Bridge/M168Split.lean` · tests: `M168Tests.lean` · trace: `doc/trace/M168.md`

**A value between two results can now be explained, and the explanation says no more than that.** One sum always excludes everything on one side of a value as well (step M158). With one split each case has its own sum, and the two cases may exclude opposite sides.

> `w = 2a`, asked for `w = 1`. If `a ≤ 0`, nothing from 1 **up** is a result. If `a ≥ 1`, nothing from 1 **down** is. So **only 1** is excluded. 0 and 2 are results.

- **A side is excluded only if both cases exclude it** (`join_iff`: exactly what both exclude, no more and no less).
- **An excluded value never becomes "no result".** As soon as the query has any result, the value is shown (`value_kept`).
- **The shown guards are enough**, and the same check accepts the shorter evidence for the term with these guards alone.
- No command, message, rule or default changes.

## 1. The evidence

A private unknown is at most `k`, or at least `k + 1`. Each case has one multiplier for each row of the request, in step M158's order, and one more for the case's assumption. The check builds both assumptions from the same unknown and the same `k`. There is no way to write a split with one case.

| One case excludes | the other | together |
| --- | --- | --- |
| everything | everything | everything. The value isn't shown |
| everything | one side | that side |
| one side | the same side | that side |
| one side | the other side | **the requested value alone** |

A side means the requested value and all numbers below it, or all above it.

**The assumption isn't a guard**, so it isn't among the shown guards. It is part of the evidence, with its unknown and its `k`.

**If a case doesn't use its assumption, no split is needed.** Its sum then holds for all numbers and is step M158's evidence. `explain` returns that instead, which says more or the same with less.

## 2. What is proved

| Theorem | It says |
| --- | --- |
| `case_beyond` | What one case says of numbers that keep to its assumption |
| `shorter_split`, `others_split` | The table above holds on the term with the shown guards, and with any other guards beside them |
| `shorter_accepts` | The same check accepts the multipliers that are left there, with the same split |
| `between_only`, `between_uses` | For a value between two results the answer is always "only this value", and both cases use their assumption |
| `joint_every`, `value_kept` | The value is left out exactly where both cases exclude everything. So never while there is a result |
| `idle_below`, `idle_above` | A case without its assumption is evidence of step M158 |
| `split_settle` | Without rows that undo each other the evidence is still accepted, and each case takes one row of the value at most |
| `explain_ok`, `explain_all` | All this for what `explain` returns, after it has checked the original. Accepted evidence always gets an explanation |

## 3. The cases of the brief

| Case | Result |
| --- | --- |
| Opposite sides, 1 between 0 and 2 | only 1. No single list is accepted for it (`no_sum`) |
| An unused equation among the guards | not shown, and it leaves no places behind (`places`) |
| The value's equation unused in both cases, `2a = 3` | no result at all, and the value isn't shown (`nothing`) |
| It is unused in one case | that case excludes everything, the other one a side. Together the side (`side`), and 4 is still a result |
| A missing case: no list, zeros, or the other case's list | refused, with the name of the case and the sum it has (`missing`) |
| Equal guards, one in each case | both are shown, and each list has a place for the other's rows (`union`) |
| 0 and 2 with the evidence for 1; another `k`; an unknown that isn't there; a negative multiplier | refused (`refused`). A result is never excluded, by any split (`never`) |

## 4. The supported fragment

- One split at the top on a private unknown, with one sum in each case, for a request about one value.
- A result that is one private number, perhaps with a constant, as in steps M15 and M158.
- **Not covered:** a split inside a case, lines with divisions, and results that are sums of several unknowns.

## 5. What isn't shown

- **First unmet obligation:** a tree of any depth. The table of section 1 would be used at each split, and `case_beyond` would carry a list of assumptions instead of one.
- **Nothing produces this evidence here.** `#logic_neg_find` answers without splits, by dividing rows, and the tables' own trees have another form.
- What is shown is enough, not always smallest. Other evidence may exclude more: `only` is a statement about this evidence, unless there are results on both sides (`between_only`).

## 6. How to check it

`lake build Cleap.Bridge.M168Tests`. The kernel computes every answer in the tests. Nothing was measured.
