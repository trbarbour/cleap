# Report: step M158 (the guards behind multipliers for one value)

28 December 2026 · brief: `doc/TASK-LEAN-AFTER-1201.md`, M158 (PR 1258) · base: main c0e7d49f, Lean 4.36.0 · theory: `Cleap/Bridge/M158Value.lean` · tests: `M158Tests.lean` · trace: `doc/trace/M158.md`

**Evidence that excludes one requested value now shows its guards too, and it always says more than it was asked.** One sum never excludes a value alone. It excludes everything on one side of it as well, or every value.

> `2a ≤ 1`, asked for 1: guards 0 and 1 leave no result **from 1 on**.

- **The shown guards are enough.** The same rule accepts the multipliers that are left for the term with these guards alone.
- **The value's equation goes exactly where neither of its rows is needed.** Then there is no result at all. As soon as the query has any result, the value is always shown (`value_needed`).
- **A value between two results has no such evidence.** It takes a case split.
- No command, message, rule or default changes.

## 1. What is different from step M149

There a list has one multiplier for each guard. Here it has one for each row: an equation among the guards has two, and the requested value has the last two, "at most" and "at least". So a place in the list isn't a guard's
number. Each row is traced to its guard with step M122's origins, never by comparing guards.

**The two rows of an equation undo each other.** One is the other with all signs changed, so only the difference of the two multipliers counts. `settle` takes them out first. After that at most one row of the value is active:

| Active rows of the value | What is excluded |
| --- | --- |
| none, or both alike | every value. The value isn't shown |
| "at most" (more) | the requested value and all below it |
| "at least" (more) | the requested value and all above it |

The brief asked to keep the claim to one value where the equation is needed. The half-line is stronger, and proved.

## 2. What is proved

| Theorem | It says |
| --- | --- |
| `shorter_check` | The rule accepts the multipliers that are left, for the term with the shown guards alone: M15's rule, or the one for all values if the value isn't shown |
| `shorter_scope`, `others_scope` | The table above holds on that term, and on the original with any other guards beside the shown ones |
| `settle_ok`, `settle_apart` | Without the rows that undo each other the evidence is still accepted, and one row of the value at most is active |
| `value_iff`, `value_needed` | When the value may be left out |
| `one_side`, `between_none` | A sum excludes one side of the value. Between two results no list is accepted |
| `places_shown`, `rest_row` | Guard `j` of the shorter term is the `j`-th that is shown. Each multiplier has come with its row |
| `explain_ok` | All this for what `explain` returns, after it has checked the original list |

## 3. The cases of the brief

| Case | Result |
| --- | --- |
| Equal guards, an equation twice | the guard with the multiplier is shown, not its equal. With multipliers for both, both are |
| The same guards in another order | the numbers follow the order. The list for one order is refused for another |
| Zero, one, both rows of the value | every value; one side; one side or every value |
| A feasible neighbour | refused, by any list |
| The list for 6, asked for 7 | accepted, as "from 6 on" says |
| Wrong length, a negative multiplier, a guard missing in the list or the term, all zeros | refused, with step M15's reason |
| Under a split: `w = 2a + 2b`, asked for 1 | a tree excludes 1, with a sum in each case. The sum of a case is refused here, since it uses what the case assumes. No other list exists, because 0 and 2 are results |

## 4. The supported fragment

- One sum at the top of the evidence, for a request about one value.
- A result that is one private number, perhaps with a constant. For a sum of two unknowns the equation isn't read, and every list is refused as `unread` (as in step M15).
- Guards that the rules read, after the private numbers.
- **Not covered:** sums inside a case split, and lines with divisions. For derivations with divisions step M140 shows the guards, with the value where it is named.

## 5. What isn't shown

- **First unmet obligation:** a tree of cases for one value. Each case would show its own guards, and the split's guard belongs to all of them.
- A list that is shown is enough, and not always smallest. The scope is read from the given list. Other evidence for the same request may exclude more (`less`).
- Whether and how a user sees the guards or "all from here on" is Tim's to decide.

## 6. How to check it

`lake build Cleap.Bridge.M158Tests`. The kernel or the type checker computes every answer in the tests. Nothing was measured.
