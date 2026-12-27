# Report: step M126 (unused lines and the guards behind a contradiction)

27 December 2026 · brief: `doc/TASK-LEAN-AFTER-976.md`, M126 (PR 1017) · base: main b65696a3, Lean 4.36.0 · theory: `Cleap/Bridge/M126Order.lean` · tests: `M126Tests.lean` · trace: `doc/trace/M126.md`

Step M101 leaves out the lines of a derivation that nothing needs (`compact`). Step M108 collects the guards of all rows that a derivation names (its support). Does the order matter?

**Yes for the list, no for its use.**

| Question | Answer |
| --- | --- |
| Are the lists equal? | Not always. After `compact` the support is exactly that of the needed lines |
| Are the members the same? | None is new. What is lost stood in unused lines only |
| Are both enough for the contradiction? | Yes, for accepted evidence. So is every larger set of guards |

- **Best order:** check the original, drop zero multipliers, leave out unused lines, then read the support. It never gives more guards than another order of these steps that was compared.
- **The check has to come first.** A wrong line that nothing needs disappears with `compact`, and the rest is accepted. The support doesn't show that either.
- **Nothing is proposed for a command.**

## 1. What is proved

| Theorem | It says |
| --- | --- |
| `support_compact` | The support of the compact derivation is the one read from the needed lines of the original |
| `support_ext` | Supports with the same members are the same list, because their guards rise. So the first two questions have one answer |
| `compact_less`, `support_split` | No guard is new, and a guard that is lost was named in an unused line |
| `support_same_iff` | The two are equal exactly if everything named in unused lines is behind a needed line too, up to the side of an equation |
| `both_enough`, `both_enough_value` | For accepted evidence each support excludes by itself, whatever stands in the place of the other guards |
| `enough_guards`, `enough_value` | So does every set that contains it. M108 had this for the support itself |
| `move_compact` | Moving to other row numbers (M108) commutes with `compact`: the derivations are equal |
| `trim_prune`, `trim_compact_less` | Dropping zero multipliers commutes with leaving out any *fixed* lines. But the needed lines can get fewer, so zeros go first |
| `compact_any` | If the compact derivation no longer names the value's equation, it is evidence about every value |

All but the statements about "enough" and `compact_any` hold for refused evidence too. So they say nothing about acceptance.

## 2. The cases of the brief

The request is `crowd` of step M108. Guards 1 and 2 contradict each other.

| Derivation | Original | Support | Support after `compact` |
| --- | --- | --- | --- |
| An unused line names guard 4 | accepted | 1, 2, 4 | 1, 2 |
| An unused line names guard 3, the same as guard 2 | accepted | 1, 2, 3 | 1, 2 |
| A line is there twice | accepted | 1, 2 | 1, 2 |
| An unused line has the other side of guard 0 | accepted | 0, 1, 2 | 0, 1, 2 |
| **A line with guard 4 is taken 0 times** | accepted | 1, 2, 4 | **1, 2, 4**, and 1, 2 if zeros go first |
| **An unused line names row 99** | **refused** | 1, 2 | 1, 2, and accepted |
| An unused line says a wrong constant | **refused** | 1, 2, 4 | 1, 2, and accepted |
| An unused line has the value's equation | accepted for the value 3 | 1, 2 and the value | 1, 2, about every value |

In the third and fourth rows the rows that are named do change. Only the supports agree.

`readSupport` puts the check in front. Its refusal is the original's, with the original's line number (`read_error`).

## 3. What isn't shown

- A support after `compact` is still not a smallest one. M108 has an example, and it has no unused line.
- **First unmet obligation:** that leaving out lines, dropping zeros and leaving out lines again ends where dropping zeros and leaving out lines does. It holds in the example with the zero.

## 4. How to check it

`lake build Cleap.Bridge.M126Tests`. Nothing was measured. No command, table, rule or default changes.
