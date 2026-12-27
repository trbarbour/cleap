# Step M112: what is measured, fixed before the counted run

Brief: `doc/TASK-LEAN-AFTER-928.md`, M112. Tree: aa683e36 with `Cleap/Bridge/M112Store.lean`. When this was written the program had run once on made derivations of 2, 4, 8, …, 512 lines, with a `spread` that by mistake
named only the first two lines. That shape is now called `early`. No derivation of the ordinary sets had been timed.

**The question:** does another way to find earlier lines make the kernel's check of a derivation cheaper, and from which length? What does it cost short derivations?

## The checks

All give the same answer, which is proved. They differ in how line i is found while line b is checked.

| Check | |
| --- | --- |
| `list` | step M23's: a walk of i steps through the list of all lines |
| `tree` | the kernel builds a balanced tree from the list and looks there |
| `given` | the tree is in the evidence, and the kernel checks the numbers in it |
| `near` | the earlier lines with the latest first: a walk of b - 1 - i steps |

## The derivations

**Short ones:** step M88's sets `known` and `doubled`, and every fifth request of `fresh`, `wide`, `m45` and `thousands`. For each excluded request the finder's own derivation, and the one that was carried back through eliminations.

**Long ones, made for this step,** over two rows and three unknowns, with 24, 48, 100, 200, 400 and 700 lines (not tried before). Shapes: `chain` names the line before; `first` that and the first line; `early` the
first two; `spread` two anywhere; `rows` no line. All say small numbers, so what is timed is the finding.

## The measures

1. The kernel's time to add the theorem "the check accepts", as in step M101, with everything that the check builds. Median of three runs, the order of the checks turned round in the second.
2. The time to write the evidence down as a term, as a list and as a tree with its construction.
3. For a set: the sums, the ratio to `list`, the share of derivations that are slower by more than a tenth, and the largest ratio.

**In words:** a check is worth proposing if it costs the short sets no more than a tenth in the sum, and halves the time of `list` for `chain`, `first` and `spread` from 200 lines on. A loss in a shape is reported.
Nothing here decides an adoption.
