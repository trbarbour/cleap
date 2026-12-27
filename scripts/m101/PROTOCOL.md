# Step M101: what is measured, fixed before the first run

Brief: `doc/TASK-LEAN-AFTER-867.md`, M101. Tree: a5558f9c with `Cleap/Bridge/M101Prune.lean`. When this was written `compact` had run on the derivations of `M101Tests` only.

**The questions:** how many lines of a translated derivation does nothing use? How does the list of lines compare with the rows that step M88 planned? Is what is left of the copies the same as what sharing
gives? And does it pay to leave the lines out before the kernel sees them?

## The requests

Step M88's, unchanged: `known`, `fresh`, `wide`, `m45`, `thousands` (45, 2,000, 2,000, 4,345 and 1,000 requests), and `doubled`, its family that is bad for copies, with at most 100 and with at most 1,000 rows
(`doubled1000`). A case is a request that is excluded after at least one link. For each case there are up to four derivations:

| Way | What |
| --- | --- |
| `last` | step M46's, about the last rows |
| `copied`, `shared` | step M88's translations of it |
| `direct` | step M46's, about the original rows, where it excludes |

## The measures

1. **Checked for every derivation, or the run ends:** the check accepts it and its pruned form; the needed lines are closed, by the definition; the row at the end is the same; `oldLine` finds each line; pruning a
   second time changes nothing. The kernel accepts both.
2. Rows in step M88's plan (`picks`), and lines. A row that is only kept has no line, and one with a division has two.
3. Before and after: lines; how often lines are named, by lines or by the end (`names`); lines that are named more than once (`several`); lines that say what an earlier one says (`again`).
4. Whether the pruned copies are the pruned shared derivation, line by line.
5. Time: the compiled pruning and the compiled check before and after; the kernel's on a theorem with the rows and the derivation as literals, before and after, and with the pruning done by the kernel (`within`).
   Median of three runs, the second in the other order. Where nothing goes, both derivations are the same term, and one time stands for both.

**The rule:** a translation should be pruned as a matter of course if at least 1% of the lines of `shared` go in the five sets that weren't made for step M88. If not, pruning is for derivations from outside and
for copies, and the report says so.
