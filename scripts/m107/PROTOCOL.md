# Step M107: what is compared, fixed before the counted run

Brief: `doc/TASK-LEAN-AFTER-928.md`, M107. Tree: 99c108b0 with `Cleap/Bridge/M107Read.lean`. The repairs were written while the command ran on public numbers 1, 501, 2,001 and 8,001 and on 400 copies of a guard,
so those sizes are not unseen. The others below are.

**The questions.** Which phase loses the first wrong line? Which repair brings it back, up to which size, and at what cost? Does any of them change what is accepted?

## The copies

`trials.py` makes five copies of `Cleap/Bridge/M19Confirm.lean` with command words of their own. The tree isn't changed.

| Copy | Change |
| --- | --- |
| `now` | none |
| `depth` | step M98's `depth.patch`: the option `maxRecDepth` is raised for the whole command |
| `reading` | `reading.patch`: the same depth for the reading of a refusal, and for nothing else |
| `place` | `place.patch`: where the reading fails, the kernel works out the number of the wrong line. No reason is shown |
| `numbers` | `numbers.patch`: the refusal is read from an equal term in which the public numbers are written out. Where that fails, the place |

## The requests

`boxes` of `M98Client` with the public number k, with right evidence, a wrong first line, a wrong second line, a wrong end, and right evidence for a table without the entry. k is 1, 501, 2,001, 8,001 (known) and
1,001, 3,001, 5,001, 12,001, 16,001, 20,001 (unseen). Then a large number that no line uses, long derivations, a value of 2,002, evidence about one value for a request about all, and a sum that is no derivation.

## The measures

1. **What is said.** The same first line as the `reading` copy gives, only the place, or no line. A place is right where it is the line that was made wrong.
2. **What is accepted**, by request and copy. A repair passes if it accepts exactly what `now` accepts.
3. **Time** of the whole command in one process, median and largest of three runs, after one that isn't counted. Under 10% isn't called a difference. Times are for one machine.
4. **The largest number** up to 20,000 at which a copy still accepts right evidence, and at which it still names the wrong line, by halving. This supposes that a copy that fails at a number fails at the larger ones too.

The command's own tests (`M48ConfirmTests`, `M98Tests`) also run with each copy in the command's place. They hold borrowed and disabled evidence, rollback after an injected failure, a retry under the same name and the
record. The one difference that is allowed is the pinned refusal that ends in "maximum recursion depth".

A repair is recommended if it passes measure 2, names the right place at every size where the command refuses at all, and takes no longer than `reading`. Tim decides about the command.

## Added after the counted run

The review found that `numbers` lost a refusal that needs no number, where a public number is itself a long computation. `flatten` now gives up in that case and the command's own term is read. None of the 57 requests
has such a number, so they weren't run again. The command's own tests were, with the `Numbers` copy: the same outputs as before.

`run.sh` now stops if a copy's tests fail for any other reason than the one allowed difference (also from the review). All ten test files passed that way.

## Added for step M107A, before its run

The review of this study (`doc/REVIEW-LEAN-AFTER-976.md`, and package M123) held `numbers.patch` back: where a public number can't be written out, `readPlace` gets the command's own term, and `Kernel.whnf` has no
depth limit. `memory.py` measures that: a public number, or a number in the evidence, that is itself a computation of 2,001 to 2,000,001 steps, each in a process of its own with a limit on its time.

The copy `narrow` (`narrow.patch`) reads the equal term, or else the command's own, and never asks for the place alone. It passes if it accepts exactly what `now` accepts; gives the line and the reason wherever `now` or
`reading` does or the only obstacle is the size of a number that is written out; ends as `now` does everywhere else; and takes neither 100 ms nor 10% more memory more than `now` where it says no more than `now`.
All 57 requests run again with all copies, and three more long derivations. The copies are made from the commit 99c108b0, because the command itself has changed since.
