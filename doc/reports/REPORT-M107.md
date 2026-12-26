# Report: step M107 (a refusal that names the wrong line, also for large numbers)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-928.md`, M107 (PR 976) · base: main 99c108b0, Lean 4.36.0 · readers and theory: `Cleap/Bridge/M107Read.lean` · tests: `M107Tests.lean` · trials: `scripts/m107` · trace: `doc/trace/M107.md`

**`#logic_neg_confirm` finds the wrong line, and loses it when it reads the kernel's answer back. With the public numbers written out in the term that is read, line and reason are there at any size.**

- **It happens early.** For `boxes` the reason is lost from the public number 110 on.
- **Step M98's `depth.patch` isn't the best repair.** It works up to 4,077. It takes twice as long. And it changes more than the message: right evidence that the command stops at today, from 4,082 on, is accepted with it.
- **`scripts/m107/numbers.patch` is the repair that I recommend.** It gives the line and the reason at all sizes tried, takes no longer than today's failure, and accepts exactly what the command accepts today. In one request of 57, with 400 lines given by a function, it says the line only, and takes 8.5 seconds against 6.7.
- **A second fault came to light**: right evidence isn't accepted from the number 4,082 on. This is a limit and nothing false. `confirmAny_at` proves that it could be lifted, and no patch does it.

The command, its limits and its messages are unchanged. Adopting a patch is Tim's decision.

## 1. Which phase loses the line

| Phase | What happens with a large public number k |
| --- | --- |
| Reading the request | nothing is counted |
| The kernel's check | k is the term `Val.ofNat k`, and `Val.num?` counts its successors. The kernel does so up to its depth limit, 4,081 here. Then the check ends without an answer |
| **Reading the reason** | the refusal is reduced again in `Meta`, which counts too, and reaches `maxRecDepth` (512) from k = 110 on. **The line is lost here**, though the kernel has refused |
| Adding the theorem | only after acceptance. Nothing is counted |

Two details matter for a repair. Lean's `try … catch` doesn't catch this error, so a fallback needs `tryCatchRuntimeEx`. And the kernel takes its depth limit from the option `maxRecDepth`, so a command that raises the option raises the kernel's limit too.

A long derivation has the same effect without a large number: 400 lines are too deep to read, 100 aren't.

## 2. Three repairs

| Copy | What it does | |
| --- | --- | --- |
| `depth` | raises the option for the whole command | `scripts/m98/depth.patch` |
| `reading` | raises the depth for reading the reason only | `reading.patch` |
| `place` | where the reading fails, the kernel works out one number, the place of the first error | `place.patch` |
| `numbers` | reads an equal term in which the public numbers are written as numbers. If that fails, the place | `numbers.patch` |

Where a number can't be read, because it is itself a long computation, `numbers` falls back to the command's own term. So a missing table entry is still named. The review of this change found that the first version lost that reason. `M107Tests` has the case.

**Proved, in general:**

- The equal term is the command's own refusal (`refusal?_at`, `refusal?_valueAt`, `refusalAny?_at`). So it has the same line and the same reason, and the table's answer still comes first.
- The place is `i + 1` exactly where line i is the first wrong one (`place_line`), one more than the number of lines exactly where only the end is wrong (`place_last`), and 0 exactly where the derivation is accepted (`place_none`).
- With these, the kernel checks a refusal and an acceptance at k = 1,000,000,001 in the tests (`large`, `large_right`).

What the readers in `Meta` make becomes a message and nothing else. No theorem depends on them.

## 3. What is said

`scripts/m107/PROTOCOL.md` was fixed before the counted run. The sizes 1, 501, 2,001 and 8,001 had been used while the repairs were written. The others were not. Each size has right evidence, a wrong first line, a wrong second line, a wrong end, and a table without the entry.

| k | today | `depth` | `reading` | `place` | `numbers` |
| --- | --- | --- | --- | --- | --- |
| 1 | reason | reason | reason | reason | reason |
| 501, 1,001, 2,001, 3,001 | lost | reason | reason | line only | reason |
| 5,001, 8,001, 12,001, 16,001, 20,001 | lost | lost | lost | line only | reason |
| Largest number with the right line, up to 20,000 | 109 | 4,077 | 4,077 | 20,000 | 20,000 |

Every line that was named is the one that was made wrong. Where the table lacks the entry, all copies say so at every size. In `M107Tests` the `numbers` reader also names the line and the reason at 1,000,000,001.

**A caution about `place`:** the kernel function that it uses has no depth limit. While the repairs were written, a run with public numbers of 20,001 and 2,000,001 was killed for lack of memory; that run held other readings too. `numbers` asks for the place on the equal term, where nothing is counted.

## 4. What is accepted

`reading`, `place` and `numbers` change only the branch that ends in an error, so they accept what the command accepts. All 57 requests agree with that. **`depth` accepted five more**: the right evidence at 5,001 and above. The evidence is right and the kernel checks it, so this is safe. But it isn't a repair of a message.

`numbers` also tells the client more in this case. Today right evidence at 5,001 ends in "maximum recursion depth", as wrong evidence does. With `numbers` it ends in the kernel's own error, and wrong evidence in its line.

The command's own tests ran with each copy in its place: `M48ConfirmTests` and `M98Tests`, with borrowed and disabled evidence, an injected failure, rollback, a retry under the same name and the record. The one output that changed, with each repair, is the refusal at 2,001 that `M98Tests` pins as lost.

## 5. Time

Median of three runs of the whole command, in milliseconds.

| Request | today | `depth` | `reading` | `place` | `numbers` |
| --- | ---: | ---: | ---: | ---: | ---: |
| Right, k = 1 | 15 | 14 | 15 | 14 | 14 |
| Right, k = 2,001 | 219 | 215 | 220 | 218 | 216 |
| First line wrong, k = 1 | 22 | 22 | 22 | 22 | 22 |
| First line wrong, k = 2,001 | 220 | 436 | 440 | 428 | 217 |
| First line wrong, k = 20,001 | 539 | 3,181 | 980 | 3,223 | 529 |
| 100 lines by a function, the last wrong | 491 | 503 | 510 | 504 | 502 |
| 400 lines by a function, the last wrong | 4,616 | 6,705 | 6,723 | 8,340 | 8,500 |

The last row is the loss. The reading fails, and the kernel works the lines out again. By the protocol's rule `numbers` should take no longer than `reading`, and here it does. Written out as a list, the same 400 lines were read with their reason in a trial before the counted run.

The machine did nothing else, and still the times moved between neighbouring requests, by up to half between copies that do the same (k = 16,001). Only the factors of two and more mean something. The largest times are in the output of `run.sh`.

## 6. For Tim

Adopt `scripts/m107/numbers.patch` in the place of `depth.patch`? It would change `Cleap/Bridge/M19Confirm.lean` by a few lines and one pinned output of `M98Tests`. No limit, rule or default changes.

If right evidence with numbers above 4,081 matters, `confirmAny_at` is the way: the kernel would check the equal statement, and count nothing. That changes how the command's theorem is proved, so it would be a step of its own.

**First unmet obligation:** evidence that isn't a derivation (`freeN` and a sum with the value's equation) still goes through the old reading. In the one trial with such evidence, at 2,001, the reason was there, because the number of multipliers was wrong and no public number had to be read.

## 7. How to run it

```
lake build && scripts/m107/run.sh /tmp/m107.txt
```

It takes about 15 minutes on an idle machine. The copies of the command are made from the present source and the patches, under `scripts/m107/.lake`, and are not in git.
