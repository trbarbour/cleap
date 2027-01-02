# Report M224A: `#logic_neg_confirm` names the wrong line sooner

Base: main a08969f3. Tim decided this on 2 January 2027, on the result of [step M224](REPORT-M224.md). Reading: `Cleap/Bridge/M224Data.lean`. Command: `M19Confirm.lean`. Tests: `M224Tests.lean`. Trace: `doc/trace/M224A.md`. Rules and data: `scripts/m224a`.

## 1. Result

**After the kernel has refused evidence that is written out, `#logic_neg_confirm` works the reason out from data.** It names the wrong line in every request measured, also where the command before said "the reason can't be read". Seven requests that step M224 didn't time, under Lean's ordinary limits, from text to message, ms:

| Last line wrong | Before | Now | Paired difference | Named a line before |
| --- | ---: | ---: | ---: | --- |
| 11 exams | 9,326 | 3,190 | −6,472 | no |
| 56 unknowns, 95% dense | 3,709 | 681 | −3,010 | yes |
| 28 unknowns, 40% dense | 1,039 | 236 | −777 | yes |
| 24 days | 470 | 97 | −374 | yes |
| 26 unknowns, 25 lines | 560 | 166 | −372 | yes |
| 9 unknowns, 8% dense | 245 | 103 | −140 | yes |
| 160 days | 1,688 | 1,583 | −68 | no |

With 160 days the command before gave up at once, so the line costs nothing measurable and saves nothing.

## 2. What changed

- **`M19Confirm.rejectedReason`** is asked after a rejection, and only then. It reads the query and the evidence as data and runs the command's own function on them as a compiled program (`M224Data.quick?`). `refusalOf_eq` proves that this is `M107Read.refusalAt`. If something isn't data, `readReason` follows, as before.
- **After a stop nothing changes**: `readReason`, and the kernel's proof of what it says.
- What is accepted, the theorem and its axioms don't change, since the kernel's check doesn't.
- `#m224_before` is the command before. The private `#m224_confirm` is gone. The readers moved from `M224Reason` to `M224Data`, so that the command doesn't import the study.

## 3. Claims fixed before the runs

Four rounds and round 0, each command in its own process, in turns; the command before twice, as a control.

| | |
| --- | --- |
| 1. the same words where the command before gives a reason, else a line | held: 23 of 28 cases the same. In the other 5, of 160 days and 11 exams, the line is named now |
| 2. no case over 100 ms slower | held. The largest median is +68 ms, for right evidence, where the code is the same and the control is +249 |
| 3. step M139A's 37 requests give the same answers | held |

- Single rounds over 100 ms slower: 17 of 140, up to +587 ms, 7 of them in round 0. They are in `data/summary.md` with their controls.
- **The program for the 37 requests reports five that took over 100 ms longer.** The machine changed between two speeds during that run, for both commands. I asked the six requests of one family again, six processes for each command in turns. Medians before and now: 39 and 37, 280 and 318, 590 and 582, 667 and 577, 611 and 594, 649 and 602 ms. So I see no loss.
- Every test that was there passes unchanged. `M224Tests` compares both commands on right and wrong evidence, at two low heartbeat limits, and on a line that adds up 1,022 rows, where only the new one names it.

## 4. First unmet obligation

That the data is what the terms say is tested and not proved, as in step M224. A mistake in the reader could give a wrong reason for evidence that is rightly refused. It can't make the command accept anything.
