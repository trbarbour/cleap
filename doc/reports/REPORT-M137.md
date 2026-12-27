# Report: step M137 (whether the finder is asked, on large inputs)

27 December 2026 · brief: `doc/TASK-LEAN-AFTER-1033.md`, M137 (PR 1147) · base: b19ded70 (#1143), Lean 4.36.0 · module: `Cleap/Bridge/M137Cheap.lean` · tests: `Cleap/Tests/M137Tests.lean` · trace: `doc/trace/M137.md` · the rules were written down before the measurements, in `scripts/m137/PROTOCOL.md`

**Yes, both can be cheap.** Before step M30's finder is asked, a command tests whether the request is one for it, and reads the request's rows. For the 146 client requests that go to the finder the two take 26 ms at the median today, and 3.4 ms in the way proposed here. With an input of 10^30 they take 5 to 7 ms. Today's test gives up after about 2.5 s.

**The verdict and the rows are the same**, wherever today's test gives a verdict: for all 216 client requests, and in every run.

**One part isn't solved here:** the kernel's check of what the finder found still counts a number that a guard reads. It takes 0.4 s at 3,000 and 4.4 s at 30,000.

A study: no table and no command changes.

## 1. What costs the time

`M39When.eligible` asks four things in one expression: is one answer asked for, are the inputs total, is the term in the grammar, is the equation of a requested value read.

- **It counts every input, twice,** also inputs that no guard reads, and **before it looks at the term**. A request with a choice is refused in 10 ms with the number 3, in 0.4 s with 3,000, and gives up with 10^30.
- **It counts a requested value** too.
- **The rows** count the numbers that a guard reads.
- **Reducing the test itself** takes about 15 ms, also on small inputs. Reading the term takes only about 1 ms.

## 2. What is proved

- **The test of the term needs no input and no value.** `shape` has neither in its type but the request's kind. `differs_eq`: whether a value's equation is read depends on neither.
- **`verdict_eligible`:** the test in the new order (is one answer asked for, the term, the inputs) always decides as `eligible` does, whatever parts of the inputs are given to it. It also says why it refuses.
- **Totality is kept.** The inputs are dealt with by step M115's `Parts`: a number that is written as one is proved total, anything else is tested. The kernel confirms the verdict at 10^30 as a statement about `eligible` itself, and refuses the opposite one.
- **`rows_eq`, `numRows_eq`:** the rows from the numbers as they are written are the rows of the request.
- **`gets_eq`:** one count of an input says both whether it is total and what it is.

**What isn't proved:** that the term which `know` reads is the request's term, as for the command's other readers. A mistake there can't give a wrong answer, since the kernel checks the finder's evidence on the request's own term. It could make the command miss one, or not ask.

## 3. Three ways

- **As it is:** `eligible`, and the rows, by reduction (step LU2).
- **In order:** `look` and `rowsOf`: the new test and the new rows, also by reduction.
- **Read once:** `know`: the term is read once, and an ordinary program computes the test and the rows. Only the inputs are still dealt with by reduction. **This is the one I propose.**

### Large inputs

Milliseconds, the median of five, for the test and the rows together.

| Request | As it is | In order | Read once |
| --- | ---: | ---: | ---: |
| `z` = 3, not read | 29 | 29 | 5 |
| `z` = 3,000, not read | 418 | 25 | 5 |
| `z` = 10^30, not read | gives up | 32 | 6 |
| `lo` = 3,000, read by a guard | 752 | 24 | 4 |
| `lo` = 10^30, read by a guard | gives up | 26 | 5 |
| `z` = 3,000 successors, not read | 375 | 343 | 433 |
| `lo` = 3,000 successors, read by a guard | 930 | 850 | 584 |
| a pair with 10^30 and an unknown (refused) | gives up | 11 | 6 |
| a supplied answer, inputs 10^30 (refused) | 0.3 | 0.0 | 0.1 |
| a choice, inputs 3,000 (refused) | 400 | 5 | 0.8 |
| a choice, inputs 10^30 (refused) | gives up | 8 | 1 |
| held out: the value 10^30, `lo` = 10^30 | gives up | 30 | 7 |
| held out: both inputs one more than 10^1000 | gives up | 60 | 39 |
| held out: 25 successors of 10^30 | gives up | gives up | gives up |

- **The rows alone** ("report row-reading cost even if the eligibility test succeeds"): 15 ms where the large number isn't read; 0.47 s with 3,000 read, and they give up with 10^30. In the new order 12 to 17 ms.
- **A long number written as successors** has to be counted. Read once, one that no guard reads takes 58 ms more than as it is.
- **Limit:** a number is looked for under at most 20 successors (`M115Parts.levels`). The last line is over it.

### The 216 client requests

Milliseconds; five rounds, the median for each request.

| Requests | | As it is | In order | Read once |
| --- | --- | ---: | ---: | ---: |
| 146 for the finder | test | 14.7 | 13.7 | |
| | rows | 19.4 | 18.3 | |
| | both, median | 25.8 | 26.7 | 3.4 |
| | both, longest | 240.8 | 49.8 | 8.7 |
| 65 refused for the term | median | 18.8 | 15.3 | 1.5 |
| 3 refused, an answer is supplied | median | 0.2 | 0.1 | 0.1 |
| 2 refused, an input isn't total | median | 0.6 | 13.1 | 2.7 |

- **No request is more than 100 ms slower** in either new way. Read once, three of the 216 are slower than as it is, by 2.1 ms at most: the two with an undefined input, where the old order is better, and one by less than 0.1 ms.
- **The largest gain:** `part(1000, 499, 499)`, 241 ms to 5.
- Taking the request apart costs 0.4 ms in every way.

## 4. If it is wanted

**In a command that asks the finder first,** `know` can take the place of both steps. It saves about 20 ms for each request, more with numbers over 100, and the finder is then asked at 10^30 too.

**What it reaches as a whole:** for `z` = 10^30 the finder's result is accepted by the kernel in 18 ms, so such a request can be answered. For a large number that a guard reads, the check is the next obstacle:

| `lo`, read by a guard | 300 | 3,000 | 30,000 |
| --- | ---: | ---: | ---: |
| the kernel's check | 54 ms | 415 ms | 4.4 s |

(One run each, outside the protocol. I didn't try 10^30, since the kernel would count until the memory ends.)

**First open obligation:** a version of `M33First.Against.no` and `reaches_yes` whose test is about `numRows`, with the evidence for the request's own term. `numRows_eq` is the lemma that it needs for "no". For "yes" the numbers also have to be put into the term, for which `ValueAnswer.Reads` is a beginning.

## 5. Checks

**Commands:** `scripts/m137/measure.py DIR cases`, `client` and `summary`; about 7 minutes on a quiet machine. **Raw data:** the `.tsv` files and `summary.txt` there. **Memory:** 2.1 GB at most.

**What was timed:** reduction in `Meta` and an interpreted reader, each stage with empty caches and its own 200,000 heartbeats. In a command all stages share that limit, so "gives up" then ends the whole command. The kernel isn't in these times.

**Axioms:** `verdict_eligible` and `gets_eq` depend on `propext`, `rows_eq` on `Quot.sound`, `numRows_eq` on both. **Assumptions:** none.

**Failures of the rules fixed before, and changes after a look at the times:**

- **A first run was thrown away.** The way that came second used what the first had left in the caches.
- **The second run missed one rule:** the way "in order" refuses for the term in 15 to 17 ms at the median, and the limit was 10. "Read once" was written because of that, with its own rule, fixed before its times were known. It meets it.
- **"Read once" first counted a long number twice** (0.87 s for 3,000 successors). That was changed, and everything was timed again.
- **The held-out case with 25 successors** gives up in all ways.

The earlier data is in `scripts/m137/first/`.
