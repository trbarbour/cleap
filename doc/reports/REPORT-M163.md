# Report M163: named sums read in bounded work

Brief: `doc/TASK-LEAN-AFTER-1258.md`, M163. Rules fixed before the comparison: `scripts/m163/PROTOCOL.md`. Records: `scripts/m163/data`, read by `measure.py tables`; its output is `scripts/m163/summary.txt`. Base: main
be9e3a71 (#1312). Study only: no command, default or rule changes.

## Result

`Cleap/Bridge/M163Plan.lean` reads a query with named sums without writing any of them out. It gives the same replies as step M154's reader on all 93 requests, with the same evidence, and no displayed name is wrong.
Repeated doubling can't blow it up: 200 doublings are read in 0.8 s, where step M154's reader gives up at 12. It is also faster where nothing is doubled. The 58 requests that the search answers take 6.8 s, instead of
10.0 s with step M154's reader and 18.6 s with today's command.

If `#logic_neg_find` learns to read named sums, it should use this reader.

## 1. How it works

Step M154 puts a sum in the place of its name. With `t1 = a + a`, `t2 = t1 + t1`, … the text doubles each time. Two ways to stop that were weighed:

- **A size test first.** It is small, but it refuses queries that are easy, and the bound is one more number to choose.
- **Shared coefficients.** A name stands for one coefficient for each unknown and a constant. `t2` is `4·a`. Nothing is written out, so there is nothing to refuse. This was built.

A reply rests on two programs that don't share a proof:

- **"Has a result"**: `eval` computes the query at the found numbers, on the term as it was written, and tests each guard on the way. `eval_at` says that what it gives is a result there. The rows play no part in it.
- **"No result"**: `plan` gives the rows of the guards. `plan_sound` says that a result of the query would satisfy them, and the kernel replays the contradiction.

`plan_iff` joins them: the query has a result exactly when some numbers satisfy the rows. `weight_sum` bounds the numbers: a sum of `s` parts has coefficients with at most `s` more binary digits than its heaviest name.

## 2. Doublings

`#logic_graph` stops after a few doublings, so the terms were put to both readers directly, as the command asks them. Kilo-heartbeats don't depend on the computer.

| doublings | M154: read | kernel | M163: read | kernel |
| --- | --- | --- | --- | --- |
| 1 | 45 ms, 222 k | 39 ms | 18 ms, 119 k | 16 ms |
| 5 | 61 ms, 514 k | 55 ms | 50 ms, 240 k | 33 ms |
| 8 | 270 ms, 1,718 k | 146 ms | 48 ms, 330 k | 43 ms |
| 11 | 1,302 ms, 10,650 k | 809 ms | 73 ms, 421 k | 55 ms |
| 12 | too deep | 1,607 ms | 129 ms, 452 k | 66 ms |
| 14 | too deep | 6,840 ms | 140 ms, 512 k | 69 ms |
| 100 | not run | not run | 432 ms, 3,144 k | 424 ms |
| 200 | not run | not run | 844 ms, 6,183 k | 1,045 ms |

Step M154's reader isn't run beyond 14, because a trial at 200 ended when the machine had no memory left. Its time doubles with each doubling, as expected. The new one grows by 30 k heartbeats each.

This settles the brief's question about the bound. The graph's own stop after a few doublings hides the problem today, but it isn't a defence.

## 3. Names

`measure.py` has each query as functions of the names. It takes nothing from Lean but the text of the reply, and puts each number under its displayed name. For "no result" it compares each displayed guard with the guard of
that number, on all numbers up to 5.

**All 58 replies are right**: 25 of them to new inputs, in queries where the names are a trap (one name for three unknowns and a sum, an unknown after two doublings and a guard, the source name `«b#2»` beside two `b`, an
unknown that nothing reads).

The check can fail. Every two names of every reply were exchanged, and the text was read again. In all cases where it was still accepted, it was still true: the two numbers were equal, or the query treats the two names
alike. `summary.txt` lists each of them.

The kernel doesn't see names. A wrong name would be a fault of the text only, and this check is the only one that would find it. The names come from step M154's `privateNames`, unchanged: if the number of unknowns
isn't the definition's, they are numbered.

The kernel's verdict on 289 pieces of evidence, right and changed, is what Python says in every case.

## 4. Times

Medians of five repeats, one Lean process, nothing else running.

| requests | | today | M154 | M163 |
| --- | --- | --- | --- | --- |
| answered by the search | 58 | 18.6 s | 10.0 s | 6.8 s |
| stopped at the search's limit | 9 | 2.4 s | 4.5 s | 4.3 s |
| not of this form | 26 | 8.5 s | 8.6 s | 8.7 s |
| all | 93 | 29.5 s | 23.2 s | 19.8 s |

No request takes 100 ms more than with step M154's reader; the largest difference is 15 ms.

**Nine requests take more than 100 ms longer than today**, all for one reason: the search stops at its own limit and the table is asked after it. The reader isn't the cause.

| request | today | M154 | M163 |
| --- | --- | --- | --- |
| `boxes` (5,1) | 249 | 502 | 483 |
| `boxes` (5,2) | 246 | 509 | 488 |
| `boxes` (5,7) | 246 | 490 | 468 |
| `boxes` (50,3) | 251 | 500 | 482 |
| `boxes` (0,1) | 250 | 511 | 494 |
| `crates` (5,1) | 296 | 493 | 481 |
| `crates` (9,4) | 315 | 503 | 462 |
| `trays` (5,1) | 254 | 527 | 507 |
| `trays` (12,7) | 260 | 489 | 458 |

So `boxes` (5,1) isn't alone. Every held-out question of its kind, whole boxes with a rest that can't be, costs about 0.2 s more and stays without an answer, as it is today. Nine of the 135 runs in this table, all in
the first two repeats, are far above their median (up to 2.2 times). The medians hardly change without them.

## 5. What isn't read

The first form that the reader leaves is **a name for something other than a sum, where a guard or the result uses it**: a choice, a `match`, or a product. If nothing uses the name, it is no obstacle. Also left are an unknown
or a guard inside of a sum, and a result that is a choice. These are step M154's limits too. They are explicit: the reader returns nothing, and the reply gives the table's answer with the reason "isn't a plain list of
guards with a sum as its result".

26 of the 93 requests have such a form (`chosen`, `capped` and step M138's twenty). They lose at most 34 ms.

First unmet obligation: a choice between two sums could be read as two plans, one for each side. Nothing here does that.

## 6. What an adoption would change

Today's open question to Tim, whether `#logic_neg_find` should read named and nested sums, doesn't change. If the answer is yes, `NegFind.problem` would ask `M163Any.anyRows` where it gives up on "any result" because of
the form, and the found result would be computed by `M163Plan.eval`. The names need `M154Any.privateNames`.

## 7. Checked

- `Cleap/Tests/M163Tests.lean`: step M154's eleven replies word for word, the names, both readers up to 12 doublings, 200 doublings in the kernel, the forms that aren't read, thirteen pieces of evidence, and a theorem
  for every number of doublings (`doubled_iff`). Axioms: `propext` and `Quot.sound`.
- To run again: `cd scripts/m163 && lake build`, then `python3 measure.py typed DIR`, `judge DIR`, `doubling DIR`, `time DIR 0` to `4`, `tables DIR`.
