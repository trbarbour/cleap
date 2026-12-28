# Report M163A: `#logic_neg_find` reads named and nested sums

Tim chose "Teach the command" on 28 December 2026. This is step M163's reader in the public command. Rules fixed before the run: `scripts/m163a/PROTOCOL.md`. Records: `scripts/m163a/data`, read by `measure.py tables`; its
output is `scripts/m163a/summary.txt`. Base: f4cc5fed, which has steps M155L (the limit of the last sum, #1372) and M167A (`changing`, #1373).

## Result

Asked for any result, `#logic_neg_find` now also reads a query that gives names to sums, or whose result adds more than two numbers. Of 93 requests of that kind, 57 that were open now have an answer, and none is
lost. Every displayed name is right. The 58 requests that the search answers take 7.1 s instead of 20.3 s. All other recorded replies are as they were.

**Nine requests are 0.16 to 0.27 s slower**, the nine that Tim was told of. No other request loses more than 27 ms.

## 1. What changed

The command read a query as a plain list of guards with one sum as its result, and left everything else to the table. Now `NegFind.problem` has one more case. If a request for any result fails only for that reason, the
query is read by `M163Any.anyRows`, which has one coefficient for each unknown in the place of each name. The search, its limits and the kernel's check are as they were. The kernel's statement is about the query as it was
written: `M163Any.any_iff` says that the rows are its own, both ways.

- `Problem.number` says what computes a found result. For the new case that is `M163Plan.eval`, on the query as written. Writing the names out instead could double the query again and again.
- The names come from the whole definition (`NegFind.allNames`), since an unknown may be bound after a guard. A second `x` is `x#2`.
- **With a named input** (`changing`, step M167A) the reply to such a query says that how the input has to change isn't read. The rows with an open input are read only from a plain list of guards, and without this
  test the line could be about a part of the query.
- `M163Any` has lost its private copy of the command, which is the command now. `M154Any` keeps its own reading, for the comparison of the two readers.

## 2. What still goes to the table

A choice, a `match`, a product, an undefined input, a request that brings its own answer. Also **a requested value of a query in which a guard uses the name of a sum**. So a query may say "has a result: 6", and the
question whether 6 is a result goes to the table. Step M164 measured one way to read these: it adds 98 answers in 572 requests, and takes 7% more time for what is answered today. Step M163's reader is the better
candidate for that, and hasn't been measured there.

## 3. Replies

**Step M143A's 941 recorded requests**, asked again: 932 have the same reply. The other nine (`twos` and `digits`, with long numbers) are now settled, where the search had reached the limit that step M155L raised. No
reply changed because of the new reading. 79 of these requests are still left to the table because of the query's form.

**Step M163's 93 requests**: all replies have the text recorded there. 32 went from open to "has a result" and 25 from open to "no result". 19 had an answer and keep it, and 17 are open as before. The names in 58 replies were
read again from their text alone, by a program that has the queries in Python, and are right.

## 4. Times

Five repeats in one process each, with nothing else running. Medians in seconds. "Before" is the same command without the new reading, and was measured twice, to show the noise.

| Requests | Number | Before | Now | Before, again | Heartbeats before | Now |
| --- | --- | --- | --- | --- | --- | --- |
| answered by the search | 58 | 20.3 | 7.1 | 20.5 | 134.6 M | 30.0 M |
| left to the table | 35 | 11.1 | 13.4 | 11.2 | 73.3 M | 87.9 M |
| all | 93 | 31.4 | 20.5 | 31.8 | 207.9 M | 117.9 M |

More than 100 ms slower, in milliseconds. In each the search stops at its limit, on whole boxes with a rest that can't be, and the table is asked as before.

| Request | Before | Now |
| --- | --- | --- |
| `boxes` (0, 1) | 257 | 490 |
| `boxes` (5, 1) | 267 | 504 |
| `boxes` (5, 2) | 253 | 511 |
| `boxes` (5, 7) | 259 | 486 |
| `boxes` (50, 3) | 261 | 531 |
| `crates` (5, 1) | 296 | 467 |
| `crates` (9, 4) | 305 | 463 |
| `trays` (5, 1) | 260 | 507 |
| `trays` (12, 7) | 257 | 464 |

Requests with a choice, which the new reader tries in vain, lose at most 27 ms.
