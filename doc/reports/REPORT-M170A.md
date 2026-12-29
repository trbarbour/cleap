# Report M170A: `#logic_neg_find` with one reader for values, and divided rows

This puts steps M170's and M174's results into the public command, by Tim's choice. Rules fixed before the run: `scripts/m170a/PROTOCOL.md`. Records: `scripts/m170a/data`, read by `measure.py tables`; its output is
`scripts/m170a/summary.txt`. Base: 63e52f28 (#1395).

## Result

Asked whether a number is a result, `#logic_neg_find` now reads every query that it reads for any result. So **a number that it displays can be asked back**. And it answers whole boxes with a rest that can't be, by dividing each guard
by the common divisor of its coefficients first.

Together the two steps do what each did alone. In the 877 requests of the two studies all their new answers are there. **No answer is lost, and none is wrong.** What the search answered before takes 23.8 s instead of 34.8 s, and no
request is more than 15 ms slower.

## 1. What changed

- **Requested values** have one reader, `M170Value.valueRows`, in place of two. `NegFind.problem` no longer writes the result out as one sum (`M143Flat.flat`), and step M143's rows for it are no longer used.
- **The search** is `M174Divide.look`. It gets the divided rows, and the divisions are the first lines of its evidence. Where no row has a common divisor it is the search as it was (`look_plain`).
- The limits, the kernel's check and the messages are as they were. The kernel's statement is about the query as it was written.
- `M170Value` and `M174Divide` have lost their private copies of the command, which is the command now. `scripts/m170` and `scripts/m174` need the base of their own step, as other studies do. `M154Named` has got `plain_of_flat` from
  `M164Value`.

## 2. Replies

| requests | | by the search before | now |
| --- | --- | --- | --- |
| step M170's | 743 | 388 | 654 |
| step M174's | 134 | 99 | 108 |

- **Of the 487 that the search answered before, six have another text**, the six that the studies found: five name fewer guards than before, and `shelves(40, 40)`, where two pairs of guards fail, names the other pair.
- 57 of step M170's new answers and one older reply are worded otherwise than in that study, since their rows are now divided too.
- 328 replies about known conditions were read from their text alone and are right.

**Step M143A's 941 recorded requests**, before and now: 932 have the same reply. Three that were open are answered, four are answered by the search in place of the table, and two, which are one request recorded twice, name fewer guards.
All nine come from the division.

## 3. Times

Medians of three repeats, one Lean process, nothing else running. In seconds.

| requests | | before | now | before, again |
| --- | --- | --- | --- | --- |
| answered by the search before | 246 | 34.8 | 23.8 | 34.8 |
| new by the search | 271 | 70.1 | 28.4 | 70.2 |
| left to the table | 66 | 22.1 | 22.1 | 22.0 |

**More than 100 ms slower: none.** The largest loss is 15 ms (`capped(2, 2)`, a query with a choice, 242 to 257 ms). In heartbeats, which don't depend on the computer, the first line is 34% less.

## 4. What still goes to the table

- A choice, a `match`, a product, an undefined input, a request that brings its own answer, as before.
- Rows whose sum has a common divisor, but none of them alone: the search still tries 2, 3, 4, … there.
- The line of `(changing := x)` has a search of its own, which doesn't divide the rows. Where that one stops, the line says so.
