# Report M174: why the nine searches miss

Brief: `doc/TASK-LEAN-AFTER-1314.md`, M174. Rules fixed before the comparison: `scripts/m174/PROTOCOL.md`. Records: `scripts/m174/data`, read by `measure.py tables`; its output is `scripts/m174/summary.txt`. Base: main
5a3df3da (#1375). Study only: no command, default or rule changes.

## Result

The nine requests that step M163A made slower all miss for one reason: **the search tries the divisors 2, 3, 4, … one after the other, and may try 1,000. These requests need 1,200, 2,000 or 3,000.** That number is written in the
request: it is the common divisor of a row's coefficients.

If each row is divided by its common divisor first, **all nine are answered, in 0.7 s instead of 3.9 s together**. No answer is lost in 1,075 requests, none is wrong, and no request is more than 15 ms slower. Seven more requests of the older
collection are answered by the search instead of the table, and three of them were open before.

Two ways were compared, and both meet every limit set beforehand. I recommend the simpler one, `first`, which divides before the only search. It changes the text of six other replies: five of them name fewer guards than today, one names
another pair. Whether the command learns this is a question for Tim.

## 1. What stops the search

In `boxes(0, 1)` whole boxes of 2,000 can't leave a rest of 1:

```
2000·a + 2000·b + 1 ≤ 2000·t
2000·t ≤ 2000·a + 2000·b + 1999
```

In fractions the two hold together, so only a division helps. The search has two halves, which share the 1,000 divisors:

| | first half | second half |
| --- | --- | --- |
| `boxes`, five requests, needs 2,000 | its 60 facts are full before divisor 64 | the 1,000 are used up before divisor 940 |
| `crates`, two requests, needs 1,200 | full before 101 | used up before 903 |
| `trays`, two requests, needs 3,000 | full before 59 | used up before 945 |

Then the second half goes on without the fact that it needs, until its rounds (`boxes`, `trays`) or its facts (`crates`) are at an end. That takes 0.12 to 0.20 s. Then the table is asked in vain.

**A larger allowance isn't the cure.** Of 2,000, 3,000, 4,000, 8,000 and 16,000 only the last one answers the nine, and the search alone takes 0.27 to 0.80 s. After the division it takes 0.0003 to 0.0004 s.

**The nearby requests** with nothing left over have a result, and those with the largest rest (1,999 of 2,000) have none. The search answers both today, because it doesn't need the large divisor there. Only a rest in between misses.

Step M98's report had proposed to try common divisors first (its proposal P2).

## 2. The two ways

- `first`: the rows are divided, then searched, once.
- `after`: the command's own search comes first. Only if it stops at a limit, a second search gets the divided rows.

Both have the command's limits for each search, and both leave a query in which no row has a common divisor as it is. They read the rows and no name.

| requests | | by the search: today | `first` | `after` |
| --- | --- | --- | --- | --- |
| the nine | 9 | 0 | 9 | 9 |
| near ones | 10 | 10 | 10 | 10 |
| new queries (`pallets`, `invoice`, `shelves`, `dozens`, `carried`, `loose`) | 29 | 29 | 29 | 29 |
| values asked of them | 5 | 5 | 5 | 5 |
| step M163's others | 81 | 55 | 55 | 55 |

- The 26 requests that still go to the table get today's reply word for word.
- `after` changes no text of a request that the search answers today. That is also proved (`after_keeps`).
- **`first` changes five of 99**: for `shelves(1, 0)`, `loose(7, 1999)`, `dozens(1)` with the value 4 and `invoice(3601)` with the value 2 guards or bounds that weren't needed are gone. For `shelves(40, 40)`, where two pairs of guards fail, it
  names the other pair.
- All 48 replies about known conditions were read from their text alone and are right.

**Step M143A's 941 recorded requests:** none lost. Both ways answer three that are open today (`strip` with 907, 1,009 and 10,007; for the first two the reply comes in 0.06 s instead of 3.1 s), and answer four themselves that the table certifies
today (coefficients of 155 to 309 digits). `first` also shortens the reply to one more request, which is recorded twice (`parity`, value 3).

## 3. What is proved

- `sol_tight`: the same whole numbers satisfy the divided rows.
- `gap_iff`, **the condition**: let one row say that `a` times a sum is at most `-k`, and another that `b` times it is at least `l`. Some whole number fits as that sum exactly when `⌈k/a⌉ + ⌈l/b⌉ ≤ 0`. `boxes_gap` has the numbers of the
  boxes, where the condition fails although it holds in fractions.
- `tight_scale`: a row taken any number of times is divided to the same row. `tight_rename`: with the unknowns in any other order the result is the same, in that order.

**The evidence needs no new checker.** Each division is one line at the start of the derivation, in the form that the command has had since step M23, and the kernel checks the whole on the query itself. In `M174Tests` a division by half, by
twice the number, by 0, another rest, and a derivation without its division are all refused.

The bound: one common divisor for each row, and at most one more line for each. `carried` shows what the step doesn't do: none of its rows has a common divisor, so it takes as long as today (97 ms).

## 4. Times

Medians of five repeats, one Lean process, nothing else running. In seconds.

| requests | | today | `first` | `after` | today, once more |
| --- | --- | --- | --- | --- | --- |
| the nine | 9 | 3.92 | 0.70 | 2.29 | 3.91 |
| answered by the search today | 99 | 10.20 | 9.40 | 10.19 | 10.20 |
| left to the table | 26 | 8.04 | 8.08 | 8.03 | 8.00 |

The five alternating pairs of each of the nine, today and `first`, in milliseconds:

| request | pairs |
| --- | --- |
| `boxes(0, 1)` | 431, 70; 437, 73; 443, 71; 438, 73; 442, 70 |
| `boxes(5, 1)` | 436, 71; 436, 71; 457, 72; 442, 71; 446, 75 |
| `boxes(5, 2)` | 440, 73; 442, 72; 444, 74; 447, 71; 439, 71 |
| `boxes(5, 7)` | 421, 71; 429, 72; 426, 73; 432, 73; 432, 72 |
| `boxes(50, 3)` | 445, 72; 431, 72; 445, 72; 439, 72; 442, 73 |
| `crates(5, 1)` | 425, 89; 426, 91; 421, 89; 436, 90; 425, 90 |
| `crates(9, 4)` | 415, 88; 433, 91; 425, 89; 435, 89; 428, 89 |
| `trays(5, 1)` | 446, 83; 451, 84; 451, 82; 458, 87; 600, 84 |
| `trays(12, 7)` | 417, 82; 418, 83; 413, 82; 419, 82; 411, 83 |

- **More than 100 ms slower than today: none**, in either way. The largest loss of `first` is 15 ms, in a request of 1.2 s that goes to the table (`sides.any`). Today's command, run twice, differs there by 16 ms.
- Over 100 ms faster with `first`, besides the nine: `shelves(1, 0)`, `loose(0, 1999)` and `loose(7, 1999)`.
- In the 941 recorded requests the heartbeats are 2.9% fewer with `first` and 2.7% fewer with `after`.
- Before step M163A the nine took 0.16 to 0.27 s less than today, and stayed open. With `first` they take 0.34 to 0.37 s less than today, and are answered.

## 5. What follows from it

By the rules, both ways are better than today and both are reported, since the faster one changes texts. I recommend `first`: there is one search instead of two, a third of the time of `after` for the nine, and shorter reasons. The reason for
`after` would be that no reply of today changes.

First unmet obligation: divisions that no single row shows. `carried` needs one of a sum of rows, and there the search still tries 2, 3, 4, ….

## 6. Checked

- `Cleap/Tests/M174Tests.lean`: today's stop and both ways on the same request, the condition's cases, changed evidence. Axioms: `propext` and `Quot.sound`.
- Machine time of the comparison: 19 minutes, of which 9 for the recorded requests and 8 for the five repeats. Time spent on merging: none so far.
- To run again: `cd scripts/m174 && lake build`, then `python3 measure.py trace DIR`, `typed DIR`, `sweep DIR`, `time DIR 0` to `4`, `tables DIR`.
