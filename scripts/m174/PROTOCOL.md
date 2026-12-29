# Step M174: each row divided before the search, fixed before the comparison

Question: nine requests of step M163A have become 0.16 to 0.27 s slower, because the search now reads them and stops at a limit. At which limit, and why? Does a division of each row by the common divisor of its coefficients answer
them, at a bounded cost and without a change to any other reply?

Base: main 5a3df3da (#1375). No command changes.

Seen while the files were written: nothing had been put to the variants. From reading the search I expect the limit to be the allowance of 1,000 divisors, as the coefficients are 1,200, 2,000 and 3,000 and the divisors are tried from 2 upwards.
Step M98's report (P2) had proposed to try common divisors first, and nobody had done it.

## Requests

1. **Nine**: step M163A's slower requests: `boxes` (0,1), (5,1), (5,2), (5,7), (50,3); `crates` (5,1), (9,4); `trays` (5,1), (12,7). None has a result.
2. **Near**: the same queries with nothing left over, which have results, and with the largest rest.
3. **Held** (`HeldGaps.lean`), new: `pallets` (two bounds, taken 900 and 1,350 times), `invoice` (an equation with the common divisor 300), `shelves` (two gaps of other sizes), `dozens` (small numbers: the search answers today). In
   `carried` no row has a common divisor, and in `loose` only one of two. I don't know what the search says of these. Inputs with and without a result; for some, a requested value.
4. **Step M163's other requests** (93 with those above), and **step M143A's 941 recorded ones**.

## Ways

`find` is `#logic_neg_find` of the base. `first`: the rows are divided before the search. `after`: the command's own search comes first, and only if it stops at a limit a second one gets the divided rows. In both the limits are the
command's, for each search. A query without a common divisor above 1 in any row is searched as today, in both. No test looks at a name.

## What is compared

- **Trace**: for each request of sets 1 to 3 every limit that was in the way of the search, and its answer where only the allowance for divisors is larger (2,000 to 16,000).
- **Replies**: verdicts, texts, and the names in them, as in step M163. The kernel checks each answer, as in the command.
- **Time**: one Lean process and nothing else running, all ways in turn, which is first changes. Five repeats, so that each request has five alternating pairs. Medians. The requests are sets 1 to 3 and step M163's.

## Rules

- **Stop** and report first if an answer is wrong or a displayed name is.
- A variant is **better** if all nine are answered, no answer of today is lost in sets 1 to 4, a request that stays open has today's reply word for word, no request takes more than 100 ms longer than today, and what the search answers today
  takes at most 5% more time.
- A changed text is listed. If both variants are better, the one with less time for the nine wins, unless it changes texts and the other doesn't: then both are reported.
- Budget: 40 minutes.
