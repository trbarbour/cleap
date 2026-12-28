# Step M154: any result of a nested sum, fixed before the comparison

Question: how much does `#logic_neg_find` gain on "any result" if it also reads queries whose result is a nested sum, or that give names to sums? The gain is over what the command does today, which is to ask the
query's table.

Base: main c0e7d49f (#1257) for the proofs and the tests. The times wait until step M143's totals are in the public command, and are then taken on that `main`: 9a0837b0 (#1304), which has step M143A (#1295).

Seen while the files were written: the nine requests of `Cleap/Tests/M154Tests.lean` had been answered, and sums that double a name five times or more had failed in `#logic_graph`, before any request. No request
of `HeldAny.lean` had been asked, and nothing had been timed.

## Requests

1. **Nested**: `trio`. The result is a total of three numbers and the query writes no name.
2. **Named**: `packs`, `week`, `steps`, `evens`, `boxes`. Named sums in guards, one name for two sums, an unknown bound after a guard, repeated unknowns, numbers of 31 digits, and a query where the search is known
   to stop at its limit (`boxes` with k not 0: the time of a search that ends without an answer).
3. **Other**: `chosen` and `capped`, a choice and a sum with a part that isn't a sum. They can't be answered in this way, and pay for the attempt.
4. **Existing**: the 20 different requests for any result that step M138 found left to the table because of the query's form, but for two: LU1's `other` (twenty alternatives, 23 inputs) and `NegFindTests.either`
   (a choice, as `chosen`). Most have choices.

`measure.py` has each query in Python with its answers. It checks them by trying all numbers up to 9.

## Ways

`show` is `#logic_neg_show`, `find` is `#logic_neg_find` of the base, `any` is the variant, and `find again` is `find` once more, to show how much two equal runs differ.

## Rules

- **Stop** and report first if an answer is wrong, if `any` loses an answer that `find` has, or if the kernel's verdict on evidence isn't the one worked out in Python.
- **Evidence**: each answer is put to every other input of the same query and changed in nine ways. An answer "yes" is judged by the query in Python. An answer "no" is judged by a replay of its derivation. Its rows
  are compared with the query in Python on all numbers up to 6.
- **Time**: one Lean process and nothing else running, all four ways in turn. Which is first changes. Three repeats, medians. The heartbeats are given too, as they don't depend on the computer.
- Each request where `any` is more than 100 ms slower than `find` is named.
- **Worth it** if `any` answers directly all requests of 1 and 2 but `boxes`, with less time in all than `find`, and the requests of 3 and 4 have no median loss above 100 ms.
- Budget: 30 minutes.

## Changes

- After a first run of the answers and the verdicts on c0e7d49f, evidence that names a requested value is refused for "any result". The kernel had accepted 16 such changes, since the statement didn't mention the value.
- Step M143A divided `NegFind` into parts. The variant now takes the place of its `problem`, and the rest is the command's program word for word. The requests, the ways and the rules are as they were. Everything was run
  again on 9a0837b0, and only that run is reported.
