# Protocol of step M226A

Written after the first 1,912 replies of `new` had come and before they were judged, and before every other run. `#logic_neg_find` itself is asked. The truths don't use Lean.

1. `check.py replies DIR`: what `scripts/m217a/check.py new DIR` and `plain DIR` have asked, against the records from before this step. A reply may differ only if the query matches on a number and the record left something open or had the table's answer. Each reply that differs is judged by the truth of steps M202 and M211: the result, "no result", and the numbers of the line about the input. **One fault, or one answer that is lost, fails the step.**
2. `scripts/m217a/check.py lines DIR`: step M198A's 2,089 lines. Its queries match on no number, so each has to be the same.
3. `scripts/m226/measure.py before SEED 40 DIR` and `judge`: generated queries through the public `#logic_graph`. Seeds 13 and 14 are step M226's, which were 15 of 200 answered for seed 13 at that step. **Seed 15 was never drawn before.** No fault, and every query with at most eight cases has an answer to every request.
4. `scripts/m217a/check.py time DIR BEFORE`: step M217's sample and its eight requests. `BEFORE` is a built checkout of step M226's branch, where the command is that of main. One process at a time and nothing else running; before, after, after, before.
5. `check.py time DIR BEFORE`: in the same order, 12 generated queries of seed 13 (`match`), and five queries where the cases are made in vain (`vain`): a recursion that no reader reads, beside a `match` and alone, and a query with sixteen cases.
6. Every request that is more than 100 ms slower is named, and asked again in eight processes (`check.py again DIR BEFORE KEY ...`), since two processes of the same code differ by that much in some requests (step M217). Tim sees each that stays slower, before this lands.

## Added after the first run

Seed 15 found a fault in item 3: `q15_8` and `q15_25` stayed open with six and five cases. After a choice the alternatives weren't looked at again, so a name that only one of them needs kept its `match`. `M226Number.cases` was changed. So everything was asked again with the changed command, and **seed 16, never drawn before, takes the place of seed 15** as the unseen one.
