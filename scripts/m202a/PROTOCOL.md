# Step M202A: `#logic_neg_find` for names that have unknowns of their own, fixed before the run

`now` is the command. It reads and searches a query as before, and only if the query is still undecided reads it once more with the unknowns, guards and choices of its names in front. `before` is the same command without this second reading (`Before.lean`).

Seen while the files were written: the tests of the step, and two older tests whose replies changed from open to a result (`M178Tests.inner`, `M190Tests.hidden`). Step M202 asked the same requests with a private command, which moved first and searched once.

## Replies

1. **Step M202's 187 requests**, both ways: each must end as in step M202's record. Every text of the search is read back and compared with the truth, as in step M202. The witness may be another one, since the alternatives that are read as they were written come first now.
2. **Steps M170's and M174's 877 requests**, and 3. **step M143A's 941 recorded requests**, both ways: a request with another text is named.

## Times

All 187: the command before, now, and before once more to show the noise. One Lean process, nothing else running, three repeats, which is first changes. Medians, and heartbeats.

## Rules

- **Stop** and tell Tim first if an answer is lost, a reply is wrong, or the median loss where the command had an answer already is above 20 ms: Tim was told that such queries should keep their speed.
- Each request more than 100 ms slower (median) is named. Tim was told of ten, by 103 to 227 ms.
