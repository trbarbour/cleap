# Step M186A: each alternative may use what is left, fixed before the run

`before` gives each alternative an equal part: step M186's private copy with `equal`, on this branch, so with step M182A's second search. `now` is `#logic_neg_find` with `M186Policy.remaining`. Only the search of a query with choices calls `withPart`, so
no other request is asked.

Seen while the files were written: the tests. `stuck3(5)` keeps its result now where 20,000 thousand heartbeats are used up in the third alternative.

## Replies

**Step M186's 95 queries** at 200,000 (the default), 100,000, 50,000, 20,000 and 10,000 heartbeats, before and now. Step M186 measured the policy in its copy, without the second search. Here the command itself is asked.

## Times

**Step M179's 182 requests about choices**: before, now, and before once more to show the noise. One Lean process, nothing else running, three repeats, which is first changes. Medians, and heartbeats.

## Rules

- **Stop** and tell Tim first if an answer is lost at any limit, if a reply is wrong, or if a request is more than 1 s slower. Tim was told that none is lost.
- Each gain, and each request more than 100 ms slower, is named.

## Changed after the run

Five of the 182 requests (`plain`) are about a query without a choice, which step M186's copy refuses. They are left out of the comparison, since such a query has no shares.
