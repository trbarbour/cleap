# Step M182A: a second search in `#logic_neg_find`, fixed before the run

`before` is the command of PR 1481 (589e81e0), copied word for word where it calls the search (`Before.lean`). `now` is the command with `M182Retry.look`: after a search that didn't try a division, and that ended neither at its steps nor at a table, a
small second search on the guards as written. This holds for each alternative of a query with choices too, which step M182 hadn't measured.

Seen while the files were written: the tests. Three of their queries with choices were open and now have no result.

## Replies

1. **877 requests of steps M170 and M174**, compared with step M179's record, and **941 of step M143A**, before and now.
2. **Step M182's 615 queries**: each text must be the one of step M182's private copy with the second search.
3. **Step M186's 95 queries with alternatives** at 200,000, 100,000 and 50,000 heartbeats, compared with its record.
4. **Step M179's 182 requests about choices**, before and now.

## Times

The 182 requests: the command before, now, and before once more to show the noise. One Lean process, nothing else running, three repeats, which is first changes. Medians, and heartbeats. Step M182 timed plain queries.

## Rules

- **Stop** and tell Tim first if an answer is lost at the default limit, if two answers contradict, or if a request is more than 1 s slower.
- Below the default limit each loss is named. Tim was told that some are lost at 5,000 heartbeats and less.
- Each request more than 100 ms slower is named.
