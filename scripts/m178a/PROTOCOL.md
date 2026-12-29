# Step M178A: `#logic_neg_find` for queries with choices, fixed before the run

`before` is the command of PR 1435 (88ef1048), copied word for word (`Before.lean`). `now` is the command with a search for each alternative of a query with choices. The limits, the search and the kernel's check are the same.

Seen while the files were written: the tests of the step. No request below had been asked with the new command.

## Replies

1. **Steps M170's and M174's 877 requests.** Each text must be the one that step M170A recorded, but for queries with a choice. Those that differ are listed.
2. **Step M143A's 941 recorded requests**, before and now. All that differ are listed.

## Times

`time`: 74 requests about queries with choices: step M178's 44, four of the tests with searches that stop, and the 26 of step M174's record that went to the table because of the query's form. The command before, now, and before once
more to show the noise. One Lean process, nothing else running, three repeats, which is first changes. Medians, and heartbeats.

## Rules

- **Stop** and tell Tim first if an answer is wrong or lost, if a reply about step M178's queries has a wrong text (its `measure.py` reads each alternative's numbers and guards), or if a request is more than 1 s slower. Tim was told of 0.11 to 0.52 s.
- Each request more than 100 ms slower is named.
- A reply of a query without a choice mustn't change at all.
