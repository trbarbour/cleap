# Step M190A: `#logic_neg_find` for a query with choices where an alternative isn't read, fixed before the run

`now` is the command that searches the alternatives it reads, also where another one isn't read. `before` is the same command, which gives such a query to the table (`Before.lean`). Both have steps M193A and M194A.

Seen while the files were written: the tests of the step. Step M190 asked the same requests with a private command, which read such a query twice. Its program had read every reply back and found it right.

## Replies

1. **Step M190's 267 requests**, both ways: each must end as in step M190's record, with the same answer from the search or from the table. The texts must be the same but for the words about a stopped search, which step M194A changed. Every text of the search is read back and
   compared with the truth, as in step M190.
2. **Steps M170's and M174's 877 requests**, and 3. **step M143A's 941 recorded requests**, both ways: only `unreadSide` may have another text.

## Times

Every third of the 267 requests: the command before, now, and before once more to show the noise. One Lean process, nothing else running, three repeats, which is first changes. Medians, and heartbeats. Step M190 timed all of them, so this only confirms its numbers for the
real command.

## Rules

- **Stop** and tell Tim first if an answer is lost, a reply is wrong, or a request is more than 2 s slower. Tim was told of up to 1.5 s.
- Each request more than 100 ms slower is named.
- Where the table is asked in the end, the median loss may not be above 100 ms, apart from the requests that were added after step M190's freeze. Tim was told of 70 to 90 ms.
