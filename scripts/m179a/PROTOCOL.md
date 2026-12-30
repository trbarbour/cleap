# Step M179A: `#logic_neg_find` for one value of a query with choices, fixed before the run

`before` is the command of main 029a36c0, copied word for word (`Before.lean`). `now` is the command that searches each alternative for the requested value too. The limits, the search and the kernel's check are the same.

Seen while the files were written: the tests of the step. Step M179 asked the same requests with a private command, which went through the old command first. Its records are what this step is compared with, and its program had read every reply and found it right.

## Replies

1. **Step M179's 182 requests**: `before` must have the texts that it recorded for the old command, and `now` those of its private command.
2. **Steps M170's and M174's 877 requests**, and 3. **step M143A's 941 recorded requests**: `now` must have the texts that step M179 recorded for its private command.

## Times

The 182 requests: the command before, now, and before once more to show the noise. One Lean process, nothing else running, three repeats, which is first changes. Medians, and heartbeats.

## Rules

- **Stop** and tell Tim first if an answer is lost or a text differs from step M179's record, or if a request is more than 1 s slower. Tim was told of one that takes 2.7 s in place of 2.4 s.
- Each request more than 100 ms slower is named.
- No request may be slower than with step M179's private command for a reason of its own: the request is read once now, and not twice.
