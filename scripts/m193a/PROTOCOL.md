# Step M193A: the final check of "no result" is one more part, fixed before the run

`#logic_neg_find` gives the joint check `withPart remaining n n` now, the rule that each alternative has. Before, it had what was left. `before` is step M193's private copy with `rest`, whose replies were the command's in every run of that step. Only a query with choices has a joint check, so no other request is asked.

Seen while the files were written: the tests, and step M193's results for its copy.

## Replies

Step M193's 149 requests at 200,000 (the default), 100,000, 50,000, 20,000, 10,000 and 5,000 thousand heartbeats, asked of the command itself. They are compared with that step's records: `before` is its `command`, and the reply expected now is its `part`, letter for letter.

## Times

Step M193's 77 timed requests at 200,000 and 20,000: `before` by the copy, `now` by the command. One Lean process, nothing else running, three repeats, which is first changes. Medians.

## Rules

- **Stop** and tell Tim first if an answer is lost at any limit, if a reply is wrong, or if a reply isn't the one that step M193 recorded for its copy. Tim was told that none is lost and that nothing changes at the default limit.
- Each gain, and each request more than 100 ms slower, is named.

## Changed before the first time was read

One repeat of all 77 requests takes more than eight minutes, nearly all of it for the declarations. Where the joint check wasn't stopped, the command does what it did before. So only the requests are timed whose joint check was stopped at 20,000, at that limit, and for the others the heartbeats of the replies are compared with step M193's records. That step timed the same rule in its copy for all 77.
