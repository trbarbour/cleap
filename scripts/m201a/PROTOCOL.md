# Protocol of step M201A

Written before any request was asked of the changed command.

1. **The reply.** `python3 scripts/m201a/check.py replies DIR` asks 3,774 requests of `#logic_neg_show`: step M184's without evidence for alternatives, and step M201's 1,755. With `(explaining)` each reply must be the reply without it, letter by letter, and then the text that step M184 or step M201 recorded. Those texts were compared with trying every case without Lean. One difference fails the step.
2. **The time.** `python3 scripts/m201a/check.py time DIR` runs alone. It asks 57 requests in five rounds: the 28 with a sum that step M201 timed, and every tenth of the 281 explained before. The median of five counts. Every explanation over 100 ms is named.
3. **Other text.** Requests that step M184 answered with an explanation or a reason keep that text (part of 1). The only replies of the older tests that may change are those about evidence of a sum.
