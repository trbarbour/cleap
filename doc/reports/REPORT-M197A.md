# Report M197A: a result that is found late is still checked

This puts step M197's rule into `#logic_neg_find`, by Tim's choice "Change the command" of 31 December 2026 (19:36 UTC). Base: main d9903a84b. Rules fixed before the run: `scripts/m197a/PROTOCOL.md`. Records: `scripts/m197a/data`; tables: `scripts/m197a/summary.txt`.

## Result

A search can't be stopped. If it used up its part of the fast way's heartbeats and had found a result, nothing was left to check the result, and it was thrown away. This check may now use all that is left of the fast way, and never less than an equal part, as each search may. In 222 requests **34, 50 and 25 more are answered at 20,000, 10,000 and 5,000 thousand heartbeats, none is lost and none is wrong. At 50,000 and more, so also at the
default of 200,000, no reply changes.** The 64 requests that end differently at 20,000 take 51.3 s in place of 116.6 s.

## 1. What changed

- `M178Find.one`: the check runs in `withPart remaining n n`, as the joint check of "no result" does since step M193A.
- **A message is more exact.** If the check itself is stopped after such a search, the reason is "while what the search found was checked". It was "while the search ran", which was right as long as the search left nothing.
- `M186Policy.total_within`: **a bound for all that the fast way does with this rule**: its limit, an equal part for each piece of work but the first, and what the searches are over. It also covers the second reading of step M202A, which step M197's `run_within` doesn't, and it is reached (`M197Tests`).
- Step M181's private command has the same part, since it is meant to search like the command.

## 2. Replies

| Limit, thousand heartbeats | Answered before | Now | Gained |
| ---: | ---: | ---: | ---: |
| 200,000 (default) | 192 | 192 | 0 |
| 100,000 | 192 | 192 | 0 |
| 50,000 | 192 | 192 | 0 |
| 20,000 | 155 | 189 | 34 |
| 10,000 | 100 | 150 | 50 |
| 5,000 | 76 | 101 | 25 |

Every verdict is the one that step M197 recorded for its copy, and every text too, but for the reason of section 1 in 14 replies. `summary.txt` names each gain. Where the text is as before, the heartbeats are too: 5,934 million before and 5,937 now at the default limit. One request differs by 4.65% at 10,000, and none by more than 0.66% at another limit.

## 3. Times

One Lean process, nothing else running, medians of three, at 20,000: the 64 requests whose reply is another one take 51.3 s, and 116.6 s with the old rule in step M197's private copy. 61 are more than 100 ms faster, since the table isn't asked in vain, and **none is more than 100 ms slower**. Step M197 had one that was, `yes_4_0` at input 4, by 120 ms; it is 62 ms slower here.

Every other request does what it did before, with the same heartbeats (section 2).

## 4. Limits

- Only a query with choices has parts. Nothing changes for any other request: its search and its check share the fast way's limit.
- **An answer of the table can be lost, near the limit at which the table just manages.** If a found result's check fails, the table has one equal part less than before, at most an eighth of the whole limit with two alternatives and a thirty-second with eight. None of the 222 requests shows it. Step M212 looked for one and found two, after the measurement above: step M186's `held3` and `held0`, each with seven easy alternatives without a result. `held3` is
  answered by the table from about 11,000 with the old rule and from about 11,300 now, and `held0` from about 8,300 and 8,600. From 17,000 and 10,500 up the fast way answers both itself. The bound on it is `M186Policy.total_within`.
- Nothing new is trusted. The rule decides only whether the check is made, and the kernel checks what the message says.
