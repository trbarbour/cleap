# Report M193A: time for the final check of "no result"

This puts step M193's reserve into `#logic_neg_find`, by Tim's choice "Add it" of 30 December 2026 (14:41 UTC). Base: main d87f6f04e. Rules fixed before the run: `scripts/m193a/PROTOCOL.md`. Records: `scripts/m193a/data`; tables: `scripts/m193a/summary.txt`.

## Result

If each alternative of a query has a contradiction, the kernel checks them all at once, and only then "no result" is said. This check may now use all that is left of the fast way's heartbeats, and never less than an equal part, as each alternative may. In 149 requests **no reply changes at the default limit, none is lost at any of six limits, and each reply is
the one that step M193 recorded for its copy**.
The 13 requests that gain an answer at 20,000 take 23.9 s instead of 31.5 s, since the table isn't asked in vain.

## 1. What changed

- One line in `M178Find.search`: the joint check runs in `withPart remaining n n`, as one more part after the n alternatives.
- `M186Policy.remaining_with_check`: where no part exceeds what it may use, all parts together use at most two and a half times the limit of the fast way, which is five eighths of the whole limit. What a search uses beyond its part comes on top (`M193Final.total_within`).
- Step M181's private command has the same line, since it is meant to search like the command.
- **With heartbeats used up in a search, "no result" was dropped before and is the reply now** (`M193Tests`, `outcomes command`). An interruption still reaches the user in every part.

## 2. Replies

| Limit, thousand heartbeats | Answered before | Now | Gained |
| ---: | ---: | ---: | --- |
| 200,000 (default) | 129 | 129 | |
| 100,000 | 128 | 129 | `no_8_01234567` |
| 50,000 | 126 | 129 | the same, `no_2_01`, `no_4_0123` |
| 20,000 | 100 | 113 | 13 |
| 10,000 | 72 | 85 | 13 |
| 5,000 | 22 | 74 | 52 |

`scripts/m193a/summary.txt` names every gain. Without a limit there is no share, so nothing changes, and step M193 has those runs.

## 3. Times

One Lean process, nothing else running, medians of three. The 13 requests that gain an answer at 20,000 take 23.9 s, and 31.5 s with the old rule. Ten are more than 100 ms faster. **Two are slower, and both get an answer now**: `no_4_0123` 2,566 to 3,041 ms and `no_2_01` 2,291 to 2,596 ms.

Every other request does what it did before. Where the text is the same, the heartbeats are too: 4,132 million before and 4,133 now at the default limit, and the same sums at the other five. One request differs by 0.98% at the default limit, and none by more than 0.03% elsewhere. Step M193 timed the same rule in its copy for all 77 requests, and nothing was slower at the default
limit.

## 4. Limits

- Only a query with choices has a joint check. Nothing changes for any other request.
- **A solution that an alternative finds after using up its part is still dropped** (step M193, section 5). That is another question.
- Nothing new is trusted. The rule decides only whether the check is made, and the kernel checks what the message says.
