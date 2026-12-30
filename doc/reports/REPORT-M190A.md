# Report M190A: `#logic_neg_find` searches around an alternative that it can't read

This puts step M190 into `#logic_neg_find`, by Tim's choice "Teach the command" of 30 December 2026 (14:46 UTC). Base: steps M193A and M194A (PRs 1565 and 1567). Rules fixed before the run: `scripts/m190a/PROTOCOL.md`. Records: `scripts/m190a/data`; tables: `scripts/m190a/summary.txt`.

## Result

Where one alternative of a query can't be read, such as one whose result is a `match`, the command now searches the others. Of 267 requests about such queries **24 more are answered, none is lost and none is wrong**. A reply that the search finds takes 120 ms in place of 403
(medians). A reply that stays open takes about 60 ms longer.

## 1. What changed

- `M178Find.readWays` keeps the alternatives in their order, with `none` for one that isn't read. Any result and one value share it. If none is read, or there are more than eight, the table is asked at once, as before.
- `M178Find.search` passes over such an alternative. It takes no part of the time, and the message says that it is open. "No result" needs evidence against every alternative, so it is never said then, and the kernel would refuse it (`M190Ways.unread_any`, `unread_value`).
- **Nothing new is trusted.** A result of one alternative is a result of the query (`M190Ways.into`), and the statement that the kernel checks is the one of steps M178A and M179A.
- Steps M181's, M186's and M193's private copies of the search follow. The private `#m190_find` is gone.

## 2. Replies

| Requests | Number | Outcome |
| --- | --- | --- |
| step M190's | 267 | 102 results by the search that the table gave before, 24 new ones, 141 end as before |
| recorded, steps M170 and M174 | 877 | only `unreadSide` has another text, with the same answer |
| recorded, step M143A | 941 | the same |

Each of the 267 ends as with step M190's private command. Six texts differ from its record, all in the words about a stopped search, which step M194A changed. All 258 texts of the search were read back and are right. The guides print what they did before
(`scripts/lu8/session.py run`, 122 replies).

## 3. Times

Every third of the 267 requests, medians of three quiet repeats, before and now. 86 of the 89 are in the table; the others are controls.

| How the request ends now | Requests | ms before | now | before again | loss of one request, median |
| --- | --- | --- | --- | --- | --- |
| a result, by the search | 40 | 403 | 120 | 438 | -291 |
| the same, added after step M190's freeze | 6 | 1,387 | 275 | 1,420 | -997 |
| no result, by the table | 2 | 561 | 630 | 584 | 69 |
| open | 36 | 758 | 795 | 732 | 57 |
| the same, added after step M190's freeze | 2 | 1,651 | 1,871 | 1,567 | 220 |

- **All 89 together** take 41.7 s in place of 60.4.
- **Ten are more than 100 ms slower**, 233 at most (`shared MT(2)`). `summary.txt` names them. The command differs from itself by up to 228 ms in these runs.
- **Where a search stops at its limits** the loss is larger. Every third request leaves these out, so the six of them were timed after the run: 0.2 to 0.5 s for five, on replies of 2.4 to 4.4 s, and nothing measurable for one. Step M190 had seen up to 1.5 s, and Tim was told of that.

The recorded requests take the same heartbeats, to within 0.05%.

## 4. Limits

- Evidence in two parts isn't put together: the search for one alternative and the table for another (`M190Tests.shared`).
- `(changing := x)` says nothing about such a query where it has no result, since only the table can say that.
- More than eight alternatives still go to the table.
