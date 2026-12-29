# Step M181: the quick look before the search of `#logic_neg_find`, fixed before the run

Brief: `doc/TASK-LEAN-AFTER-1379.md`, M181. Base: main 792233c3 (#1437).

**The question:** step M173 found that a quick look for a solution pays for itself many times over in front of a finder that runs alone. Does it in the command, where reading the request and the kernel's check are most of the work?

`now` is `#logic_neg_find`, `new` is the private `#m181_find`: the same command, but before each search three greedy passes over the divided rows. If they end at a solution, it is checked as every answer of the command is. If that check fails or
meets a limit, the search follows. An attempt has a quarter of the fast way's budget, and the search then has its full one.

**Seen while this was written.** 24 requests, every 40th of the old ones, had been asked once in both ways. All old requests had been looked at by `looked`: the look sees a solution in 201 of 281 plain searches with one, in 190 of these the search's own
numbers, and the searches of all of them together take less than a second. **So I expect little to gain on the old requests.** No held-out request had been asked. Their file had been compiled, and Z3 had said how many have a result: 46 of 114.

## Requests

- **`combined`**: steps M170's and M174's 877. **`choices`**: step M178A's 74 without those that are among the 877.
- **`held`**: 28 queries with one list of guards and 10 with two alternatives, each at three inputs (`held.py`, seed 181). Drawn like step M173's set `strange`, so larger than the old ones: 3 to 7 unknowns, 5 to 12 guards.
- **`missed`**, not held out: the one stream of `strange` where the bounded finder ended without an answer and the look saw a solution, as a query, at two inputs. It shows whether the look can add an answer.
- **Step M143A's 941 recorded requests**, each once, for the replies and the heartbeats.

## Runs

`looked` and `sweep` and `pressed` with three processes, since only texts and heartbeats count there. `time`: one Lean process, nothing else running, now, new and now again, five turns, which is first changes. Medians. It covers every request
but the 941, so nothing has to be selected as "changed or expensive"; a request of the 941 with another text is named.

## Rules

- **Stop** and tell Tim first if a displayed number is wrong.
- **R1:** no settled answer is lost or turned round, in any set.
- **R2:** every held-out "has a result" is right by `held.py`, which reads the numbers from the text and doesn't use Lean.
- **R3:** at most 1.10 of the time now, for the requests with a result and for those without separately, for the old requests (`combined` and `choices`) and for `held`. Open ones are reported beside them.
- **R4:** each request that is more than 100 ms slower is named.
- **R5, pressure:** with limits from 500 to 50,000 thousand heartbeats in place of 200,000, no request that is answered now is without an answer. For the held-out requests where the look sees something, and the old ones where it sees other numbers
  than the search. *This may fail near a limit: a failed attempt takes a part of what the table could have used.*
- **R6, worth a proposal:** R1 to R4 hold, and it brings something that a user notices: an answer more in `held`, or at least 5% less time with a result in the old requests or in `held`.
- Replies with other numbers than now are counted and listed. They are as right as the old ones, but a recorded text changes.
- Budget: an hour for `time`.
