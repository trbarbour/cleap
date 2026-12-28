# Step M161: 1,024 bits for the last sum of `#logic_neg_find`, fixed before the run

Brief: `doc/TASK-LEAN-AFTER-1258.md`, M161. Tree: main be9e3a71. `Trial.lean` has a private copy of the command's body with other limits. No command changes.

**The sides.** `now`: the command's limits, 1,024 bits for a table, 128 for a sum of the rounds, 256 for the last sum. `last`: the same with 1,024 for the last sum. `again`: `now` once more, for the noise.

**Known before.** `M161Last.look_keeps`: the search call never loses an answer or turns it round. Step M155 measured the same limits on main before M143A: 59 in place of 57 of the 77 hard requests. For this plan the requests of `extra.in` and the values and totals below were asked once: nothing was lost, and seven values and four totals were answered directly.

## The requests

- **Step M143A's 941**, written by its program: 432 values of sums, 78 weeks, 333 of clients, 20 hard inputs, the 77 of step M135 (`digits:14`, `17` and `22` among them) and one more.
- **lost**: the six requests that lose their direct answer with 1,024 bits everywhere, `back:293` among them, and the one with two guards. **retry**: the three that only step M155's second search answers. **control**: the contradiction with 58 guards.
- **value**: whether the result is 7, for twelve of the 77. **total**, **even**: whether `a + b` is 10 or 11, for `2c·a = 2c·b + c` and `2c·a = 2c·b`, with c = 10⁷⁷, 10¹⁰⁰, 10¹⁵³.

## The runs

1. **Sweep.** Each request once with `now` and `last`, each on a thread of its own, three files at a time.
2. **Small limits.** 17 requests at 1,000 to 50,000 thousand heartbeats, where the fast way or the table stops at different stages.
3. **Quiet.** Five rounds of all three sides on an idle machine, the first side changing: every request whose words change, every one without an answer that takes a second or more, all of lost, retry and control, and `digits` 9, 14, 17, 22, `thick:9`, `purse:0`, `crowd:0`.

A line has the time of each stage, so the search, the check (reading the result, and the kernel) and the table are reported apart.

## The rules

- **No yes or no of `now` is lost or turned round by `last`**, in the sweep and at each small limit. All 119 known answers are right.
- Every request with other words is listed by its change. **A direct answer in other words is a surprise** and is explained: by `look_same` it needs a first half that ends at a last sum of more than 256 bits.
- Every median more than 100 ms higher is named, with its heartbeats, and with what `again` does. **None may do more work.** Tim's exception for `digits:17` isn't used.
- The kernel's check of each new direct answer is named if it takes over 100 ms.
- The change is worth recommending if these hold and at least one request that was open or stopped is settled.

**Expected.** Two more of the 77, about nine that no longer need the table, `retry` as before, and no difference for clients, weeks and sums.
