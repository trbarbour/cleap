# Step M161: 1,024 bits for the last sum of `#logic_neg_find`

Brief: `doc/TASK-LEAN-AFTER-1258.md`, M161 (PR 1314). Base: be9e3a71. Trace: `doc/trace/M161.md`. Plan, committed before the run: `scripts/m161/PROTOCOL.md` (a177d8a4).

The command refuses the last sum of a derivation if it has a number of more than 256 bits. The trial changes that one limit to 1,024, in a private copy of the command on main as it is after step M143A. No public command changes.

## 1. Result

**The longer last sum loses nothing and does no more work, in proof and in 1,078 pairs of runs.** Two of the 941 requests are settled that were not: 866 in place of 864. Nine more no longer need the table: 765 direct answers in place of 756.
The requests that are now answered directly take 0.05 to 0.14 s. Before they took 0.15 to 26 s.

**Why no answer can be lost is a theorem about the command's own call** (`look_keeps` in `Cleap/Bridge/M161Last.lean`): whatever `M144Stops.look` answers, it answers the same yes or no with a longer last sum. It has no premise about the request. The rounds don't use this limit, so the search does the same work.
`look_same` says more: the answer has the very same numbers, unless the first half ended at a last sum that was too long. The premise that the limit grows is needed (`shorter_loses` in `Cleap/Tests/M161Tests.lean`).

## 2. Every request once

| Requests | | Directly | By the table | Open | Stopped by Lean's limit |
| --- | --- | --: | --: | --: | --: |
| Step M143A's 941: yes or no | now | 756 | 108 | | |
| | last sum 1,024 | 765 | 101 | | |
| of these the 77 of step M135 and one more | now | 34 | 23 | 14 | 7 |
| | last sum 1,024 | 43 | 16 | 13 | 6 |
| 12 values of the 77 | now | 3 | 7 | 1 | 1 |
| | last sum 1,024 | 9 | 3 | 0 | 0 |
| 6 values of sums, `2c·a = 2c·b + c` | now | 0 | 6 | 0 | 0 |
| | last sum 1,024 | 4 | 2 | 0 | 0 |
| 6 values of sums, `2c·a = 2c·b` | both | 2 | 1 | 3 | 0 |

- **The rules of the plan hold.** No settled answer is lost or turned round, none of the direct answers has other words, and all 119 known answers are right on both sides. No request does more work by more than 10 thousand heartbeats.
- **Settled now:** `digits:14`, which was open, and `digits:22`, where both the search and the table came to their limits. Their values too (`the result is 7`).
- **Direct now, by the table before:** `twos` at 10⁷⁷, 10¹⁰⁰ and 10¹⁵³, `digits` 2, 3, 21 and 23, and eight of the added requests.
- **Unchanged:** clients, weeks, sums and the 20 hard inputs of step M143A, `digits:17`, and the values at 10¹⁵³, where a table is too long and not the last sum.

**The named controls.** The six requests that 1,024 bits everywhere lose, `back:293` among them, and the one with two guards keep their direct answers, in the same words. So does the contradiction with 58 guards. The three that only a second search answers (step M155) are open on both sides.

## 3. Small limits

17 requests at six limits of Lean, from 1,000 to 50,000 thousand heartbeats. Nothing is lost or turned round. In 19 of the 102 cases a double stop becomes a no, because the answer now comes before the table is asked. In 12 a no of the table becomes a direct one.

The double stops cover both phases. The fast way stopped at Lean's limit while the request was read, while the search ran and while its answer was checked, or at its own limits. The table then stopped while the definedness of the inputs was proved, while its round was read and while its reply was read.

## 4. Times

54 requests, five rounds on an idle machine, medians. `again` is the present command a second time, so it shows the noise. The unchanged control is `crowd` with 58 guards: 290, 275 and 275 ms (now, again, last sum 1,024).

| Direct now | ms, now | ms, last sum 1,024 | Of these, reading the result and the kernel's check, at most |
| --- | --: | --: | --: |
| `digits:14`, and its value | 19,237 and 26,007 | 135 and 132 | 71 |
| `digits:22`, and its value | 20,027 and 19,700 | 139 and 114 | 83 |
| `digits:23` | 19,128 | 111 | 59 |
| `twos` 10⁷⁷, 10¹⁰⁰, 10¹⁵³ | 617 to 632 | 53 to 56 | 24 |
| values of `twos` 10⁷⁷, 10¹⁰⁰ | 952 to 993 | 62 to 64 | 28 |
| totals at 10⁷⁷, 10¹⁰⁰ | 608 to 627 | 102 to 103 | 43 |
| `digits` 2, 3, 21, and the values of 2 and 3 | 152 to 228 | 58 to 98 | 53 |

- **Proof costs.** The search itself takes less than 1 ms each time. No check of a new direct answer reaches 100 ms.
- **Expensive misses do the same work**, to within 2 thousand heartbeats. Together the 54 medians take 429 s now, 421 s again and 315 s with the longer last sum.

**Medians more than 100 ms higher.** There are nine, and none does more work. All nine ask the table, which runs the same code on both sides:

| Request | ms: now, again, last sum 1,024 | Thousands of heartbeats, both sides |
| --- | --: | --: |
| `purse:2` | 5,507, 5,686, 5,657 | 47,138 |
| `purse:3` | 12,141, 12,165, 12,251 | 106,766 |
| `purse:9` | 4,491, 4,679, 4,613 | 37,765 and 37,766 |
| `thick:1` | 20,088, 20,193, 20,430 | 200,000, stopped by Lean |
| `thick:7` | 19,543, 19,806, 20,218 | 200,000, stopped by Lean |
| `thick:8` | 21,436, 21,334, 21,988 | 200,000, stopped by Lean |
| `thick:n119` | 23,315, 21,671, 23,827 | 200,000, stopped by Lean |
| `digits:4` | 19,471, 19,434, 19,921 | 138,007 |
| `digits:6` | 20,006, 18,641, 20,315 | 123,626 |

The present command against itself is more than 100 ms slower on seven requests, and it differs by up to 3.9 s (`digits:9`). So I read these nine as noise, on the evidence of equal heartbeats. The largest, 675 ms on `thick:7`, is 3%. Tim's exception for `digits:17` isn't used: 220, 213 and 225 ms, with the same work.

## 5. What I recommend

**Adopt 1,024 bits for the last sum only.** All rules of the plan hold, two requests are settled that were not, and no answer is given up for it.

The change itself isn't in this step. It is ready on a branch of its own and waits for Tim's choice among the three ways of step M155.

## 6. What was checked and what not

- `look_keeps` and `look_same` use only `propext` and `Quot.sound`.
- The theorem is about the search. That the whole command then settles at least as much rests on the runs, because Lean's heartbeats limit the reading and the kernel's check as well.
- `runs.jsonl.xz` has every run. `python3 summary.py tables` makes `recorded.txt` again.
- The first attempt at the quiet rounds was thrown away before any of its files was complete, because proofs of step M162 were being checked beside it. Later the rounds were paused between files, and a file that was stopped was run again from its start.

**First unmet obligation:** nothing here says how long a last sum can become. A sum above 1,024 bits is still refused.
