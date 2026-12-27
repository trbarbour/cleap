# Step M135: when the bounded finder misses, and what is left for today's search

Brief: `doc/TASK-LEAN-AFTER-1033.md`, M135 (PR 1147), **the part about the finder alone**. Base: main b19ded70. Trace: `doc/trace/M135.md`. Plan, fixed before the run: `scripts/m135/PROTOCOL.md`.

## 1. Result

**Misses that today's search answers do happen, with the limits that step LU2 chose.** The finder was asked 1,610 requests, all of the grammar it accepts. It answered 986 and missed 624. Today's table answers 310 of those 624, half of
them in under 0.4 ms. So a command that tries the finder first needs today's search after it.

**There is enough left for it.** The dearest miss used 6% of the heartbeats that Lean allows a command. With today's search on the same request, both together used at most 15%.

**A miss can be slow.** In the interpreter, as a command runs the finder, 23 of the 151 timed misses took more than a second, and the slowest 2.2 seconds. My plan allowed 5%, so this rule failed (section 5).

**One limit is too small.** The last sum of a derivation may have 256 bits. With 1,024 bits there are 92 more answers, none is lost, and the dearest request needs no more work. If the sums inside a round may have 1,024 bits too, the gain is 100. Both
are proposed for the new command. The proofs hold for any limits, so only the two numbers change.

**The known hard family is no longer hard.** The first finder needed 105 seconds for `2c·a = 2c·b + c` at `c = 100,000` before it stopped. The bounded one answers it in a tenth of a second, and every other tested `c` up to 10⁷⁶ + 1.

## 2. What is proved

`Cleap/Bridge/M135Miss.lean` reads a miss of the finder (`M92Joint.solve`) and doesn't change the finder. For all requests and limits:

| Theorem | Statement |
| --- | --- |
| `unnamed_closed` | A miss that names no limit says "nothing new follows". So no limit can stop the finder unseen |
| `spent_steps` | A miss makes at most twice the allowed steps |
| `spent_whole` | It makes at most the allowed steps if the first half refused no table |
| `spent_divisors` | It tries at most the allowed divisors, plus those kept for the second half |
| `spent_rounds` | It makes at most twice the allowed rounds |

So it always comes to an end, whether today's search has an answer or not. The factor 2 can't simply be dropped: `M135Tests.over` has a miss with four steps where three are allowed. The finder forgets the steps before a refused table
(found in step M104), so the second half may use them again. The bounds count steps, not time: a step costs more with more guards, more unknowns and longer numbers.

**There are misses that no limit causes.** `13a = 2b + 17c + 21` has solutions, but in both halves nothing new follows, and no limit is named (`M135Tests.closes`). More budget doesn't help there. None of the 1,610 requests of section 4 is
of this kind.

`Barrier` has one name for each limit, and keeps what the finder knew: which table and how many bits it needed, or which divisor of which guard was left out. The reply that the command reads (`Found`) has less. When a table was refused, for
example, it doesn't say that divisors were left out as well.

## 3. Each limit by itself

The kernel confirms these (`each_limit`, `each_length`, `divisor_needed`). One request with two unknowns has an answer with the usual limits, and any one of seven limits can prevent it. The limit is then named, and one more is enough.

| Limit | Usual | Stops at | Answers from |
| --- | --- | --- | --- |
| rounds | 8 | 1 | 2 |
| steps | 2,000 | 21 | 22 |
| facts | 60 | 4 | 5 |
| archive | 1,000 | 7 | 8 |
| table, bits | 1,024 | 11 | 12 |
| sums of a round, bits | 128 | 3 | 4 |
| last sum, bits | 256 | 3 | 4 |
| divisors (another request, three unknowns) | 1,000 | 3 | 4 |

Two more facts by kernel: at `c = 10⁷⁷` the finder misses because its last sum needs 257 bits, and today's table says "no" (`displaced`). And with 3 divisors, neither search answers `1 ≤ 5 (t - a - b) ≤ 4` (`neither`).

## 4. The usual limits on 1,610 requests

Seed 1350, not used before. "Today" is the table of step M39's tests, compiled, with 10 seconds for each request.

| Kind | Requests | Both | Finder alone | **Today alone** | Neither | What stops the finder |
| --- | --- | --- | --- | --- | --- | --- |
| `twos`: `2c·a = 2c·b + c` | 86 | 60 | 0 | **26** | 0 | from 10⁷⁷ the last sum, from 10¹⁵⁴ the tables |
| `strip`: `1 ≤ d (t - a - b) ≤ d - 1` | 24 | 0 | 14 | **0** | 10 | from `d` = 907 rounds and divisors |
| `purse`: one equation | 300 | 51 | 38 | **48** | 163 | facts, divisors, steps |
| `crowd`: many guards | 300 | 187 | 113 | **0** | 0 | |
| `circle`: differences | 300 | 300 | 0 | **0** | 0 | |
| `thick`: large coefficients | 300 | 45 | 107 | **31** | 117 | steps, divisors, facts |
| `digits`: up to 160 digits | 300 | 66 | 5 | **205** | 24 | tables 128, last sum 80 |
| All | 1,610 | 709 | 277 | **310** | 314 | |

The kinds were chosen to be hard for one search or the other. The shares say nothing about what users ask. The two never contradicted each other, and 1,273 different answers were checked on the original rows without Lean. No request failed or
ran out of time.

## 5. What a miss costs, and what remains

Of Lean's 200,000 thousand heartbeats, a miss used 1,792 in the median, 6,661 at 95% and 11,836 at most. Today's search needed at most 1,332 for the 310 requests that it alone answers. The dearest request for both together needed 28,543.

Time on an idle machine, one after another, for the first 60 requests of each random kind and both families:

| Misses | Timed | Compiled, median | Interpreted, median | Interpreted, most |
| --- | --- | --- | --- | --- |
| `twos` | 26 | 0.01 ms | 0.1 ms | 8 ms |
| `strip` | 10 | 31 ms | **194 ms** | 272 ms |
| `purse` | 44 | 72 ms | **650 ms** | 1,353 ms |
| `thick` | 31 | 385 ms | **1,100 ms** | 2,196 ms |
| `digits` | 40 | 0.1 ms | 0.4 ms | 352 ms |

So three kinds have a median delay above 100 ms before today's search can start: `strip`, `purse` and `thick`. Two of them are cases where today's search alone finds some answers.

The rules of the plan:

| Rule | Outcome |
| --- | --- |
| Nothing has to be reserved for today's search if a miss uses at most a tenth of the heartbeats | **Yes**, 6% |
| A miss is cheap enough to try first if 95% take less than a second in the interpreter | **No**, 1.37 seconds. I had expected yes |
| Another limit is proposed if it gains at least five, loses none, and the slowest request takes at most 1.2 times as long | **Yes** for the last sum (1,024 bits) and for the sums of a round (256 or 1,024 bits) |

**What follows from the "no".** Trying the finder first stays right for the answers: it alone has 277, and nothing it uses stops today's search. The price is up to about two seconds before a hard request gets its answer. Fewer steps would
shorten that: with 200, the dearest miss needs a sixth of the heartbeats, but 67 answers are lost and none gained. I don't propose it. Compiled, 95% of the misses take 0.52 seconds. By Tim's decision of 27 December (PR 1015) the command itself is measured
before a compiled finder is proposed, and that belongs to the second part.

## 6. One limit changed

| Change | Answers | Gained | Lost | Today alone | Dearest request, thousands of heartbeats |
| --- | --- | --- | --- | --- | --- |
| none | 986 | | | 310 | 11,836 |
| rounds 1 / 2 | 716 / 971 | 0 / 0 | 270 / 15 | 435 / 313 | 5,442 / 11,836 |
| steps 10 / 50 / 200 | 338 / 795 / 919 | 0 / 0 / 0 | 648 / 191 / 67 | 732 / 368 / 340 | 469 / 893 / 2,041 |
| facts 15 / 30 | 852 / 894 | 5 / 3 | 139 / 95 | 341 / 330 | 4,808 / 6,628 |
| facts 120 | 1,011 | 32 | 7 | 298 | 21,992 |
| archive 20 / 100 | 924 / 950 | 0 / 5 | 62 / 41 | 345 / 331 | 5,443 / 11,833 |
| divisors 0 / 10 / 100 | 908 / 925 / 967 | 3 / 5 / 7 | 81 / 66 / 26 | 346 / 342 / 320 | 10,124 / 9,994 / 10,273 |
| divisors 10,000 | 1,011 | 33 | 8 | 300 | 29,053 |
| table 128 / 256 bits | 855 / 948 | 0 / 0 | 131 / 38 | 380 / 345 | 12,069 / 13,407 |
| table 2,048 bits | 986 | 0 | 0 | 310 | 11,838 |
| sums of a round 64 bits | 978 | 0 | 8 | 314 | 11,832 |
| sums of a round 256 / 1,024 bits | 991 / 994 | 5 / 8 | 0 / 0 | 307 / 305 | 11,836 / 11,836 |
| last sum 64 bits | 885 | 0 | 101 | 369 | 11,836 |
| **last sum 1,024 bits** | **1,078** | **92** | **0** | **221** | **11,836** |
| **both sums 1,024 bits** | **1,086** | **100** | **0** | **216** | **11,836** |

- **More is not always better.** More facts or divisors gain answers in `purse` and lose others there, because other facts fill the table. This is the effect that step M106 found.
- **Larger tables alone gain nothing.** The requests that then pass the table stop at the last sum instead.
- The microseconds of these runs, in `recorded.txt`, were taken with several programs side by side. That is why the table has heartbeats. By either measure the third rule has the same outcome for the sums.

## 7. What this doesn't show

- **The command.** Whether `#logic_neg_find` turns every miss into today's answer, what reading the request adds, how long the kernel takes for the proof, and the work of all of it together. This is the second part of M135, once the
  command is in main. The time of both searches is added up here, not measured in one command.
- **A bound in time or heartbeats.** The theorems bound steps, divisors and rounds. The 6% is a measurement.
- **That counting changes nothing.** `counted` is the same finder with a counter in place of its notes. The program compared the replies on every request, but no theorem says that they agree.
- **Longer last sums in the kernel.** A derivation with a last sum of 1,024 bits was checked here by an independent program. How long the kernel takes belongs to the second part.
- First unmet obligation: a proved bound on the size of a table by the number of guards and unknowns, which would turn the bound on steps into one on work.

## 8. Running it again

`lake build`, then `scripts/m135/run.sh DIR` (25 minutes on four cores). The last part takes times, so nothing else should run. The output is in `scripts/m135/recorded.txt`. `scripts/m135/records.tsv` has every request with the reply for
each setting, or the limits in the way, and the work with the usual limits. `python3 scripts/m135/records.py read scripts/m135/records.tsv` counts them again. For the other settings it has no steps or times. The requests, points and
derivations are made again from the seed.

The number of rounds in `records.tsv` was counted once more after the run, because the first version left out the round in which a half ends (found in the review of PR 1163). In that second run every reply, limit, number of steps and
divisors, point and derivation was the same. No rounds are quoted in this report.
