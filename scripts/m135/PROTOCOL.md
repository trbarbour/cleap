# Step M135: what is measured, fixed before the run on the held-out requests

Brief: `doc/TASK-LEAN-AFTER-1033.md`, M135, the part about the finder alone. Tree: main b19ded70 with `Cleap/Bridge/M135Miss.lean`. Before this was written, 60 requests of each random kind from seed 1 and
both families had run with step LU2's limits, and 8 of each kind with all settings below, to try the scripts. That gave the expectations. No request of seed 1350 had been made. The families are the same in the trial
and in the run, so they are no test of the expectations.

**The question:** when does the bounded finder that step LU2 calls miss an eligible request, how much does a miss cost, and is there enough left for today's search after it?

**Not measured here:** the command itself, reading the request, the kernel's check, and the time that both searches take together there. That waits for `#logic_neg_find`.

## The requests

`asked.py DIR 1350 300`. Each is a term of the grammar that the finder accepts (step M39's `eligible`), without inputs, asked for any result.

| Kind | What |
| --- | --- |
| `twos` | `2c·a = 2c·b + c`, step M39's family: 86 values of `c` from 1 to 10⁴⁰⁰, each power of ten with its successor. No solution |
| `strip` | `1 ≤ d (t - a - b) ≤ d - 1`, step M106's family, for 24 primes `d` from 2 to 10⁹ + 7. No solution |
| `purse` | one equation with 4 to 12 positive coefficients up to 2000 |
| `crowd` | 20 to 50 guards, small coefficients |
| `circle` | differences around a circle of 15 to 30 unknowns |
| `thick` | 6 to 12 unknowns, 8 to 20 guards, coefficients up to 1000 |
| `digits` | 2 to 5 unknowns, numbers of up to 160 digits |

## The searches

- **The finder** with step LU2's limits, and with one limit changed at a time: `rounds` 1, 2; `steps` 10, 50, 200; `facts` 15, 30, 120; `archive` 20, 100; `divisors` 0, 10, 100, 10,000; `table` 128, 256, 2,048 bits;
  `sums` (of the rounds) 64, 256, 1,024 bits; `final` 64, 1,024 bits. And `sums` and `final` both at 1,024 bits.
- **Today's search**, compiled, with the table of step M39's tests, in a process of its own with 10 s for each request.

## The measures

1. Every derivation is worked out again without Lean, and every point is put into the rows. The two searches may not contradict each other. The program itself stops if a reply changes when the steps are counted, if
   a proved bound is passed, or if a miss names no barrier while the reply says more than "nothing new".
2. Answers, and misses by barrier, for each limit.
3. **Eligible misses that today's search answers.** A command that asked the finder alone would lose them. And requests that neither answers.
4. The work of a miss: steps, divisors, rounds, heartbeats and time. Heartbeats are what Lean's limit of 200,000 thousand counts, and the two searches of a command share it. Time is measured compiled, and in the
   interpreter, as a command runs it, on the first 60 of each random kind and on both families, one after another on an idle machine.

## The rules

- **No part has to be reserved for today's search** if no miss here uses more than a tenth of Lean's heartbeats, with the usual limits.
- **A miss is cheap enough to try first** if 95% of the misses take less than a second in the interpreter.
- **Another limit is proposed** if it has at least five more answers than the usual one, loses none, and the slowest request takes at most 1.2 times as long.

**Expected:** `twos` is answered up to 76 digits. `strip` is missed for `d` from about 900 on, by both searches. `purse` and `thick` miss by steps and facts, and some of their misses are answered by today's search. Most
misses in `digits` are due to the last sum and the tables, and today's search answers most of them. All three rules say yes, the third for the last sum.
