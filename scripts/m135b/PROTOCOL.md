# Step M135, second part: misses inside `#logic_neg_find`, fixed before the run

Brief: `doc/TASK-LEAN-AFTER-1033.md`, M135. The part about the finder alone is `scripts/m135`. Tree: main 2d490bf5, which has the command (PR 1154).

Before this was written, five requests had run, to try the program: `twos` at 10⁵, `strip` at 5 and 1009, and one `purse` and one `thick` from seed 7. They took up to ten seconds each by today's table, which sets the size of the sample below. They also showed that
`#logic_neg_find` can have the table's reply under a small heartbeat limit where `#logic_neg_show` stops. The cause was found before the run: both have the checked reply, and `#logic_neg_show` reads the names of the unknowns after it, when the
kernel's check has already used up the limit. `#logic_neg_find` reads them first.

**The question:** what does a miss cost in the command itself, is anything lost, what is left for the table, and how long does the kernel take for derivations with long sums?

## The requests

Written as queries by `queries.py`, with one `atom!(left ≤ right)` for each guard, the first unknown as the result, no input, any result asked for, and the table `guardAtom, letFree, guardsClash, freeN`.

- `twos`, `2c·a = 2c·b + c`: `c` = 1, 99,999, 100,000, 100,001, and 10ᵏ for `k` = 20, 38, 60, 76, 77, 100, 153, 154, 200, 307, 308.
- `strip`, `1 ≤ d (t - a - b) ≤ d - 1`: `d` = 5, 97, 809, 907, 1009, 10007.
- From seed 1351 of `scripts/m135/asked.py`, not used before: the first 12 `purse`, 12 `thick`, 24 `digits`, 4 `crowd`, 4 `circle`.

## The runs

One after another in one process, on an idle machine. For each request:

1. `m135_stages`: the functions of `NegFind.direct` one by one, without a heartbeat limit: reading, then for each of six settings the search, the statement and the kernel's check, then the table's reply as `NegFind.reply` gets it. The settings are
   the command's own (`usual`), both sums at 1,024 bits (`long`), and four tiny budgets: 10 steps, no divisors, 15 facts, 128 bits for the tables.
2. `#logic_neg_find` and `#logic_neg_show` as they are, with Lean's usual limit of 200,000 and with 20,000 and 10,000. Which one is first changes from request to request.

And the 26 weeks of step LU1 with four times the hours, where `#logic_neg_show` stops 12 times at Lean's limit: `NegFind.reply` with no rounds allowed, so that the table is always asked, beside `#logic_neg_show`.

**Changed during the run:** first `m135_stages` had no heartbeat limit for the table either. The first two `thick` requests then took 63 and 101 seconds there, and the third didn't end within five minutes. Since then the table has the usual limit there. The run was
stopped and went on from the file with the first `thick` request. In the files before it no table had used more than 115,000 thousand heartbeats, so the limit makes no difference there. Nothing else was changed, and no rule.

## The rules

- **Nothing is lost** if, with the usual limit, `#logic_neg_find` says yes or no wherever `#logic_neg_show` does, they never contradict each other, and no command ends in an error.
- **Each miss names its cause**: a reply by the table begins with a reason, for every request that the first way doesn't answer.
- Each kind whose median is more than 100 ms above `#logic_neg_show`'s is named.
- **Longer sums are cheap enough for the kernel** if its slowest check with `long` takes less than a second, and less than twice as long as the slowest with `usual`.
- With the smaller limits, each request that `#logic_neg_show` answers and `#logic_neg_find` doesn't is named.

**Expected:** nothing is lost with the usual limit. `purse` and `thick` are slower. The kernel takes less than 100 ms for long sums. With 10,000 some `thick` requests are lost, since the search doesn't stop at its share of the heartbeats. Some weeks get
an answer from the same table once the names are read first.
