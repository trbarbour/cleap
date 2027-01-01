# Report: step CA38S (all evidence about one block, in CA37R's client)

1 January 2027 · Claude for Timothy Barbour · Brief: CA38S in [`doc/TASK-AGDA-CA38.md`](../TASK-AGDA-CA38.md) · Joins [CA38E](REPORT-CA38E.md), [CA38F](REPORT-CA38F.md) and [CA37R](REPORT-CA37R.md) · Trace [`doc/trace/CA38S.md`](../trace/CA38S.md) · Base `f697371cd8ec08bffc8e7313ce6dae9a54e5ce0b` · Sources [`agda/clients/CA38S/`](../../agda/clients/CA38S), [`agda/test/refused/CA38S/`](../../agda/test/refused/CA38S), [`agda/ca38s/`](../../agda/ca38s)

## 1. Answer

**The join is right, and it saves some work, but no time.** CA37R stops at the first five blocks that share a tuple. The new client gathers all such fives within a budget, and adds up those with one block in common.

| 1,114 open held-out families | CA37R, the first five | All evidence | No fours, no evidence | Direct counting alone |
| --- | --- | --- | --- | --- |
| Number known without a direct solve | 295 | 374 | 0 | 0 |
| Fours and direct solves | 54,921 | 50,642 | 63,542 | 63,595 |
| With pairs and triples | 103,562 | 99,283 | 112,183 | 63,595 |
| 200 of them, ms | 723 | 712 | 571 | 134 |

- Nothing is solved for the evidence. It saves 4,279 direct solves, 8% of them.
- The times of the first two columns overlap. The sum itself is most of the cost, and the solves that are saved are cheap.
- **Dense families gain almost nothing.** The sum without fives is so far off there that the evidence rarely changes a limit.
- **Direct counting alone stays the best way** to the exact number for these families, five times as fast or more. So this client isn't proposed for use.

**A five can't count twice.** That is proved for any budgets and any number of turns.

## 2. The client

One turn has four budgets: pairs and triples, certificates, fours, and direct solves.

1. The pairs and triples that the sum lacks are paid, as in CA36R.
2. If only fours are lacking, certificates from CA38F's stream go into CA38E's book.
3. If the book is empty, fours are paid, and then it goes on as in CA37R.
4. If the book has an entry, no four is paid. The best pivot's total goes into the lower limit. The rest is counted directly, region by region. Without a budget for that, the next turn goes on gathering where this one has stopped.

**The option to keep tightening.** Skipping the fours can leave wider limits, as CA37F found. Two ways stay open. With a budget of 0 for certificates the fours are paid. And any budget for direct solves goes on tightening from the limits that are there, until both are the number.

## 3. What is proved

For all blocks, every sound ledger and safe limits, all budgets and any number of turns. All names are in [`Right.agda`](../../agda/clients/CA38S/Right.agda) unless another module is given.

| Statement | Name |
| --- | --- |
| The number of the union is between the limits | `safe` |
| The limits are never wider than before | `within` |
| More evidence never lowers the lower limit | `more-evidence` |
| The book has one entry for five blocks, and each entry is certified | `one-entry-each` |
| To gather in two turns is the same as in one | `in-two-turns`, `Gather.in-parts` |
| Certificates that come again change no pivot's total, whatever came in between | `Gather.seen-again` |
| With enough direct solves both limits are the number | `enough-ends`; `change-ends` from a gathering state |
| Direct counting pays no more than its budgets | `no-more-than` |
| Once it counts directly, the sum and the book stay as they are | `stays` |

`evidence-safe` is the join itself. It takes CA38E's `may-be-added` into CA37R's `with-excess-right`, with entries that CA38F's `stream-right` certifies. No premise is left to the caller.

**Status.** An empty book is no claim that no five share a tuple. Gathering isn't an answer either: it has limits, and the next turn goes on.

## 4. Closed cases

[`Controls.agda`](../../agda/clients/CA38S/Controls.agda), with numbers written by hand.

- One tuple, six times. The sum without fives is 6 − 15 + 20 − 15 = −4. Six fives share the tuple, and each block is in five of them. The lower limit is −4 + 5 = 1, the number, without a four and without a direct solve. The first certificate alone gives −3, so the limit stays 0.
- To add all six entries would give 2. To add the same total twice would give 6. Both are wrong.
- 2 certificates, then 3, then the others: the same as in one turn.
- CA37E's chain has no certificate though five share a tuple. Its five fours are paid, and 26 solves give the number. With 25 the limits are 15 and 20.

## 5. Compared

[`run.py`](../../agda/ca38s/run.py) asks the compiled program. Each book is compared with a count of rows for each five and each two of its blocks. Each direct count is followed solve by solve by CA37G's account. The limits always contain the number, and the last turn always ends with it. [`recorded.txt`](../../agda/ca38s/recorded.txt) has everything.

**CA36R's 3,000 held-out families, 1,114 open.** All have 48,641 pairs and triples, except the last way.

| Way | Known without direct solves | Mean width then | Known with 40 solves | Fours | Direct solves for all numbers |
| --- | --- | --- | --- | --- | --- |
| CA37R, the first five | 295 | 2.48 | 459 | 2,189 | 52,732 |
| No certificates, so all fours | 208 | 2.53 | 423 | 17,324 | 56,207 |
| 1 certificate | 295 | 2.48 | 459 | 2,189 | 52,732 |
| 4 certificates | 325 | 2.42 | 481 | 2,189 | 51,107 |
| 16 certificates | 358 | 2.37 | 503 | 2,189 | 49,320 |
| All certificates | 374 | 2.34 | 516 | 2,189 | 48,453 |
| No fours, no evidence | 0 | 3.06 | 360 | 0 | 63,542 |
| Direct counting alone | 0 | 52.39 | 356 | 0 | 63,595 |

- One certificate gives exactly CA37R's limits and work, for each family.
- 64 certificates do as well as all of them.
- Against all fours, the limits before direct counting are wider for 50 families and narrower for 213. With one certificate they are wider for 50 and narrower for 119. Evidence only raises the lower limit, so it can't mend those 50, whose upper limit lacks the fours. Direct counting does.

**Dense families.** 400 new ones with another seed: 9 to 12 blocks on 5 or 6 bits, each with one or two conditions. 371 are open, and 370 have a certificate.

- With all evidence 3 numbers are known without a direct solve, with CA37R none. The direct solves go from 66,149 to 65,980.
- The book is large: 38,803 fives in all, about 105 for a family. Only 31 fours are paid, where paying them all needs 65,034.
- Why it helps so little: many fives, sixes and sevens share rows, and the sum without them is far too low. One pivot's fives make up for little of that.

**Family 311** has no five with a positive bound. Nine fours are paid and 63 direct solves, as in CA37R.

**Stop and go on.** 389 families give the same in several turns as in one. With small budgets each later turn has limits that are no wider, a book that is no smaller, and no more solves than its budget.

## 6. Inner work and cost

For 300 families together, 100 dense and 200 held-out ones:

| Way | Joins of two blocks | Conditions taken in | Numbers read by the scan | Notes in the book |
| --- | --- | --- | --- | --- |
| CA37R, the first five | 63,573 | 720,786 | 14,740 | 0 |
| No certificates | 77,764 | 969,239 | 0 | 0 |
| 16 certificates | 63,146 | 715,458 | 55,284 | 10,555 |
| All certificates | 62,889 | 711,952 | 66,656 | 2,460,783 |
| No fours, no evidence | 64,152 | 733,375 | 0 | 0 |
| Direct counting alone | 29,206 | 449,425 | 0 | 0 |

A note is one step along the book. The book is a list, so a full book of a dense family is expensive. 16 certificates avoid that.

Medians of seven rounds after a warm-up, in mixed order, on an idle machine with normal optimisation. The times are for a whole process with all numbers found. Starting and stopping takes 1.0 ms. [`times.txt`](../../agda/ca38s/times.txt) has all requests, and [`raw.csv`](../../agda/ca38s/raw.csv) the samples.

| Requests | CA37R | 16 certificates | All | All fours | No fours, no evidence | Direct alone |
| --- | --- | --- | --- | --- | --- | --- |
| 200 held-out families, ms | 723 (666–825) | 717 (686–854) | 712 (657–906) | 711 (683–748) | 571 (556–667) | 134 (128–141) |
| The same, MB allocated | 1,216 | 1,231 | 1,232 | 1,406 | 1,195 | 560 |
| 100 dense families, ms | 1,501 (1,490–1,606) | 1,592 (1,474–2,013) | 1,838 (1,741–2,072) | 1,843 (1,775–2,089) | 1,215 (1,143–1,652) | 254 (241–280) |
| The same, MB allocated | 2,406 | 2,444 | 2,835 | 3,767 | 2,292 | 1,056 |
| Family 311, five times, ms | 26 (21–28) | 24 (21–27) | 23 (23–27) | 21 (19–26) | 19 (18–21) | 7 (6–9) |
| 24 blocks in 16 regions, five times, ms | 7 (5–9) | 6 (5–7) | 7 (6–9) | 6 (5–6) | 7 (6–10) | 20 (14–22) |

- The sum is the cost, as CA37R found. Direct counting loses only where the ordinary limits already meet.
- **Live data** is at most 2.3 MB, and with evidence within 0.02 MB of CA37R's in each row. It is the most that a collection saw in one more run with `-G1 -A64k`.
- No run was stopped by a time limit.

## 7. Refused and broken copies

| Refused file | Claim | Passing neighbour |
| --- | --- | --- |
| `TwiceOver` | The totals of two turns with the same certificates are added up, and the limit is 1 | The second turn's own total gives 1 |
| `EveryEntry` | All entries are added up, and the limit is 1 | The best pivot gives 1 |
| `OneTooFew` | One direct solve too few, and the upper limit is the number | With all of them it is |

Eight planted faults, each in a copy, are refused by Agda: the place is forgotten between turns, the book begins again, each part begins at the first certificate, all entries are added, the evidence is lost when direct counting begins, named fives add one tuple, direct counting begins again in each turn, and the gathering doesn't go on.

## 8. Limits

- Only anchors of two are used. CA38F found that anchors of one add nothing to them here.
- The choice between fours and evidence is made once, when the first certificate comes. A client that pays fours and gathers evidence in turns isn't studied.
- The budget for certificates counts what is looked at, not the reading behind it.
- Inner work is counted by the compiler's coverage tool, not proved.
- `run.py` is run by hand. CI checks the modules and the refused files. The whole `agda/scripts/check.sh` runs in CI only.
- No assumption is left open.

**What could follow.** If the exact number is wanted, count directly first. The evidence is for a caller who wants good limits without solving. It gives 79 more exact numbers there than CA37R.

## 9. Commands

| Command, in `agda/` | Result |
| --- | --- |
| `bash caf2/run.sh roots $(cat ca38s/roots.txt)` | Accepted |
| `python3 -B caf3/gate.py inventory --base f697371c…` | Accepted |
| `nix-shell toolchain.nix --run 'python3 ca38s/run.py check'` | The recorded text |
| `nix-shell toolchain.nix --run 'python3 ca38s/run.py measure 7 ca38s/raw.csv'` | `times.txt` |
| `mypy --strict ca38s/run.py` | No issues |
