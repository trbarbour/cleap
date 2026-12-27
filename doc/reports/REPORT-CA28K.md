# Report: step CA28K (checking one returned row at its number)

27 December 2026 · Claude for Timothy Barbour · Brief: CA28K in [`doc/TASK-AGDA-CA28.md`](../TASK-AGDA-CA28.md) · Builds on [CA13D](REPORT-CA13D.md), [CA24G](REPORT-CA24G.md) and [CA25M](REPORT-CA25M.md) · Trace [`doc/trace/CA28K.md`](../trace/CA28K.md) · Base `21913562038502df851c7ddf21934cee070b20b7` · Sources [`agda/clients/CA28K/`](../../agda/clients/CA28K), [`agda/test/refused/CA28K/`](../../agda/test/refused/CA28K), [`agda/ca28k/`](../../agda/ca28k)

## 1. Answer

**One row can be checked alone.** For the generated `change`, `x + 2 y = t`, someone claims that (x, y) is answer number `i` under a fuel. `Check.check` says yes exactly if that is true. It needs the query, the fuel, `i` and the pair. It makes no list, asks for no other row and remembers nothing.

**This is proved in both directions,** for every target, both bounds, every fuel, every number and every pair (`Right.Change.accepted`, `found`). It holds for any second coin worth 2 or more.

**A check takes at most 22 operations** (`Work.check-cost`).

| Row 500,000 of 1,000,001 | ms |
| --- | --- |
| Checked | 0.0022 |
| Looked up in the list that arithmetic makes | 63.5 |

## 2. The four tests

| Test | Refuses |
| --- | --- |
| `y` is the least number of coins plus `i` | a row at the wrong number |
| `x + 2 y = t` | a pair that isn't a payment |
| `x ≤ b` and `y ≤ c` | a payment outside the bounds |
| its price is within the fuel | a row that isn't paid for |

The least number of coins is what the ones can't pay, `t - b`, divided by 2 and rounded up. It doesn't depend on the fuel. The answers begin there and take one coin more each time, because the price never falls along the line (CA13D, CA24G). So a payment that the fuel pays for has all earlier ones before it, and its number is known from `y`.

`Check.fault` makes the same tests and names the first one that fails.

## 3. What a list of checked rows still doesn't say

**Rows that pass one by one, at the numbers `i`, `i + 1` and so on, are the next answers in order, each once** (`Right.range`). Nothing more is needed for that. A row twice in place of its neighbour fails, since a row has one number only (`one-number`).

Three things are still open then:

| Open | Why the rows can't tell | What settles it |
| --- | --- | --- |
| Whether answers are missing behind them | (4, 0) alone passes for `t = 4`, where two more follow (`rows-are-enough`) | one more check, of the only pair that could be next: `none-at` |
| The status | fuel 5 and fuel 6 give the same three rows, once cut and once complete (`same-rows`) | comparing `b + c` with the fuel |
| Whether this is the range that was asked for | an empty list passes at every number | the client has to name the start itself |

`check-reply` makes the first two of these tests as well. It says yes exactly for the answers from number `i` on, all of them, with the right status (`reply-right`, `reply-from`). All of this is about the claimed query and fuel. Whether they are the ones that the client meant is for the client to compare, as CA27K does with its labels.

## 4. Compiled

**Counted** ([`recorded.txt`](../../agda/ca28k/recorded.txt)): one row takes one check and no step along any list, at number 0 as at number 1,000. A reply of `n` rows takes `n + 1` checks.

**Measured**, median of seven rounds (range):

| Request | ms, with collections | Allocated MB |
| --- | --- | --- |
| One row at 500,000 of 1,000,001, checked | 0.0022 (0.0021-0.0032) | 0.0104 |
| The same, looked up in the arithmetic list | 63.5 (59.3-71.9) | 149 |
| One row at 15 of 31, checked | 0.0012 (0.0012-0.0013) | 0.0051 |
| The same, looked up in the arithmetic list | 0.0023 (0.0019-0.0028) | 0.0096 |
| The same, looked up in the generated search | 58.3 (49.2-59.8) | 111 |
| A reply of 100,001 rows, only counted | 6.93 (6.22-7.99) | 22.5 |
| The same, made and checked | 44.6 (41.3-52.9) | 68.9 |

The figures for one row include reading and printing the request. In the last two rows the difference, 38 ms, is for making the pairs and checking them, about 0.4 µs a row.

**A client that can compute this check could make the rows too.** For a single far row both are quick. What the check gives is a decision about data from elsewhere, and a reason for a refusal.

Live data: 0.05 MB for a check, 29 MB for the lookup in the long list ([`memory.txt`](../../agda/ca28k/memory.txt)).

## 5. How it was measured

- **Correctness first.** 406,503 compiled requests agree with a model in Python that tries all pairs within the bounds, prices each and puts them in order. 120,890 of them are rows: for 255 small lines every fuel up to one more than both bounds, every number up to two past the end, and every pair up to one past the bounds. The arithmetic list and the generated search gave the same verdicts.
- **Verdicts:** 1,140 right rows, 98,507 at a wrong number, 19,406 that aren't payments, 538 outside the bounds and 1,299 too dear.
- **Three simpler checks fail on this grid.** Without the number 3,092 wrong rows are taken, and without the price 1,299. Taking `i` itself for the number of coins takes 516 wrong rows and refuses 707 right ones.
- **Counts** come from a program of its own (`-O0 -fhpc`), one process for each request.
- **Times** come from GHC's runtime, with Agda's usual flags and `-rtsopts`: seven requests, in the opposite order in every second round, after a warm-up. Quick requests are repeated within one process, up to 5,000 times. The start of the process, 0.24 ms, isn't counted. Every output was compared. The limits of 60 s and 4 GB weren't reached, and nothing else of mine ran.
- Intel Xeon at 2.1 GHz with four processors. Samples in [`raw.csv`](../../agda/ca28k/raw.csv).

## 6. Cases

By `refl` in `Controls`, for `t = 4` with bounds 4 and 2, where fuel 5 gives (4, 0), (2, 1) and (0, 2):

| Claim | Verdict |
| --- | --- |
| Each row at its own number | right |
| (2, 1) as number 0 or 2 | wrong number |
| (2, 1) as number 1 under fuel 4 | too dear |
| (3, 1) as number 1 | wrong sum |
| (4, 0), (4, 0), (0, 2) as the whole list | refused; without the numbers it passes (`twice`, refused `TwiceInARow`) |

Also: a line that begins with two coins, a coin worth 3, no solution, a target of 0, and one row of a line of a million.

## 7. Limits

- **Equal worths aren't covered.** For `x + y = t` the cheapest answers are the two ends, and a row's number changes when more fuel comes. CA27L's `recognise` checks a whole slice there, by going through all rows.
- The check trusts its own query, bounds and fuel.
- In a reply the least number of coins is computed again for every row. That is four of the 22 operations.

## 8. Recommendation

**Use `check` where single rows of `change` come from elsewhere, and `check-reply` for a whole page.** For a page the count and the status have to be part of the test.

No decision of Tim's is needed for this step to land.

## 9. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca28k/run.py check'` compares and counts, in about 3 minutes. CI doesn't run it.
- The same with `measure 7 <file>` and `memory`; `python3 agda/ca28k/run.py table agda/ca28k/raw.csv` prints the table from the samples.
- `agda/caf2/run.sh roots $(grep '^clients' agda/ca28k/roots.txt)`: passed.
- `agda/scripts/check.sh` with `CLEAP_AGDA_BASE` set to the base commit. Its parts run in CI, and not here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. No holes or unresolved assumptions. Trusted besides: GHC, its counters, and the Python model.
