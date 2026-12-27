# Report: step CA26B (a known "exhausted" can get lost)

26 December 2026 · Claude for Timothy Barbour · Brief [CA26B](https://github.com/trbarbour/cleap/pull/975) · Builds on [CA19F](REPORT-CA19F.md), [CA20F](REPORT-CA20F.md) and [CA23Q](REPORT-CA23Q.md) · Trace [`doc/trace/CA26B.md`](../trace/CA26B.md) · Base `aa683e36` · Sources [`agda/clients/CA26B/`](../../agda/clients/CA26B), [`agda/test/refused/CA26B/`](../../agda/test/refused/CA26B), [`agda/ca26b/`](../../agda/ca26b)

## 1. Answer

**Yes. CA19F can know that a search is exhausted where the shorter list for the solver leaves it unknown.** Agda computes this for generated queries with solver budgets of 1, 2 and 3.

**Neither a larger budget nor the sum's keys as evidence prevents it.** An account in Python has a query for each budget from 1 to 7 (`run.py family`), and a formula says how to build the next one. With one kind of query only the evidence of all draws loses, with the other kind both do.

**One condition does prevent it, and it is only about the evidence.** If one way through the query's tree meets as many open keys as the evidence counts, `exhausted` is never lost. This is proved for every budget, fuel and order of the keys (`Right.never-lost`).

The answers and the settled outcome are right in every case.

It is a study in the verified core. Nothing that landed is changed, and nothing of CA25A or CA25B is used.

## 2. The smallest case

`nested` pays `x + x = 0`, where `x` asks for the key of `c` twice, and a draw `w` in front is used by nothing. Budget and fuel are 1.

| | CA19F | Shorter list, all draws | Shorter list, the sum's keys |
| --- | --- | --- | --- |
| Verdict | **exhausted** | **unknown** | exhausted |
| Nodes, skipped subtrees | 9, 0 | 6, 1 | 6, 1 |

All draws are two keys, and the fuel is one. The search still ends, because the key of `w` isn't in the tree. CA19F skips nothing, so it has seen the end itself. The shorter list refutes a branch one step earlier, skips it, and then needs evidence that it doesn't have.

With one step of the budget more, CA19F doesn't know the status either. With one unit of fuel more, everybody does.

## 3. Larger budgets

`spare` and `fork` pay `u + u + u + y + x = 1`, with `u = 0`. `x` is 3 after each of `n` choices and else 0, and `y` is 0 or 1. So only `y = 1`, `x = 0` pays. `spare` has an unused draw in front. `fork` has none, but the first 3 of `x` has a choice of its own that changes nothing.

| Budget | Choices n | Fuel | Keys | `spare`: all draws, the sum's | `fork`: all draws, the sum's |
| ---: | ---: | ---: | ---: | --- | --- |
| 2 | 5 | 6 | 7 | **lost**, kept | **lost, lost** |
| 3 | 16 | 17 | 18 | **lost**, kept | **lost, lost** |

**How it works.** Each place of `u` is a hint with `n` constraints and only one check, so the solver falls behind. After `y = 0` nothing can be paid, and the solver is told so by two constraints about the first key of its list. With the key of `y` in front the first of them clashes, and otherwise the second. If the last check of the longest way reaches exactly the first, only the shorter list refutes.

With p places before `x`, `y` counted, that is so for a budget of k if `k(p + n + 2) = pn + 2`. For `n = k + 1` it gives `p = k² + 3k - 2`. The two rows above are the solutions with `p = 4`. The formula was derived by hand, and tried for k from 1 to 7.

**Why the sum's keys don't help in `fork`.** The two sides of the first choice of `x` have different keys below them. The sum has seven keys for a budget of two, and no way meets more than six. So a fuel of six is enough for the search and not for the evidence.

## 4. The condition

Let `along w` be the number of open keys that a way `w` through the tree meets.

| Statement | Name in `Right` |
| --- | --- |
| A search that ends has fuel for every way | `has-the-fuel` |
| **If one way meets as many keys as the evidence counts, and the reference ends, the verdict is `exhausted`** | `complete` |
| So what CA19F knows to be exhausted stays known | `never-lost` |
| For CA23Q with any indexes, and for its verdict alone | `never-lost-indexed` |

**The solver doesn't occur in it.** It may skip whatever it likes. A user with closed arguments gives a way as a list of bits, and Agda counts.

**When it holds.** The sum's keys of `spare` meet it (`one-way`): any bit for `y`, then through all choices of `x`. The evidence of all draws can't meet it if a draw is unused. Neither kind meets it if a number has different keys on two sides of a choice. In both losing cases one key is missing (`one-short`).

**It is sufficient and not necessary.** `fork` with another budget or another `n` loses nothing (`other-budgets`, `other-shapes`), though the condition fails there too.

It says nothing about a lost "cut".

## 5. What was checked

- **The compiled clients against the account**, 17,379 requests for the four queries with budgets up to 5: all agree in the three verdicts, the settled outcome, the nodes and the skips. Only the cases above lose, each at its own budget.
- **The order.** `fork-first` draws `y` first, so both lists begin with the same key. It loses nothing in 5,761 requests.
- **A random search** over 60,000 guards and 511,434 requests, with up to three numbers and five keys: with a budget of 1, 101 are lost with all draws and 25 with the sum's keys. With budgets of 2 and 3 it finds none. **So a random search is no evidence that larger budgets are safe.** The cases above need a sum with many places.
- **Two refused files.** `NoSuchWay` claims the condition for an unused draw, and `LargerBudget` a kept verdict for `fork` with a budget of 2.

## 6. What this means for the shorter list by name

1. **The choice of evidence doesn't settle the matter.** Better evidence closes the gap for unused draws, and not for numbers like that of `fork`.
2. **A user who knows the numbers can use the condition.** Without it, an unknown status has to be settled.
3. Whether a list with CA19F's first key in front loses nothing is CA26O's question.

## 7. Limits

- **CA19F's programs only**: draws, then one test of a known target against a sum, then a pair of sums.
- That every budget has a losing query isn't a theorem. There are cases for 1 to 3 in Agda and for 1 to 7 in Python.
- For draws like `upTo` the condition isn't proved in general. For closed arguments Agda checks it.
- No time was measured.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca26b/roots.txt)`: exit 0.
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca26b/run.py check'`: about five minutes. `run.py family` and `run.py search` need no Agda.
- `python3 agda/caf3/gate.py inventory --base aa683e364f5bcb4fb99c9f21cb377e7c0590e88b`: passed.
- `agda/scripts/check.sh` runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged.
