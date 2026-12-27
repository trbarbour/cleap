# Report: step CA28B (the first solver budget that loses a status)

27 December 2026 · Claude for Timothy Barbour · Brief [CA28B](https://github.com/trbarbour/cleap/pull/1033) · Builds on [CA27C](REPORT-CA27C.md), [CA25A](REPORT-CA25A.md), [CA20F](REPORT-CA20F.md) and [CA19F](REPORT-CA19F.md) · Trace [`doc/trace/CA28B.md`](../trace/CA28B.md) · Base `bb8bc9c9` · Sources [`agda/clients/CA28B/`](../../agda/clients/CA28B), [`agda/test/refused/CA28B/`](../../agda/test/refused/CA28B), [`agda/ca28b/`](../../agda/ca28b)

## 1. Answer

**There is such a limit, it is computed from the query, and nothing changes above it.** So for a fixed query and fuel the first budget that loses a status can be found by trying a finite number of budgets.

- **The limit is the longest announcement:** the most constraints that one hint or decision gives the solver. If a check may look at that many, it always looks at all of them, and every larger budget makes the same report, field for field.
- **A second limit is cheaper.** It reads only the heights of the numbers in the sum, without a search, and is proved to be no less.
- **Two searches give the right answer for all budgets,** and so agree: one budget after the other, and halving. The claim that halving needs is CA27C's theorem, which has landed.
- **Halving asks fewer budgets but isn't always faster.** With a status that is never lost it takes 12 ms instead of 143. With one that is lost at budget 1 it takes 251 ms instead of 50, because it tries larger budgets first.

I propose no adoption. The study gives a way to find a budget for a query, and not a budget that is good for all.

## 2. The limit

A check of the solver looks at one constraint after the other, as many as its budget, and owes the rest. Later checks go on with what is owed.

| Statement | Name in `Limit` |
| --- | --- |
| A check with a budget of at least the length of its announcement owes nothing | `clear` |
| **Two budgets that aren't below the longest announcement make the same report** | `same-report` |
| A bound for all hints and decisions of the tree is a bound for the longest announcement | `longest-within` |
| **The limit from the heights is no less than the longest announcement** | `quick-is-enough` |

The limit from the heights is the larger of 2 and the sum of the heights. A hint gives at most one bit for each level of a number that is still to be read, and "nothing can help" takes two constraints.

The longest announcement depends on the fuel, because it goes through the ordinary search. That search isn't pruned, so it can be large. The limit from the heights doesn't depend on the fuel.

**The bound of the argument is sharp, and usually too high.** In 3,390 queries the first loss is never above the longest announcement. With CA19F's keys and evidence it is equal to it in 187 of 770 losses, and equal to the limit from the heights in 45. In the long case of section 4 it is at 52 with a longest announcement of 101.

## 3. The two searches

`knows k` says whether the reply with budget k tells the status. Both searches get only this function and a limit.

| Statement | Name |
| --- | --- |
| A status that is lost stays lost, for one list, one evidence and one fuel | `Right.falls`, from `CA27C.Ahead.smaller-dominates` |
| Budget 0 always knows the status | `Right.at-zero` |
| Nothing changes above either limit | `Right.stays` |
| **Each search gives `never` only if every budget knows, and `from j` only if exactly the budgets below j do** | `Search.scan-right`, `halve-right`; `Right.loss-right` |
| So all ways and both limits agree | `Right.same-loss` |
| **The budgets are those of `CA19F.Client`** | `Right.client-loss` |
| The same for CA20F's shorter list with any evidence, and CA25A's repaired list | `Right.shorter-loss`, `safe-loss` |

The answer holds for every budget, not only for those up to the limit.

Halving asks for the limit first. If the status is known there, it is never lost. Otherwise it halves the range, which takes d more questions, where d is the least number with limit ≤ 2^d (`Search.one-each`).

## 4. The cases of the brief

In `Controls`, checked by Agda. Each value is given by all three ways.

| Case | First loss | Longest announcement | From the heights |
| --- | --- | --- | --- |
| No loss: fuel for all keys | never | 3 | 4 |
| Loss at the limit: x + y + x = 2, fuel 1 | from 1 | 1 | 2 |
| Order of keys: x is drawn first, y comes first in the sum | from 3 for all draws, **from 2** for the sum's keys | 3 | 4 |
| The same with y drawn first | from 2 for both | | |
| Order repaired by one more key in front (CA25A) | from 3 | | |
| Other evidence, `wider 4 2 4 2`, fuel 6 | from 1 with all draws, never with the sum's | | |

Three refused files, each with an accepted neighbour:

- `StillKnown` claims that CA19F knows the status at the budget that loses it.
- `LowLimit` takes a limit that is one too low. Then the search says "never" and is wrong.
- `OrderForgotten` claims the same loss for both orders.

## 5. Work

Budgets that are asked, and calls of the pruned search as GHC counts them:

| Query | First loss | Limits | One by one | Halving | Halving, longest announcement |
| --- | --- | --- | --- | --- | --- |
| Late contradiction, 100 choices | 52 | 101, 102 | 53; 462 | 8; 49 | 8; 49 |
| The same with the sum's list | 51 | 101, 102 | 52; 456 | 8; 48 | 8; 48 |
| Large, lost at once | 1 | 20, 80 | 2; 17,378 | 8; 14,728 | 6; 12,220 |
| Large, never lost | never | 10, 40 | 41; 18,086 | 1; 379 | 1; 379 |
| Repeated keys, never lost | never | 20, 60 | 61; 20,145 | 1; 317 | 1; 317 |
| Loss at the limit | 1 | 1, 2 | 2; 13 | 2; 12 | 1; 6 |

The budgets are compared with a prediction. Every request gathers the solver's keys once.

## 6. Time and memory

Seven interleaved rounds after a warm-up. Median milliseconds, with about 5 for the start of the program:

| Query | One by one | Halving | Halving, longest announcement | Longest announcement alone |
| --- | --- | --- | --- | --- |
| Late contradiction, 100 choices | 140.7 | **58.7** | 59.8 | 12.2 |
| The same with the sum's list | 116.8 | **55.0** | 58.7 | 12.3 |
| Large, lost at once | **50.2** | 251.1 | 334.5 | 135.2 |
| Large, never lost | 142.6 | **12.3** | 22.7 | 18.6 |
| Repeated keys, never lost | 116.4 | **11.0** | 12.4 | 9.8 |
| Loss at the limit | 5.5 | 5.1 | 5.0 | 5.0 |

- **"Lost at once" is the bad case for halving.** It makes fewer calls of the pruned search and is five times slower. It allocates 841 MB instead of 66, so a call costs far more at the larger budgets it tries. I think that is because each check works through more constraints, but I haven't measured the budgets one by one.
- **The longest announcement doesn't pay here.** It is the lower limit, but finding it costs more than the questions it saves.
- **Memory** is the same for all ways, at most 2.3 MB live.

[`measured.txt`](../../agda/ca28b/measured.txt) has the ranges and allocations, and [`raw.csv`](../../agda/ca28b/raw.csv) every sample.

## 7. What was checked

- **183,060 replies of the compiled program** agree with an account in Python: 3,390 queries, three lists, three kinds of evidence, and six requests. One request prints what is known at every budget up to two above the limit. The account of one search is CA18B's. The limits are computed separately, the longest announcement without the hinted tree.
- With all draws as evidence, the sum's list and the list of all draws have another first loss in 17 of the queries. With one key more in front there is no difference.
- Eight malformed requests are refused.

## 8. Limits

- One query, one fuel. Another fuel can have another first loss, and nothing here compares them.
- One list of keys and one evidence for all budgets. Lists of different order aren't comparable (CA27A).
- "Known" means that the quick reply tells the status. After settling, every budget gives the same outcome.
- How many budgets are asked is proved for the halving itself. The nodes and the times are measured, not proved.
- No budget between the first loss and the limit is claimed to be cheap or dear. A search that doubles from below would treat an early loss better. It isn't built here.

## 9. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca28b/roots.txt)`: exit 0.
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca28b/run.py check'`: under five minutes. `run.py measure 7 <raw.csv>` takes about three, and `run.py table agda/ca28b/raw.csv` prints the recorded times.
- `python3 agda/caf3/gate.py inventory --base bb8bc9c925daff117bb503269861570213faa7c0`: passed.
- `agda/scripts/check.sh` runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. Times: an Intel Xeon at 2.10 GHz, nothing else running.
