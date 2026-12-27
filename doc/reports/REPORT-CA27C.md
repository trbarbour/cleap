# Report: step CA27C (combining two solver budgets)

27 December 2026 · Claude for Timothy Barbour · Brief [CA27C](https://github.com/trbarbour/cleap/pull/1016) · Builds on [CA19F](REPORT-CA19F.md), [CA22L](REPORT-CA22L.md) and [CA24P](REPORT-CA24P.md) · Trace [`doc/trace/CA27C.md`](../trace/CA27C.md) · Base `d4b040b4` · Sources [`agda/clients/CA27C/`](../../agda/clients/CA27C), [`agda/test/refused/CA27C/`](../../agda/test/refused/CA27C), [`agda/ca27c/`](../../agda/ca27c)

## 1. Answer

**Combining two budgets never tells more than the smaller budget alone.** With one list of keys and one fuel, a larger solver budget never knows a status that a smaller one leaves unknown. This is proved for CA19F's client, for every query it can take, and for CA20F's shorter list with each kind of evidence.

**The larger budget wins in work, not in knowledge.** It never visits more nodes. It can look at more constraints or at fewer.

So a combiner is right, and it isn't worth having:

- **The smaller budget first** is pointless. If it doesn't tell, the larger one doesn't either.
- **The larger budget first** is the only order with a use. It tells what the smaller one tells, and is often cheaper. If only the smaller tells, both are paid.
- **One search with both budgets** visits least, and may tell less than either.
- If a status is needed, CA19F's own `ask` with the larger budget always has it. In the case where only the smaller budget told, that took 14.0 ms, against 14.8 ms for the smaller alone and 18.7 ms for the larger followed by the smaller.

It is a study in the verified core. Nothing that landed is changed, and I don't propose to adopt a combiner.

## 2. Why a larger budget knows less

A client knows a status in two ways. It has seen a cut, or every skipped subtree had fuel for its open keys. By CA22L the second test gives the same result at every skipped subtree as at the root. It depends on the list, the fuel and the evidence, and not on the solver's budget.

That leaves two other events that a budget can change, and both favour the smaller one:

- **Seeing a cut.** The larger budget walks a part of what the smaller one walks. What it sees, the smaller sees.
- **Skipping nothing.** Then the search was the ordinary one and its status is known. If the larger budget skips nothing, the smaller skips nothing.

The reason for both is that the solver takes its constraints in one order. The larger budget has always looked at least as far along the same list. A contradiction that the smaller one meets, the larger one has met already.

## 3. What is proved

| Statement | Name |
| --- | --- |
| For any tree with hints and `k ≤ l`: a cut seen with `l` is seen with `k`; if `l` skips nothing, neither does `k`; `l` visits no more | `Ahead.smaller-dominates` |
| **What CA19F's client knows with `l`, it knows with `k`** | `Right.smaller-knows` |
| **The same for the shorter list, with each evidence** | `Right.shorter-knows` |
| **The combined status is the smaller budget's, in either order** | `Right.small-first`, `large-first` |
| After a smaller budget that doesn't tell, the larger one doesn't tell | `Right.second-is-wasted` |
| Two known statuses for one fuel are equal | `Use.no-conflict` |
| Every way gives the ordinary list, in its order, once | `Right.same-lists` |
| One search with `k + l` knows no more than `k` or `l`, and visits no more | `Right.single-knows-less`, `single-visits-less` |
| Stopping early visits no more than asking both | `Right.early-is-less` |
| Smaller first visits at least what the smaller alone visits | `Right.small-first-is-more` |
| A budget of zero always knows the status | `Right.no-budget-knows` |

`no-conflict` uses only that each reply is right about the same ordinary search. It holds for any two right replies, not only for two budgets.

## 4. Which way dominates which

| Compared | Status | Nodes |
| --- | --- | --- |
| Smaller alone, and smaller first | equal | alone is never worse |
| Smaller alone, and larger first | equal | neither: 12 against 19, and 12 against 8 |
| Larger first, and always both | equal | larger first is never worse |
| Larger alone, and larger first | larger first may know more | alone is never worse |
| One search with both, and larger alone | one search may know less | one search is never worse |

The witnesses are closed cases in `Controls`, computed by Agda:

- **`wider 0 1 0 2` with fuel 2.** Budget 1 tells "exhausted" and visits 12 nodes. Budget 2 is silent and visits 7. Two budgets of 1 both tell, and one search with 2 doesn't.
- **`change 0 2 1` with fuel 3.** Budgets 1 and 2 both tell. They visit 12 and 8 nodes.
- **Constraints go both ways.** In the first case budget 2 looks at 10 constraints and budget 1 at 9. In the second it is 12 against 16. So nothing is claimed about them.

## 5. Two fuels are refused

`Reply T m` carries a proof about the ordinary search of `T` with fuel `m`, so the fuel is in the type. `combine` takes two replies of one type. The refused file `MixedFuels` combines fuel 2 and fuel 3, and Agda reports `2 != 3 of type Nat`.

The restriction is needed. For `change 0 2 1`, fuel 2 is cut with no answer, and fuel 3 is exhausted with one. Taking the first known status would call the second outcome cut (`Controls.mixed`).

## 6. Work and time

Seven interleaved rounds after a warm-up. In each cell: calls of the search, constraints looked at, median milliseconds.

| Query, two budgets | Smaller | Larger | Smaller, then larger | Larger, then smaller | One search | Always both | Larger, settled |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Both tell "cut" (1, 8) | 1,318; 478; 6.5 | 403; 362; 6.0 | 1,318; 478; 6.5 | 403; 362; 6.0 | 403; 362; 6.0 | 1,721; 840; 7.9 | 403; 362; 6.0 |
| Both tell "exhausted" (1, 8) | 1,349; 533; 6.7 | 423; 404; 6.3 | 1,349; 533; 7.1 | 423; 404; 6.1 | 423; 404; 6.1 | 1,772; 937; 8.6 | 423; 404; 6.1 |
| **Only the smaller tells** (1, 4) | 12,229; 2,623; 14.8 | 842; 1,468; 8.0 | 12,229; 2,623; 15.5 | 13,071; 4,091; 18.7 | 576; 1,128; 7.3 | 13,071; 4,091; 18.6 | 842 and 10,596; 1,468; 14.0 |
| Neither tells (1, 8) | 11; 11; 3.7 | 9; 8; 3.8 | 20; 19; 4.3 | 20; 19; 4.3 | 9; 8; 3.7 | 20; 19; 4.3 | 9 and 7,187; 8; 8.4 |
| One draw, repeated keys (1, 32) | 1,904; 121; 14.4 | 1,027; 324; 13.3 | 1,904; 121; 14.4 | 1,027; 324; 13.3 | 1,027; 324; 13.4 | 2,931; 445; 22.2 | 1,027; 324; 13.6 |
| A budget of zero (0, 8) | 12,241; 0; 11.4 | 423; 404; 6.6 | 12,241; 0; 11.5 | 423; 404; 6.1 | 423; 404; 6.6 | 12,664; 404; 13.4 | 423; 404; 6.6 |

The second number of calls under "settled" is of the ordinary search in the subtrees that were skipped. Starting the program takes about 3 ms of each time. [`measured.txt`](../../agda/ca27c/measured.txt) has the ranges and the memory, and [`raw.csv`](../../agda/ca27c/raw.csv) every sample. Differences below 1 ms are within the ranges and mean nothing.

**A budget tells by doing the work.** Where only the smaller budget told, it had walked almost everything: 12,229 calls. The larger one with its skipped subtrees searched took 11,438 calls. I have no proof that settling is always cheaper. When neither budget tells, it isn't: it costs 8.4 ms and brings the status.

**Each search is done once.** The compiled program entered the solver's search once for each budget that a way needs, and the counts of constraints are the account's.

## 7. What was checked

- **The compiled ways against an account in Python**: 156,240 requests, for four queries, 15 pairs of budgets, six fuels and seven ways. Lists, statuses and settled outcomes agree. The statuses are also held against an ordinary search without hints.
- **In 14,880 choices with two different budgets** no larger one knew or visited more. Both told in 11,556, only the smaller in 1,524, and neither in 1,800. Larger first visited fewer nodes than the smaller alone in 5,396, and more in 1,491.
- **Two refused files**: `MixedFuels`, and `LargerKnows`, which claims that budget 2 tells what budget 1 tells. Each has an accepted neighbour.

## 8. Limits

- The theorem compares budgets with **one list of keys**. With two different lists neither part of the argument holds, and nothing is said here.
- Nodes are visited nodes of the hinted search. The work of making hints isn't in the bounds. It is in the times.
- The times are of six requests, each in a process of its own.

## 9. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca27c/roots.txt)`: exit 0.
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca27c/run.py check'`: about four minutes. `run.py measure 7 <raw.csv>` takes one or two, and `run.py table agda/ca27c/raw.csv` prints the recorded times.
- `python3 agda/caf3/gate.py inventory --base d4b040b4e08da41f331411834f5893cb8300a5ec`: passed.
- `agda/scripts/check.sh` runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. Times: an Intel Xeon at 2.30 GHz, nothing else running.
