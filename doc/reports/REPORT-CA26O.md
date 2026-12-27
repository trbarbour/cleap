# Report: step CA26O (what the repaired key list keeps)

26 December 2026 · Claude for Timothy Barbour · Brief [CA26O](https://github.com/trbarbour/cleap/pull/975) · Builds on [CA25A](REPORT-CA25A.md), [CA25B](REPORT-CA25B.md) and [CA23Q](REPORT-CA23Q.md) · Trace [`doc/trace/CA26O.md`](../trace/CA26O.md) · Base `fe05b6a3` · Sources [`agda/clients/CA26O/`](../../agda/clients/CA26O), [`agda/test/refused/CA26O/`](../../agda/test/refused/CA26O), [`agda/ca26o/`](../../agda/ca26o)

## 1. Answer

**With one key more for the solver, and the sum's keys as evidence, no status that CA19F knows is ever lost.** This is proved for every offer, solver budget, fuel and choice of indexes (`Right.nothing-lost`). CA23Q's shorter list doesn't have this property, with either evidence.

**It often knows more than CA19F.** In 23,292 small queries it knows 1,474 more, and loses none.

**The key costs about 1 ms at most**, with both indexes, in the eight cases that I timed. The way in which it is found matters: from CA19F's own list it took up to 12 ms.

The client is CA23Q's with CA25A's list, so it makes one report and one test. It is a study in the verified core. Nothing that landed is changed, and no default either.

## 2. Two replies

The solver has the keys of the sum, and in front of them the first key of all draws. The evidence is named by the user.

| Evidence | The reply | Name in `Right` |
| --- | --- | --- |
| All draws | **Exact**: CA19F's answers and its verdict | `exact-reply` |
| The sum's keys | **Improved**: what CA19F knows, and maybe more | `improved`, `nothing-lost` |

Both are right for the ordinary search, and so is the settled outcome (`answers-right`, `verdict-right`, `outcome-right`).

**The evidence doesn't count the key in front.** It is only for the solver. That needed a new proof, because CA20F's counts the solver's own list. Here a skipped subtree is judged by any list that has the keys which the guard reads (`Behind.lost-ends`, `AnyList.sure`). So the evidence is right whatever list the solver has.

**A sum without keys.** The solver still has a key, if a draw has one, and may skip the whole tree. Nothing is counted, so the status is always known (`empty-sum`). For `wider 1 3 0 0` with a budget of 1 and no fuel the solver skips once, and the client says `exhausted` where CA19F knows nothing (`Controls.empty`).

## 3. Against the landed clients

23,292 queries with budgets of 0 to 4 and one that is always enough. 1,187,892 replies of the compiled program agree with an account in Python.

| Against CA19F | Lost | Gained |
| --- | ---: | ---: |
| CA23Q, all draws | 20 | 31 |
| CA23Q, the sum's keys | 20 | 1,475 |
| **One key more, all draws** | **0** | **0** |
| **One key more, the sum's keys** | **0** | **1,474** |

**It isn't always better than CA23Q.** In one query CA23Q knows a cut that this client doesn't (`Controls.behind-the-short-one`): the shorter list refutes less there and walks into the cut. CA19F doesn't know it either.

## 4. What the first key costs

**The key is the first one that doesn't come again**, because CA19F keeps each key at its last place. So it can't be read off the first draw. The refused file `FirstOfAll` claims that it can. I tried three ways to find it:

| Way | Comparisons and index steps | Where it is bad |
| --- | --- | --- |
| CA19F's whole list (as in CA25A) | A walk for each key | Many draws: 3,092,962 bits of keys compared |
| A walk that stops at the first such key | One walk, if that key is near the front | Keys that come again: 1,861,599 bits |
| CA21L's list with an index | A few index steps for each key | Nowhere so far: at most 72,160 steps for looking |

**The client takes the index where the user chooses the index for gathering, and else the walk.** My first version always walked, and `weighed-in` took 21.5 ms with both indexes instead of 13.

Milliseconds, the median of seven rounds, for the whole process. About 3 ms of it is the start.

| Query, the sum's keys as evidence | CA23Q, both indexes | **One key more, both indexes** | Without an index: CA23Q, one key more |
| --- | ---: | ---: | ---: |
| `wider 40 20 40 20` | 8.4 | **8.2** | 14.1, 14.2 |
| The same with 200 unused | 7.9 | **9.0** | 14.0, 14.1 |
| `carried 40 20 40 20` | 10.0 | **10.0** | 23.1, 22.6 |
| Repeated keys, `weighed-in` | 12.4 | **12.9** | 17.0, 25.2 |
| No keys in the sum, 200 unused | 3.1 | **4.2** | 3.1, 3.1 |
| The first key isn't in the sum | 22.1 | **21.8** | 26.3, 26.8 |

**The two indexes still save separately.** The solver's index saves most on `wider` and `carried`, and the one for gathering on repeated keys. Without the index for gathering, one key more costs 8 ms there.

Allocation grows by 3 MB with 200 unused draws, and by 0.4 MB or less in the other cases. The ranges and all ways are in [`measured.txt`](../../agda/ca26o/measured.txt), the counts in [`recorded.txt`](../../agda/ca26o/recorded.txt).

## 5. Limits

- **CA19F's programs only**: draws, then one test of a known target against a sum, then a pair of sums.
- **The proof fixes this solver**, as CA25A's does.
- Eight timed queries on one machine. Differences below 1 ms are within the ranges.
- Live memory wasn't measured.

## 6. Recommendation

**If the shorter list is offered by name, offer this client with both indexes.** The evidence of all draws gives CA19F's replies exactly. The sum's keys give at least as much.

Adoption is Tim's decision. This step needs none in order to land.

## 7. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca26o/run.py check'`: about four minutes. `run.py measure 7 <raw.csv>` takes three, and `run.py table agda/ca26o/raw.csv` prints the recorded times.
- `agda/caf2/run.sh roots $(cat agda/ca26o/roots.txt)`: exit 0.
- `python3 agda/caf3/gate.py inventory --base fe05b6a3d4f413ce1d04f068141838a0a3ec1e66`: passed.
- `agda/scripts/check.sh` runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. Times: an Intel Xeon at 2.30 GHz, nothing else running.
