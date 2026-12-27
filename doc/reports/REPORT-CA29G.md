# Report: step CA29G (the route of a selected row)

27 December 2026 · Claude for Timothy Barbour · Brief: CA29G in `doc/TASK-AGDA-CA29.md` · Trace [`doc/trace/CA29G.md`](../trace/CA29G.md) · Base `b19ded70933e805712f383c5b68402905aaaf960` · Sources [`agda/clients/CA29G/`](../../agda/clients/CA29G), [`agda/test/refused/CA29G/`](../../agda/test/refused/CA29G), [`agda/ca29g/`](../../agda/ca29g)

## 1. Answer

**Yes: the k-th successful row of a plan gets its route back without any search.** CA27P finds the row from its number. Then the plan is followed once, under that row alone. Row, route and result together are the k-th of the search's own successes (`route-exact`), for every request, all earlier decisions, every fuel and number. If the request covers the plan, they are what CA25F selects (`as-CA25F`).

**The replay is cheap.** For 16 keys and 4 blocks of 14 draws it follows 16 draws, where CA25F's search makes 131,071 ends. The whole request takes 0.8 ms instead of 337, and CA27P without a route takes the same 0.8 ms.

**The row must not be taken as decided beforehand.** Then every draw is free, the route is empty, and even a row whose own path runs out of fuel seems to return a value (`not-free`, `free-stopped`).

The definitions and theorems are in the verified core. No axiom, no change to earlier modules.

## 2. How it works

`routed-row` has two parts:

1. **`chosen`**, from CA27P: number to row, by solving each block once.
2. **`replayed`**: CA20C's `fate` on the original plan. It gets the row as a function from keys to bits, and separately the decisions and the fuel that the search starts with. A key that was decided before is followed and doesn't count. An open key is put on the route and costs one unit.

The plan's tree is made only along that one path, because it is made on demand.

**The block.** CA27P gives a block by its label, which makes the result from the row. The replay's result is the same one (`label-right`). A client that wants a name for the block puts it into the plan's results, as the compiled comparison does.

## 3. What is proved

For every plan, request, list of earlier decisions, fuel and number k:

| Statement | Needs coverage | Name |
| --- | --- | --- |
| **`routed-row` is the k-th of CA25F's list of successes: row, route and result. Past the end both are nothing** | No | `route-exact` |
| **It is what CA25F's program selects** | Yes | `as-CA25F` |
| CA27P's label, applied to the row, is the result on the route | No | `label-right` |
| Following the row of any success gives that success | No | `replay-of-success` |

So the replay of a selected row never fails and never halts.

## 4. Controls

Each has its rows, routes and results written by hand.

| Case | Name |
| --- | --- |
| The plan splits on y first, and the request has x first | `in-turn` |
| Three blocks of different sizes, and two rows with one route | `of-three-blocks` |
| **Too little fuel for one block:** its rows have no number, and the others move up | `stopped` |
| The same fuel with one key decided before: that key is on no route, and three rows succeed | `decided-before` |
| **Two blocks with the same value:** only the route tells them apart | `different-routes` |
| A split that is stopped before its first draw | `stopped-at-once` |
| A drawn key that isn't requested | `uncovered` |

**Two wrong replays,** each with a passing neighbour and a file that Agda must refuse:

| Wrong | Refuted by | Right where |
| --- | --- | --- |
| The row is added to the decisions before the search | `not-free`, `Free`. With no fuel at all it still "wins": `free-stopped` | The whole row was in fact decided before |
| The earlier decisions are forgotten. Their keys are then on the route and use up fuel | `not-forgotten`, `Forgotten` | Nothing was decided before |

**Tested by hand, not in CI.** Five faults were put into copies of `Route`, and Agda refused the proofs each time: the earlier decisions left out of the replay, or of the row's bits, one more unit of fuel in the replay, or in the blocks, and an empty route returned.

## 5. Compiled

[`agda/ca29g/run.py`](../../agda/ca29g/run.py) compares the program with an account in Python that makes every assignment and follows it on its own, and knows no blocks and no tree. **5,760 queries with 14,622 rows agree,** routes included. In 3,096 the request covers the plan, and CA25F prints the same there. In 1,112 some row is kept out by the fuel alone. The wrong replays are noticed in 3,027 and 2,579 queries.

**What one request does.** "Draws followed" are the steps of the replays, by GHC's own counting.

| Plan | Rows | Ends of a search, CA25F | Draws followed, this step |
| --- | --- | --- | --- |
| 64 keys, 32 blocks of 4 draws | 1 | 1,023 | 9 |
| | 32 | 1,023 | 288 |
| 16 keys, 4 blocks of 14 draws | 1 | 131,071 | 16 |
| 64 keys, 4 blocks of 62 draws | 1 | not run | 64 |
| | 32 | not run | 2,048 |

**Times.** Seven rounds after a warm-up, interleaved, a new process each time. Medians in ms for the whole process.

| Plan | Rows | CA27P, no route | With route | CA25F |
| --- | --- | --- | --- | --- |
| 64 keys, 8 blocks of 4 draws | 1 | 1.72 | 1.80 | 24.3 |
| | 32 | 4.80 | 7.23 | 48.6 |
| 64 keys, 32 blocks of 4 draws | 1 | 5.03 | 5.10 | 77.5 |
| | 32 | 9.92 | 13.1 | 149 |
| 16 keys, 4 blocks of 14 draws | 1 | 0.76 | 0.83 | 337 |
| 64 keys, 4 blocks of 62 draws | 1 | 3.20 | 4.26 | not run |
| | 32 | 10.7 | 28.9 | not run |

Starting and stopping alone take 0.57 ms, so the two short ones can hardly be told from it for 16 keys. CA25F wasn't run where its search would have about 2⁶⁴ paths. The largest live data are 0.68 MB with routes and 41.5 MB for CA25F. No run was stopped or skipped. Ranges and allocation are in [`times.txt`](../../agda/ca29g/times.txt), the counts in [`recorded.txt`](../../agda/ca29g/recorded.txt), and the raw samples in [`raw.csv`](../../agda/ca29g/raw.csv).

## 6. Limits

- **Each row is replayed on its own.** Rows that share a beginning of their routes don't share the work.
- **A look at a key goes through the row,** so a replay of d draws over m requested keys takes about d·m comparisons. An index of the row would lower that. This is counted (200,493 looks for 32 rows), not proved.
- **Only plans.** Blocks from elsewhere have no tree to follow, so they have no route.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca29g/run.py record'`, then `measure 7 agda/ca29g/raw.csv` | As in section 5. By hand, not in CI |
| `mypy --strict agda/ca29g/run.py` | Passed |
| `agda/caf2/run.sh roots $(cat agda/ca29g/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base b19ded70933e805712f383c5b68402905aaaf960` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Proved:** section 3, for all cases. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** counts, times and memory. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.

No module of this step declares a primitive or binds a builtin.

## 8. Recommendation

1. **Use `routed` where a client of CA27P needs the route,** such as to go on from a selected row. Solve once, then ask for as many numbers as wanted.
2. **Keep `chosen` where no route is needed.** For many rows it is cheaper.
3. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
