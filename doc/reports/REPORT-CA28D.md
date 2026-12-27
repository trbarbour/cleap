# Report: step CA28D (new results and kept paths in one pass)

27 December 2026 · Claude for Timothy Barbour · Brief: CA28D in `doc/TASK-AGDA-CA28.md` · Trace [`doc/trace/CA28D.md`](../trace/CA28D.md) · Base `6e98e1c3dd945540de99df884d82dddcf21c889b` · Sources [`agda/clients/CA28D/`](../../agda/clients/CA28D), [`agda/test/refused/CA28D/`](../../agda/test/refused/CA28D), [`agda/ca28d/`](../../agda/ca28d)

## 1. Answer

**Yes: one pass gives both.** When fuel grows, each path that had run out goes on once, and both of CA26G's lists are read off what comes out: the new ends, and the paths to keep for the next increase. The longer routes come from the kept paths, without any pass.

**Both readings are proved equal to CA26G's own functions,** for any stopped paths, any fuel and any sequence of increases (`sequence-is`, `sequence-rows`).

**Each stopped path goes on once instead of twice,** or once instead of three times if the longer routes are wanted too. GHC's counts show it: 1,984 against 3,968 and 4,928 in one request.

**The time hardly changes.** Going on is cheap beside reading the request and printing the answer. For the longer halt, printing only two numbers for each increase, the medians are 11.3 against 15.9 ms. In all other cases the two ways can't be told apart.

So the reason to take it is the simpler interface, not speed. The definitions and theorems are in the verified core. No axiom, no change to earlier modules.

## 2. How it works

**One list of events.** `events` walks the tree below a stopped path. Each path becomes an event: `finished`, with its route and a value or none, or `stopped`, with the draw that couldn't be paid. The type rules out a finished path that is halted, so no filter by kind is needed.

**Two readings.** `done` takes the finished paths and `still` the stopped ones. `news` gives both as one record. The list of events is the argument of the function that makes the record, so both fields share it in compiled code. GHC's counts confirm this.

**Rows only on demand.** `new-rows` numbers the rows of the new ends, by CA26G's `at-rows`. `route-only` does the same for the kept paths. They are separate functions, because a longer route isn't a result.

## 3. What is proved

| Statement | Needs coverage | Name |
| --- | --- | --- |
| **The new ends are CA26G's `new-ends settled`** | No | `new-is` |
| **The kept paths are CA26G's `further`** | No | `kept-is` |
| The rows with a result are `updates` | No | `new-rows-are` |
| The rows with a longer route are `longer` | No | `route-only-is` |
| The single list has all paths in their order, none lost and none twice | No | `events-are` |
| With 0 new units nothing is new, and the kept list is the old one | No | `unchanged` |
| **For a sequence of increases, each step equals CA26G's two passes** | No | `sequence-is`, `sequence-rows` |
| It also equals finding the stopped paths anew from the root | No | `sequence-fresh` |
| **CA24L's old table with the changes of all steps is the table for all the fuel** | Yes | `tables` |

All are equations between lists, so they cover order and multiplicity. They hold for any earlier decisions. A sequence may contain 0, and may be empty.

## 4. Controls

| Case | Result | Name |
| --- | --- | --- |
| A late winner, increases 0, 1, 1, 5 | Nothing, one lost, one lost and one won, nothing | `late-steps` |
| A longer halt, three increases of 1 | Twice only longer routes, then all eight rows | `long-halt` |
| The old table with the changes | The right results | `late-table` |
| A key requested and drawn twice; a key decided before | As in CA26G | `repeated`, `preset` |
| 64 keys, and the first unit settles 2^63 rows | One new end, no row made | `one-entry` |
| The last unit of the same tree | The last two row numbers | `last-rows` |
| The request leaves out a drawn key | Each row is listed twice | `uncovered` |

**Two wrong accounts,** each with a passing neighbour and a file that Agda must refuse:

| Wrong | Refuted by | Right where |
| --- | --- | --- |
| Nothing new, so the old list of stopped paths can stay | `not-keeps-old`, `KeepsOld` | There was no new unit either |
| The new ends and then the kept paths are all paths in their order | `not-one-after-other`, `OneAfterOther` | No path is kept before a finished one |

The first is a tempting shortcut. It loses the units that were paid, and the results come too late.

**Tested by hand, not in CI.** Eight faults were put into copies of `Fused`, and Agda refused the proofs each time: a finished or a kept path without its old route, reading stopped at the first finished path, `lost` made `halted`, the old list passed on, the sides of a draw exchanged, a drawn bit not recorded, and a longer route called lost.

## 5. Compiled

[`agda/ca28d/run.py`](../../agda/ca28d/run.py) compares the program with an account in Python that follows each assignment anew for every amount of fuel. **16,401 sequences over 781 searches agree,** by both ways, with 25,059 new ends, 48,604 rows with a result and 42,682 with a longer route. 1,755 sequences have an increase that finishes some paths and keeps others. The two wrong accounts are noticed in 615 and 1,242 sequences.

**How often a stopped path goes on,** by GHC's own counting. "CA26G" is its functions, and what is kept is shared between the caller and the next increase.

| Request | Asked for | One pass | CA26G |
| --- | --- | --- | --- |
| Longer halt: full tree over 12 keys, fuel 6, 5 times 1 | New ends of each increase | 1,984 | 2,944 |
| | Only what is kept at last | 1,984 | 1,984 |
| | Both | 1,984 | 3,968 |
| | Rows, and rows with a longer route | 1,984 | 4,928 |
| All settled: the same tree, fuel 2, 5 times 2 | Both | 1,364 | 2,728 |
| No new unit: the same tree, fuel 10, 8 times 0 | Both | 8,192 | 16,384 |
| Wide: 256 keys, fuel 0, 32 times 1 | Both | 32 | 64 |

**If only one is asked for, one pass is no better in one step.** Over several steps the new ends need the kept paths too, except in the last step, and so the numbers differ in the first row. The draws passed below the stopped paths are in the same proportion. The wide request makes no row: 32 new ends stand for more than 2^255.

**Times.** Seven rounds after a warm-up, interleaved, a new process each time. The time is that of the whole process, and starting and stopping alone take 0.74 ms.

| Request | Asked for | One pass, median ms (range) | CA26G | Allocated MB, one pass and CA26G |
| --- | --- | --- | --- | --- |
| Longer halt | How many of both | 11.26 (10.35 to 17.02) | 15.90 (14.89 to 19.43) | 17.41, 18.41 |
| | Both | 47.78 (43.58 to 54.14) | 47.57 (42.88 to 51.55) | 331.80, 332.67 |
| | Rows, and longer routes | 608 (565 to 669) | 609 (550 to 672) | 8,272, 8,275 |
| All settled | How many of both | 14.37 (13.13 to 16.49) | 15.70 (13.64 to 19.37) | 19.63, 20.67 |
| | Only what is kept | 10.83 (9.65 to 13.99) | 11.66 (8.99 to 13.07) | 19.11, 16.03 |
| | Both | 102.45 (86.44 to 106.50) | 95.73 (88.36 to 104.55) | 1,080, 1,081 |
| No new unit | How many of both | 13.32 (11.33 to 18.54) | 13.41 (12.06 to 18.40) | 18.23, 18.62 |
| Wide | Both | 2.18 (1.98 to 2.71) | 2.33 (2.11 to 2.50) | 2.43, 2.44 |

**What is saved in allocation is about 1 MB of 18.** Reading the tree over 12 keys takes 11.26 MB already, in a request without any increase.

**Two costs.** If only the kept paths are asked for, one pass makes the finished events for nothing: 19.11 against 16.03 MB. And as long as one of the two lists isn't read, the list of events stays in memory. The largest live data for "all settled" are 3.6 MB against 2.3 MB.

No run was stopped or skipped. In an earlier trial the run for live data was stopped after 60 seconds for rows with longer routes, so live data aren't measured for rows. All loads are in [`times.txt`](../../agda/ca28d/times.txt), the counts in [`recorded.txt`](../../agda/ca28d/recorded.txt), and the raw samples in [`raw.csv`](../../agda/ca28d/raw.csv).

## 6. Limits

- **The sharing is a matter of the compiler,** not of a theorem. It holds for the pinned Agda and GHC, as counted.
- **The tree is finite data here.** Its sides are shared by both ways. For a client whose tree is expensive to make, the first pass would pay for that and the second wouldn't, so nothing is claimed beyond the walk.
- **Routes are still put together anew at each increase,** as in CA26G. That is quadratic in the depth for many small increases.
- The rows aren't sorted by their numbers, and the row lists are as long as CA26G's.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca28d/run.py record'`, then `measure 7 agda/ca28d/raw.csv` | As in section 5. By hand, not in CI |
| `agda/caf2/run.sh roots $(cat agda/ca28d/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 6e98e1c3dd945540de99df884d82dddcf21c889b` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Proved:** sections 1 to 3 without the costs, for all cases. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** counts, times and memory. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.

No module of this step declares a primitive or binds a builtin.

## 8. Recommendation

1. **Use `news` and `sequence`** where a client needs new results and goes on later. It is one function instead of two that must be called with the same arguments.
2. **Keep CA26G's `further`** for a client that never reads the new ends.
3. **Always replace the kept list after an increase,** also when nothing was new.
4. **Change nothing shared.** The gain in time doesn't justify touching CA26G.

No decision of Tim's is needed for this step to land.
