# Report: step CA23P (the k-th success with the index of open keys)

26 December 2026 · Claude for Timothy Barbour · Brief: CA23P in `doc/TASK-AGDA-CA23.md` · Trace [`doc/trace/CA23P.md`](../trace/CA23P.md) · Base `401ae43e61226d5f81c315cf2728007e08db45bc`, the first main with CA22G (776) and CA22H (777) · Sources [`agda/clients/CA23P/`](../../agda/clients/CA23P), [`agda/test/refused/CA23P/`](../../agda/test/refused/CA23P), [`agda/ca23p/`](../../agda/ca23p)

## 1. Answer

**CA22H's index replaces the count of open keys in CA22G's selection, and no answer changes.** `Select.selected` and `ranked` give what CA22G's functions give, for every request, number and row (`selected-same`, `ranked-same`). That includes refusals, rows that stand at two numbers because the request doesn't cover the tree, and presets and repeated keys. No coverage is assumed.

**The index can't give the order of a row's bits, so it isn't asked for it.** It holds the keys by their digits. The order comes from the request, which is walked from left to right. The index only says at each position whether the key still waits for its bit.

**Compiled, the last success of a request with 256 keys, 16 of them drawn, takes about 9 ms instead of 444 ms.** The first one takes about 8 ms instead of 75 ms. For 14 keys the two ways can hardly be told apart (section 5).

The operations, theorems and controls are in the verified core. No axiom, no change to earlier modules.

## 2. How it works

**One index goes down the tree with the search.** Each paid split closes its key in the index. Both sides go on from the same value, so nothing leaks from one to the other.

**The powers of two are made once.** The size of a path's block is a power of two. A list of them goes down with the index. A split drops the first power if its key was open and requested, and otherwise none (`powers`). A bare "one less for each split" would be wrong without coverage.

**A row is made in one walk over the request** (`row-from`). At a key that is open in the index, the next digit of the number is its bit, and the key is closed. Any other key has its bit already: from the search, or from an earlier position. The rank reads a row in the same way (`number-from`).

**Whether a row has one bit for each key** is asked once for a rank. CA22G asks it on each path.

## 3. What is proved

| Statement | Needs coverage | Name |
| --- | --- | --- |
| The walk with the index makes CA22G's row | No | `row-same` |
| It gives CA22G's number of a row | No | `number-same` |
| Each end has a right index and the right powers | No | `marked-fits` |
| Selection is CA22G's, for every number | No | `selected-same` |
| The rank is CA22G's, for every row | No | `ranked-same` |
| Selection is indexing into the list of successes | No | `select-list` |
| Selecting at a rank gives the row back | No | `rank-select` |
| Numbers past the count are refused | Yes | `refused-past` |
| The rank of a selected row is the number that was asked for | Yes | `select-rank` |

The last four are CA22G's theorems, carried over by the two equalities.

## 4. Controls

| Case | Result | Name |
| --- | --- | --- |
| Unequal branches, and a number past the end | CA22G's answers and ranks | `mixed-three`, `mixed-ranks` |
| Stopped by fuel | Two rows, then a refusal. A halted row has no rank | `stopped` |
| The request `x, y`, and the request `y, x` | The first requested key is the slowest in both | `request-order` |
| `y, x, y`: a key requested twice | Its place is where it stands first. A row with two bits for it has no rank | `repeated` |
| A key decided before | It takes no digit | `preset` |
| A drawn key that isn't requested | Each row at two numbers, and its rank is the first | `uncovered` |

| Wrong use of the index | Refuted by | Right where |
| --- | --- | --- |
| The bits go to the open keys in the order of the index | `not-index-order`, `IndexOrder` | The request has that order (`index-order-neighbour`) |
| A key is left open after it got its bit | `not-never-closed`, `KeyLeftOpen` | No key is requested twice (`never-closed-neighbour`) |

The two refused files each hold an accepted twin.

**Tested by hand, not in CI.** Eight faults were put into copies of `Select`, and Agda refused the proofs each time: a power dropped at every split, the index not updated at a split, a key left open in a row, the block not subtracted, a rank without the check of repeated keys, a wrong power in the rank, a new bit not remembered for later positions, and halted ends counted as answers.

## 5. Compiled

[`agda/ca23p/run.py`](../../agda/ca23p/run.py) compares the program with an account in Python that follows each assignment and sorts them by their paths. **40,992 requests agree:** each number of 8,480 queries and two past the end, with the index and by CA22G's selection, both also with the rank, and in the list. Without coverage, 146 numbers agree with the list. At 76 of them the row stands at a smaller number too, and that one is its rank. The order of the index is wrong for 15 of 32 rows of single paths.

**What one request enters,** by GHC's own counting. The keys 1 to 16 are drawn one after the other, and each path succeeds as soon as its bit is false. The keys are as long as their number, so key 63 has 63 digits.

| Request | Way | Paths compared | Digits of keys compared | Index nodes looked at | Index nodes made |
| --- | --- | --- | --- | --- | --- |
| 64 keys, 16 drawn, first success | Index | 1 | 3 | 2,082 | 4,033 |
| | CA22G | 1 | 133,126 | | |
| 64 keys, 16 drawn, last success | Index | 16 | 1,768 | 2,232 | 4,033 |
| | CA22G | 16 | 790,376 | | |
| 64 keys, 16 drawn, past the end | Index | 16 | 800 | 152 | 2,152 |
| | CA22G | 16 | 700,768 | | |

With the index neither `open-keys` nor the solver that lists completions is ever entered, so there is no hidden table.

**Times.** Seven rounds after a warm-up, interleaved, a new process each time, on an otherwise idle container with four processors. Each way serves the same requests. The time is that of the whole process, and starting and stopping alone take 1.05 ms.

| Request | Requests in the process | Index: median ms (least to most) | CA22G | List | Allocated MB: index, CA22G, list |
| --- | --- | --- | --- | --- | --- |
| 14 keys, 8 drawn, first | 10 | 1.23 (1.04 to 1.62) | 1.29 (1.19 to 2.13) | 1.26 (1.13 to 1.45) | 0.75, 0.60, 0.76 |
| 14 keys, 8 drawn, last | 10 | 1.35 (1.21 to 1.84) | 1.84 (1.80 to 2.34) | 12.31 (11.29 to 14.13) | 0.95, 0.97, 87.0 |
| 64 keys, 16 drawn, first | 10 | 3.97 (3.62 to 5.45) | 13.66 (13.01 to 15.95) | not run | 7.16, 2.90 |
| 64 keys, 16 drawn, last | 10 | 4.30 (4.09 to 4.92) | 69.34 (68.61 to 96.25) | not run | 7.84, 5.95 |
| 256 keys, 16 drawn, first | 1 | 7.55 (6.68 to 10.39) | 74.50 (71.56 to 95.73) | not run | 9.96, 2.75 |
| 256 keys, 16 drawn, last | 1 | 8.73 (7.16 to 11.33) | 444.01 (434.48 to 456.49) | not run | 10.1, 4.05 |
| The same, with the rank | 1 | 22.08 (19.17 to 26.13) | 650.97 (642.71 to 689.85) | not run | 18.0, 7.83 |

- **With the index a late success costs about as much as an early one.** The index is made once and changed a little at each split. CA22G counts anew for each path that it steps over.
- **An early success gains too,** because CA22G's one count is quadratic in the number of different keys.
- **The index allocates more:** about 10 MB against 3 to 4 MB for 256 keys. Live data is the same, at most 0.93 MB.
- With the rank, the index is made twice, once for each operation.

All loads are in [`times.txt`](../../agda/ca23p/times.txt), and the raw samples in [`raw.csv`](../../agda/ca23p/raw.csv).

## 6. Limits

- Every path before the wanted one is still visited. A tree with many short paths gains less.
- A key that has its bit already is looked up in the list of decisions. A request with many repeated keys is therefore still quadratic in the worst case, and so are the check of repeated keys and of decided keys in a rank.
- The keys of the measurement are long and share their beginnings. Shorter keys make both ways cheaper.
- A number belongs to one request, one fuel and one list of decisions.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca23p/run.py record'`, then `measure 7 agda/ca23p/raw.csv` | As in section 5. By hand, not in CI |
| `agda/caf2/run.sh roots $(cat agda/ca23p/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 401ae43e61226d5f81c315cf2728007e08db45bc` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Proved:** sections 1 to 3 without the costs, for all cases. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** entries and times. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.

No module of this step declares a primitive or binds a builtin.

## 8. Recommendation

1. **Use this selection in place of CA22G's** for wide requests. For narrow ones it makes no difference.
2. **Keep the index and the powers between requests** if a caller selects many numbers of the same request. `from-index` takes the index as an argument.
3. **Never take the order of a row from the index.**
4. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
