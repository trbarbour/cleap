# Report: step CA31T (one index for chunks and for both readers)

28 December 2026 · Claude for Timothy Barbour · Brief: CA31T in `doc/TASK-AGDA-CA31.md` (PR 1259) · Builds on [CA31H](REPORT-CA31H.md) and [CA31I](REPORT-CA31I.md) · Trace [`doc/trace/CA31T.md`](../trace/CA31T.md) · Base `2856fe775754747092d1dd45cd5fca91e313e60b` · Sources [`agda/clients/CA31T/`](../../agda/clients/CA31T), [`agda/test/refused/CA31T/`](../../agda/test/refused/CA31T), [`agda/ca31t/`](../../agda/ca31t)

## 1. Answer

**Yes, one index of the plan's splits can serve all chunks and both readers, and no reply changes.** The two readers are CA31H's, which finds rows by their numbers, and CA31I's, which goes on in the order of the search from a saved place. From any reply of the first one, the second one can go on with the same index. That is proved.

**They have single results in common, not the list of results.** Row 1 and the second answer of the search are in general two different things. The smallest cases are in section 3.

**The index saves 18 to 62% of the time on plans with few blocks, with no more memory.** Most of that comes from having an index at all, and less from keeping it. Chunks of 16 numbers, ms and largest live MB:

| | Independent chunks (CA31H) | What GHC keeps by itself | An index anew for each chunk | **One index** |
| --- | --- | --- | --- | --- |
| 32 blocks, 255 neighbours and row 0 | 36.0 · 0.78 | 30.9 · 1.04 | 28.5 · 0.78 | **26.4 · 0.77** |
| 32 blocks, 2,048 rows far apart | 362 · 2.69 | 445 · 98.6 | 283 · 2.67 | **280 · 2.67** |
| 4 blocks of 62 draws, 256 far apart | 150 · 1.43 | 155 · 5.24 | 71.7 · 1.08 | **61.1 · 1.08** |
| 512 blocks, 255 neighbours and row 0 | 216 · 6.64 | **98.3 · 6.05** | 197 · 6.66 | 193 · 6.72 |

**With 512 blocks and rows close together, the index isn't enough.** There most of the time goes into halving the blocks again for each chunk, and the index has no part in that. CA31H's accidental version keeps the halves and takes half the time.

## 2. What it does

`Splits` has the plan's own shape. A side that the first decisions exclude isn't in it. At each open split it says where the row has the bit. At each block it keeps CA30I's index of names, and for each draw one of three things: decided before with this bit, drawn here for the first time, or drawn again. A lazy program makes a part when a reader first comes there.

- **CA31H's reader** (`indexed-pages`) takes a row's bits from their places. Before, it looked each name up in the list of all requested names, for each row.
- **CA31I's reader** (`blocks-with`, `back-with`) gets its blocks with their index of names, and writes none on the way.
- **From one to the other** (`place-at`, `on-from`): a requested row gives a place of CA31I, and the reader goes on there.

An `Index` has the request, the first decisions and the plan in its type, and the evidence that it is the right one. **Nothing in it depends on the fuel,** so one index serves searches with any fuel.

## 3. What is proved

They hold for every request, plan, fuel and list of first decisions, also with repeated names and with rows that are against a decision.

| Statement | Name |
| --- | --- |
| A row's path ends as in CA20C, with the same route, also where the fuel ends or a guard fails | `followed-right` |
| **The pages with one index are CA31H's, for every cut and any solved blocks** | `indexed-exact`, `one-index-exact` |
| So they are the search's own successes with these numbers | `one-index-successes` |
| The blocks are CA30I's, and a way back is CA31I's, with the very same state | `blocks-right`, `back-right` |
| **The bridge: for the reply to any number, CA31I's reader stands at a state that shows the same result.** Its own reading comes to that state, and the next results are the search's from there on | `from-reply`, `Goes-on` |

**Where the readers differ.** Both cases hold by `refl`.

| Smallest case | By numbers | In the search | Name |
| --- | --- | --- | --- |
| The request names one key, and the plan draws nothing | Two replies | One answer | `more-replies` |
| The request names two keys, and the plan draws them in the other order | The second reply has the bits 1, 0 | The second answer has 0, 1 | `orders` |

So a place in one list is no place in the other, and an index of numbers can't be shared. With one key that the plan draws they agree (`one-name`). CA25F's `same-as-path` has a condition for equal orders.

## 4. Controls

- **`all-cuts`:** one index for all 64 cuts of a list with a repeat and two misses.
- **`all-fuels`:** the same index with fuel 0 to 3.
- **`all-repeated`:** names repeated at two splits and in blocks, with first decisions, one of them overruled by a newer one.
- **`no-row`:** a row that fails a guard gives no state.

**Wrong on purpose:**

| Wrong | What happens | Name |
| --- | --- | --- |
| An index of the search without its first decisions | The type refuses it. Without the type, a decided key is drawn and paid again, and a row is lost | refused `OtherDecisions`, `stale-fails` |
| The reply to the next number is taken for the next answer | Another result | refused `SameOrder`, `order-fails` |

The two refused files have a right neighbour next to the wrong case. Twelve faults planted in `Index.agda` and `Readers.agda` were each refused by a proof.

## 5. Compiled

[`run.py`](../../agda/ca31t/run.py) compares the program with an account in Python that follows every assignment on its own, and lists the paths of the search apart from that. **5,760 queries with 25,051 numbers agree** in chunks of 1, 2, 3 and 9, and so do 0, 1 and 3 results from each reply. In 3,478 queries the two orders differ, and in 1,157 the search is cut. An index without the first decisions was noticed in 1,752.

**Times and memory.** Median of seven rounds in ms for the whole process, and the largest live data in MB. Chunks have 16 numbers.

| Plan | Numbers | Whole batch | Independent chunks | Kept by GHC | Index anew | One index |
| --- | --- | --- | --- | --- | --- | --- |
| 32 blocks of 4 draws | 255 neighbours and row 0 | 32.8 · 1.86 | 36.0 · 0.78 | 30.9 · 1.04 | 28.5 · 0.78 | 26.4 · 0.77 |
| | 256 far apart | 60.9 · 15.8 | 48.0 · 1.58 | 56.1 · 13.5 | 39.9 · 1.56 | 39.6 · 1.56 |
| | 1 row 256 times | 23.5 · 1.17 | 25.4 · 0.64 | 22.5 · 0.59 | 17.1 · 0.64 | 16.8 · 0.64 |
| | 2,048 far apart | 545 · 118 | 362 · 2.69 | 445 · 98.6 | 283 · 2.67 | 280 · 2.67 |
| 4 blocks of 62 draws | 255 neighbours and row 0 | 109 · 2.56 | 123 · 0.90 | 123 · 1.19 | 69.6 · 0.78 | 57.8 · 0.78 |
| | 256 far apart | 162 · 14.7 | 150 · 1.43 | 155 · 5.24 | 71.7 · 1.08 | 61.1 · 1.08 |
| | 1 row 256 times | 89.8 · 1.73 | 91.3 · 0.63 | 90.4 · 0.62 | 51.1 · 0.60 | 49.0 · 0.60 |
| | 2,048 far apart | 1,302 · 109 | 1,159 · 2.54 | 1,212 · 33.0 | 537 · 2.19 | 445 · 2.19 |
| 512 blocks of 4 draws | 255 neighbours and row 0 | 97.1 · 7.38 | 216 · 6.64 | 98.3 · 6.05 | 197 · 6.66 | 193 · 6.72 |
| | 256 far apart | 552 · 156 | 552 · 15.0 | 561 · 157 | 526 · 14.9 | 530 · 14.9 |
| | 1 row 256 times | 85.1 · 5.06 | 156 · 5.27 | 82.0 · 4.43 | 143 · 5.25 | 142 · 5.26 |

- **Keeping the index pays where blocks have many draws.** With 62 draws it saves 4 to 17% against an index made anew for each chunk of 16, and 42% with chunks of one number. With 4 draws and 32 blocks it is 1 to 7%, and with 512 blocks nothing that can be told from noise.
- **The index itself is small.** It is as large as the part of the plan that was visited. In the runs with chunks of one number it shows as 0.1 MB for 4 blocks of 62 draws, and as 0.3 MB for 512 blocks.
- **The whole batch gains too.** With the index it takes 24.0 ms instead of 32.8 for the first line, and 87.0 instead of 97.1 with 512 blocks.

**Going on from each reply,** with its own result and the next two:

| | Nothing shared | One index for both |
| --- | --- | --- |
| 32 blocks, 255 neighbours and row 0 | 46.8 | 28.6 |
| 32 blocks, 256 far apart | 61.0 | 41.2 |
| 4 blocks of 62 draws, 256 far apart | 238 | 103 |
| 512 blocks, 255 neighbours and row 0 | 234 | 199 |

**Work that is repeated,** counted by GHC for 255 neighbours and row 0 with chunks of 16:

| | 32 blocks: independent | Anew | One | 4 blocks of 62: independent | Anew | One |
| --- | --- | --- | --- | --- | --- | --- |
| Names compared | 5,462,060 | 3,660,864 | 2,934,084 | 29,566,268 | 14,714,546 | 12,122,066 |
| Names found in a row | 0 | 26,634 | 2,278 | 0 | 128,048 | 8,003 |
| Names written | 0 | 2,613 | 322 | 0 | 121,120 | 7,570 |
| Labels for the halves | 114,706 | 114,706 | 114,706 | 21,634 | 21,634 | 21,634 |

Most of the comparisons that are left are in the solved blocks and in the text of the replies, which all ways share. With 512 blocks the last line is 1,443,830, against 118,113 for the whole batch: that is the time the index can't save.

**Going on still pays for the block.** The conditions and the solved store of the reply's block are made again for each reply: 491,666 names are written for the blocks of 62 draws. CA31I found the same for a place. Only a kept state saves it.

Times come after a warm-up, interleaved, with a new process each time. Starting and stopping take 0.54 ms. Limits of 60 s and 2 GB weren't reached, and every output was compared. Ranges are in [`times.txt`](../../agda/ca31t/times.txt), counts in [`recorded.txt`](../../agda/ca31t/recorded.txt), samples in [`raw.csv`](../../agda/ca31t/raw.csv).

## 6. Limits

- **The request has 64 names in every timed case.** With few names there is less to look up, and the index will save less. That wasn't measured.
- **The index lives as long as its reader.** Its size is bounded by the plan, not by the chunk.
- **That chunks share the index, and nothing else, rests on how GHC compiles it.** `run.py measure` shows it.
- **Live memory is one run of a collector that runs often,** not the space that a normal run takes from the system.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the six modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca31t/run.py record'`, then `measure 7 agda/ca31t/raw.csv` | As in section 5. By hand, not in CI |
| `mypy --strict agda/ca31t/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca31t/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 2856fe775754747092d1dd45cd5fca91e313e60b`, `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for section 5 only:** the reader of requests, the driver, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 8. Recommendation

1. **Use `with-one-index 15` instead of CA31H's `in-chunks 15`** for long lists of numbers. It has the same memory and was never slower here.
2. **Use the same index to go on from a reply** in the order of the search.
3. **A next step, if plans with hundreds of blocks matter:** keep the first few halvings of the blocks from chunk to chunk, and no more. CA31H's accidental version shows the gain, half the time for close rows, and also the risk, 157 MB for rows far apart. A fixed number of kept levels would bound it.
4. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
