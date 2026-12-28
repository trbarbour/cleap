# Report: step CA31H (many row numbers in chunks)

28 December 2026 · Claude for Timothy Barbour · Brief: CA31H in `doc/TASK-AGDA-CA31.md` (PR 1259) · Builds on [CA30H](REPORT-CA30H.md) and [CA30T](REPORT-CA30T.md) · Trace [`doc/trace/CA31H.md`](../trace/CA31H.md) · Base `c0e7d49f9158c8249a417565d5e62a1fa2ca18a7` · Sources [`agda/clients/CA31H/`](../../agda/clients/CA31H), [`agda/test/refused/CA31H/`](../../agda/test/refused/CA31H), [`agda/ca31h/`](../../agda/ca31h)

## 1. Answer

**A long list of row numbers can be cut into chunks anywhere, and the replies stay the same.** That is proved for every cut, with repeats, misses, earlier decisions and a search that is cut by its fuel.

**Chunks of 16 are a good middle way.** For numbers far apart they need far less memory than the whole batch, and less time. For neighbours they lose up to 14%.

| 32 blocks of 4 draws | One by one | Chunks of 16 | Whole batch |
| --- | --- | --- | --- |
| 2,048 rows far apart: ms | 467 | **368** | 553 |
| the same: live MB | 1.67 | **2.69** | 118 |
| 255 neighbours and row 0 (CA30T's hard case): ms | 63.2 | **37.6** | 34.3 |
| the same: live MB | 0.56 | **0.78** | 1.86 |

**Cutting the list isn't enough by itself.** In the first version GHC noticed that part of the work is the same for each chunk, and kept it. Then even chunks of one number held 13.3 MB instead of 0.6 (section 5). The program is written so that this doesn't happen, but no proof can say so.

**The first reply doesn't come sooner.** It takes 4 to 7 ms in all three ways, because CA30H's batch already gives its replies one after the other.

## 2. What it does

`one-more-than s ks` cuts the numbers into chunks of `suc s`, and the last one may be smaller. A chunk is a number and a list, so it can't be empty. `pages` answers each chunk with CA30H's `routed-all`. The blocks are solved once for all. Nothing else goes from one chunk to the next.

## 3. What is proved

| Statement | Name |
| --- | --- |
| **For every cut and any solved blocks, the replies are those of the whole batch** | `chunked-exact` |
| Two cuts of the same list agree | `cuts-agree` |
| **For the program: the size of the chunks doesn't change a reply** | `in-chunks-exact` |
| They are the search's own successes with these numbers | `in-chunks-successes` |
| No chunk is larger than asked for, and every number is in one, in its place | `chunks-within`, `chunks-join` |
| A reader that stops after n pages has the whole batch's replies to the first n chunks | `stop-early` |
| Any batch that answers each question on its own can be cut anywhere | `cut-anywhere` |

They hold for every fuel and every list of earlier decisions. A bound on the size of a chunk is a formal bound on how many numbers are divided together. **The memory of the compiled program is measured, not proved.**

## 4. Controls

All hold by `refl`.

- **`all-cuts`:** all 64 cuts of 3, 3, 9, 0, 1, 4, 2. Row 3 comes twice, also across a cut, and 9 and 4 are misses.
- **`cut-search`:** all cuts of three numbers, with too little fuel for two paths.
- **`nothing-there`:** no fuel, and no number.

**Wrong on purpose:**

| Wrong | What happens | Name |
| --- | --- | --- |
| A miss is taken for the end | The replies of the later chunks are missing | `miss-fails`, refused `MissIsEnd` |
| A number that ended the chunk before is left out | A place has no reply | `repeat-fails`, refused `RepeatDropped` |
| Each chunk starts with one unit of fuel less | Row 0 is lost in the second chunk | `less-fails` |

The two refused files have a right neighbour next to the wrong case. Seven faults planted in `Chunks.agda` were each refused by a proof, among them a number left out or answered twice at a cut, and another fuel.

## 5. Compiled

[`run.py`](../../agda/ca31h/run.py) compares the program with an account in Python that makes every assignment and follows it on its own. **5,760 queries with 25,051 numbers agree** one by one, all together, and in chunks of 1, 2, 3, 5 and 9. In 3,571 a number comes twice in a row, in 1,194 a miss stands between two rows, and in 1,157 the search is cut.

**Times and memory.** Median of seven rounds in ms for the whole process, and the largest live data in MB.

| Plan | Numbers | One by one | 1 | 4 | 16 | 64 | Whole |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 32 blocks of 4 draws | 255 neighbours and row 0 | 63.2 · 0.56 | 56.2 · 0.60 | 43.1 · 0.69 | 37.6 · 0.78 | 36.3 · 1.06 | 34.3 · 1.86 |
| | 256 neighbours in order | 62.9 · 0.56 | 54.7 · 0.60 | 38.6 · 0.62 | 35.0 · 0.70 | 35.2 · 0.93 | 33.6 · 1.64 |
| | 256 far apart | 62.8 · 0.56 | 54.8 · 0.60 | 46.5 · 0.80 | 50.2 · 1.58 | 62.2 · 4.49 | 63.6 · 15.8 |
| | 2,048 far apart | 467 · 1.67 | – | – | 368 · 2.69 | – | 553 · 118 |
| 4 blocks of 62 draws | 255 neighbours and row 0 | 173 · 0.50 | 144 · 0.57 | 137 · 0.68 | 132 · 0.90 | 120 · 1.30 | 116 · 2.56 |
| | 256 neighbours in order | 170 · 0.50 | 145 · 0.57 | 143 · 0.67 | 118 · 0.75 | 111 · 1.07 | 110 · 2.33 |
| | 256 far apart | 170 · 0.49 | 145 · 0.57 | 144 · 0.74 | 158 · 1.43 | 167 · 4.16 | 171 · 14.7 |
| | 2,048 far apart | 1,322 · 1.60 | – | – | 1,226 · 2.54 | – | 1,359 · 109 |

- **Memory grows with the chunk, not with the list.** For numbers far apart, eight times as many cost the whole batch 7.5 times the memory, and chunks of 16 less than twice. Most of that is the request itself, as one by one shows.
- **The whole batch is slow for numbers far apart** although it does the least work. A likely reason is that GHC's collector copies its large live data again and again. This wasn't measured apart.
- **For one row 256 times** chunks of 16 take 26.8 ms and the whole batch 24.7. With a miss in the middle the times are as without.

**Work that is repeated,** counted by GHC for 255 neighbours and row 0 with 32 blocks. "Labels" are looked through for the halves of the blocks, "draws" are followed for the routes.

| | One by one | 1 | 4 | 16 | 64 | Whole |
| --- | --- | --- | --- | --- | --- | --- |
| Labels | 1,030,784 | 771,433 | 385,333 | 114,706 | 34,521 | 10,849 |
| Draws | 2,304 | 2,304 | 1,826 | 1,302 | 785 | 256 |

Chunks of 16 look at ten times as many labels as the whole batch, and need 3 ms more. Most of the time goes into each reply itself, such as its text: one row 256 times takes the whole batch 24.7 ms.

**The first reply and the reader.** The driver writes each reply as soon as it is made, and notes when the first one is out. "Kept" means that all replies are made first, and then written.

| 256 far apart, 32 blocks | First reply, dropped | First reply, kept | Live, dropped | Live, kept |
| --- | --- | --- | --- | --- |
| One by one | 5.0 | 62.0 | 0.56 | 0.55 |
| Chunks of 16 | 5.0 | 48.8 | 1.58 | 1.57 |
| Whole batch | 4.9 | 62.6 | 15.8 | 15.8 |

**The replies themselves are small:** 256 of them are about 0.03 MB. So keeping them costs time to the first one, but hardly any memory. The memory is that of the halved blocks, which a batch holds until its last reply.

**What GHC keeps by itself.** `kept-pages` is the same function written with `map`, and it is proved equal (`as-map`). GHC takes the part that doesn't depend on the chunk out of the loop.

| 256 far apart, live MB | Chunks of 1 | Chunks of 16 |
| --- | --- | --- |
| 32 blocks, `pages` | 0.60 | 1.58 |
| 32 blocks, `kept-pages` | 13.3 | 13.5 |
| 4 blocks, `pages` | 0.57 | 1.43 |
| 4 blocks, `kept-pages` | 4.60 | 5.24 |

For 255 neighbours and row 0 it helps: 31.9 ms instead of 56.2 with chunks of one number, and 0.93 MB. For 2,048 numbers far apart it costs 98.6 MB. The counts don't show it, because the counting build stops GHC from sharing there. The amount of allocated memory does: 76.6 MB instead of 245 for the same neighbours with chunks of one.

Times come after a warm-up, interleaved, with a new process each time. Starting and stopping take 0.51 ms. Limits of 60 s and 2 GB weren't reached, and every output was compared. Ranges are in [`times.txt`](../../agda/ca31h/times.txt), counts in [`recorded.txt`](../../agda/ca31h/recorded.txt), samples in [`raw.csv`](../../agda/ca31h/raw.csv).

## 6. Limits

- **The size 16 was read off these plans.** A wrong size costs time or memory, never a reply.
- **That chunks are independent in memory rests on how GHC compiles `pages`.** Another version or flag could share again. `run.py measure` shows it.
- **Live memory is one run of a collector that runs often,** not the space that a normal run takes from the system.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca31h/run.py record'`, then `measure 7 agda/ca31h/raw.csv` | As in section 5. By hand, not in CI |
| `mypy --strict agda/ca31h/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca31h/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base c0e7d49f9158c8249a417565d5e62a1fa2ca18a7`, `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for section 5 only:** the reader of requests, the driver with its clock, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 8. Recommendation

1. **Answer long lists with `in-chunks 15`.** It bounds the memory whatever the numbers are, and no rule has to look at them. CA30T's distance rule loses on one number that is far from the rest, and this doesn't.
2. **Use the whole batch** where the numbers are known to be close and memory doesn't matter.
3. **For CA31T:** `kept-pages` is an index that is kept by accident. It is the comparison to beat: with chunks of 16 it takes 10 to 13% less time for neighbours with 32 blocks and nothing less with 4, and it has no bound on the memory.
4. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
