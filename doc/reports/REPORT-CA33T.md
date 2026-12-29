# Report: step CA33T (many selected rows in one text)

29 December 2026 · Claude for Timothy Barbour · Brief: CA33T in `doc/TASK-AGDA-CA33.md` (PR 1378) · Builds on [CA33H](REPORT-CA33H.md) and [CA33I](REPORT-CA33I.md) · Trace [`doc/trace/CA33T.md`](../trace/CA33T.md) · Base `881f1fa227d1d0279b638cf28098b3662df3754a` · Sources [`agda/clients/CA33T/`](../../agda/clients/CA33T), [`agda/test/refused/CA33T/`](../../agda/test/refused/CA33T), [`agda/ca33t/`](../../agda/ca33t)

## 1. Answer

**The text for many selected rows is the same, symbol by symbol, however the rows were selected.** It depends on the row numbers alone, and not on the size of the chunks, the number of kept levels, or which branches gave way. This is proved, so the places that another process decodes and how it goes on from them can't depend on any of these either.

**Each number now also says where its row stands in the text.** A number without a row leaves no place behind, so after one miss a number's position in the list is no longer its position in the text. The writer returns both, the text and for each number its place or "none".

**The choice of rule makes no difference in time that I can measure.** 256 numbers with repeats and misses, a plan with 128 blocks, splits on the last keys, median ms:

| Rows | Only the first list kept | CA32H, 2 levels | CA33H's rule, 3 earlier chunks, 1 use | The same, 2 uses |
| --- | --- | --- | --- | --- |
| Close | 90 | 105 | 84 | 83 |
| Scattered | 92 | 88 | 85 | 89 |

Single rounds go from 68 to 144 ms. Reading the plan and writing the text cost much more than selecting.

**One text stays the way to store several rows.** Another process reads all 216 rows in 259 ms, where their single texts take 14.6 s. Where the keys and numbers are known, asking again by number takes 103 ms and needs no text.

## 2. How it works

| Module | Content |
| --- | --- |
| `Many` | `write-rows`: the rule, the numbers, and out come the text and the places |
| `Right` | The theorems |
| `Controls` | Closed cases |
| `Program` | What the compiled comparison does. Not in the verified core |

- **Selecting** is CA33H's `replacing-pages`, chunk after chunk. A `Rule` holds its four numbers: levels, earlier chunks that count, uses that a half needs, and the size of a chunk less one.
- **The text** is CA33I's `text-of-all`, unchanged: one header with the plan, the fuel and the first decisions, how many places there are, and the places. So CA33I's reader opens it, with all of its refusals.
- **One index of the splits** serves the selection and the way from a row to its place.
- **`slots`** counts the places. A miss gets `nothing`.

## 3. What is proved

For every plan code, fuel, first decisions, keys, list of numbers and rule:

| Statement | Name |
| --- | --- |
| **Any two rules write the same text and the same places** | `same-text` |
| Both come from each number's own place | `by-numbers` |
| The text is the one that CA33I writes with its own caches, of any kind | `as-before` |
| **The text is opened, and for each number:** without a row it has no place. With one, the state at its place shows the row's result and goes on as the search does | `many-rows` |
| That state is the number's own (`state-of`), whatever else is asked. So a number that is asked for twice comes back as the same state | `many-rows` |

`many-rows` is about CA33I's `opened` with the same plan, fuel and first decisions. For all other requests CA33I's refusals hold, since the text is CA33I's.

## 4. Controls

Four rows, and the numbers 9, 1, 4, 3, 1. The numbers 9 and 4 have no row.

| Case | What happens | Name |
| --- | --- | --- |
| Places | None, 0, none, 1, 2 | `where-they-are` |
| What comes back | Row 1 with what is behind it, row 3 at the end, row 1 again | `come-back` |
| Five rules: no level, a half that needs no use, all in one chunk, single numbers, a window that is long enough for all | The text of CA33I, five times | `same-for-all` |
| Only misses | The text of an empty list | `nothing-there` |

| Wrong account | Refused file |
| --- | --- |
| The position among the numbers, taken as the place in the text: it is another row's | `PositionIsNoPlace` |
| A miss takes a place | `MissTakesNoPlace` |

Each has a right neighbour next to it. Seven faults planted in `Many.agda` were each refused, such as counting a miss, starting at 1, another fuel in the header, or one more number in a chunk.

## 5. Compiled

[`agda/ca33t/run.py`](../../agda/ca33t/run.py) uses CA33I's account in Python, with its own writer and strict reader.

**12,000 requests agree,** each with four rules drawn at random: the text symbol by symbol, the places, and three answers that a new process reads from each place. Read through the places, these are the answers for each number. Of 70,497 numbers 42,830 have no row, 8,856 requests have a repeat, and 4,070 have a miss in front of a row.

**Work,** in thousands, for 128 blocks with splits on the last keys. The rule looks at three earlier chunks:

| Rows | | First list only | CA32H, 2 levels | Rule, 1 use | Rule, 2 uses |
| --- | --- | ---: | ---: | ---: | ---: |
| 256 close: 102 different numbers, 40 misses | Labels for halves | 21.3 | 13.1 | 13.0 | 14.4 |
| | Numbers compared | 6.2 | 7.7 | 11.8 | 12.7 |
| 256 in a window that moves: 169 different | Labels for halves | 17.4 | 14.6 | 13.8 | 15.7 |
| | Numbers compared | 6.0 | 7.4 | 10.2 | 10.5 |
| 256 scattered: 241 different, 40 misses | Labels for halves | 122.7 | 116.9 | 117.2 | 117.5 |
| | Numbers compared | 2.7 | 4.1 | 4.2 | 5.4 |
| 128 single ones, two places in turn: 64 different, 24 misses | Labels for halves | 131.7 | 103.2 | | **45.2** |
| | Numbers compared | 1.8 | 1.9 | | 10.2 |

- **Scattered rows need up to nine times the labels of close ones,** with any rule. Kept branches can't help where each number goes its own way.
- **The rule saves labels in one case only,** as in CA33H: single rows from two places. There it takes less than half of CA32H's.
- **It doesn't show in the time.** The request alone has 49,000 digits to read, and the texts have 196,000 to 344,000 symbols to write.

**Times** in ms, whole process, median (least to most):

| | 32 blocks, close | 32 blocks, scattered | 128 blocks, close | 128 blocks, scattered |
| --- | --- | --- | --- | --- |
| Write, CA32H's 2 levels | 43 (31-49) | 39 (31-50) | 105 (68-124) | 88 (83-100) |
| Write, the rule, 3 earlier chunks, 2 uses | 36 (33-45) | 34 (31-45) | 83 (78-103) | 89 (75-116) |
| Read all, one answer from each place | 96 (84-124) | 87 (85-138) | 259 (237-360) | 283 (239-444) |
| The same from single texts | 2,730 | 2,881 | 14,564 | 15,873 |
| The same by number again | 28 (23-37) | 27 (26-36) | 103 (81-167) | 108 (96-168) |

- All 76 cases of writing are in [`times.txt`](../../agda/ca33t/times.txt). For one load the medians differ by up to 56%, and which rule is ahead changes from load to load and between two runs. So I read no order out of them.
- **Live data** while writing are at most 1.3 MB for 32 blocks and 4.7 MB for 128, the same for all rules. Reading takes 6.7 and 12.3 MB from one text, and 125 and 494 MB from single ones.

**How it was measured.** Seven rounds after a warm-up, the order mixed, a new process each time. Starting and stopping take about 5 ms. Four processors, with nothing else running that I started. A first run did all its rounds and then stopped while measuring memory, because frequent collections took over 120 s for the single texts. That figure now comes from GHC's usual collections, and everything was run again. Every output was compared. Counts are in [`recorded.txt`](../../agda/ca33t/recorded.txt), samples in [`raw.csv`](../../agda/ca33t/raw.csv).

## 6. Limits

- **A repeat is written again.** In the close load 107 of 256 numbers are different for 32 blocks, and each place has about 700 symbols. The places could point several numbers to one spot. That needs a search for earlier numbers, and changes the text.
- **The number of places stands in front of them,** so nothing behind the header can be written before all rows are selected. The format is CA33I's.
- **The list of places isn't in the text.** A process that needs it has to get it beside the text.
- As in CA33I, a text is no evidence of what anybody has read, and the first row waits until the whole text is checked.
- The plans that were timed have no guards, 32 or 128 blocks and names of up to 74 bits.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca33t/run.py record'`, and `measure 7 agda/ca33t/raw.csv` | As in section 5. By hand, not in CI. Run on main at `f27d4f0a` with CA33H's files from its PR |
| `mypy --strict agda/ca33t/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca33t/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory` with this base, and `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

After the recorded run the names of the rules were only worded differently, in `run.py` and `recorded.txt` alike.

**Trusted for section 5 only:** the reader of requests, the driver, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 8. Recommendation

1. **Choose the selection by its own needs.** The text is the same, so a client can change the rule at any time. CA32H's two levels are enough for writing.
2. **Hand the places to whoever asked by number.** Without them a miss moves all later rows.
3. **Change nothing shared.** Adopting the format stays Tim's decision, as CA33I says.

No decision of Tim's is needed for this step to land.
