# Report: step CA32T (a reader from the text of a selected row)

28 December 2026 · Claude for Timothy Barbour · Brief: CA32T in `doc/TASK-AGDA-CA32.md` (PR 1315) · Builds on [CA31T](REPORT-CA31T.md), [CA32H](REPORT-CA32H.md) and [CA32I](REPORT-CA32I.md) · Trace [`doc/trace/CA32T.md`](../trace/CA32T.md) · Base `73bb19a98bbc9efd3fbad2466d060bbc55da034a` · Sources [`agda/clients/CA32T/`](../../agda/clients/CA32T), [`agda/test/refused/CA32T/`](../../agda/test/refused/CA32T), [`agda/ca32t/`](../../agda/ca32t)

## 1. Answer

**A row that was asked for by its number can be handed to another process as a text, and that process goes on from it.** It gets the row's own result first, and then the results that the search has after it. This is proved for every plan of CA32I's kind, every request, fuel and list of first decisions, and it was run between compiled processes.

**The number of a row isn't its place in the search.** If a request names two keys in the other order than the plan draws them, row 1 is the answer after two others. A reader that takes the number for the place goes on with other answers, and nothing warns it. With the text this can't happen.

**The text gains independence, not speed.** The other process needs neither the number nor the keys that it belonged to. Asking again by the number took 43.7 ms for five requests to a plan with 32 blocks, and reading the text 88.4, since the text has the whole plan in it.

**Texts for many rows are costly for the same reason.** Five requests for 16 rows of that plan take 311 ms with the texts and 43.4 without.

## 2. What it does

| | First process | Text | Other process |
| --- | --- | --- | --- |
| Knows | The plan, fuel, first decisions; keys and a row number | CA32I's format: version, plan, fuel, first decisions, choices, row | The plan, fuel, first decisions; keys of its own, or none |
| Makes | The replies with CA32H's kept levels, and for each the place of its row | | The state at that place; then its own index, solved blocks and levels |

The plan is CA32I's `Code`, a finite plan whose results are lists of bits. That is the part that a stored plan and CA32H's row numbers have in common.

- **`numbered`** gives the replies to a list of numbers, each with its text.
- **`restored`** makes a `Reader` from a text, or says why not.
- **`read-on`** gives the next results in the order of the search.
- **`selected`** gives rows by number, for the reader's own keys, with texts again.

The index of splits, the solved blocks and the kept levels are never written. A process makes them when it first needs them.

## 3. What is proved

| Statement | Name |
| --- | --- |
| **Each reply's text is accepted, and the state behind it shows the reply's result** | `told-right`: `back-to`, `shows` |
| **From there the results are those that the search has after some number of answers** | `then`, with `passed` as that number |
| The text is the one that CA32I's reader writes at that state. So two requests that reach the same state have the same text, whatever their keys | `written`, `one-text` |
| **A reader in another process, for any keys of its own, starts with the reply's result, goes on with the search, and answers its own numbers as if it had asked them alone** | `from-number`: `first`, `results`, `numbers` |
| Any chunks and any number of levels give the same replies and texts | `numbered-exact` |
| Caches are right when they are made, and stay so after each question | `fresh-good`, `kept-good` |
| With another plan, fuel or list of first decisions the text is refused | `not-elsewhere`, `no-other-run` |

`passed` is only said to exist for a reply. It isn't a function of the row's number, as the next section shows.

## 4. Controls

All are closed cases that Agda computes.

- **`row-one`:** the text of row 1 of the smallest request with reversed keys is written by hand.
- **`goes-on`, `own-order`:** another process without any key goes on from it. One with the keys in the plan's order has the same row as number 2, with the same text.
- **`each-way`:** a plan with splits, a name twice and a first decision. Rows 0 to 7 are the answers after 0, 4, 2, 5, 1, 6, 3 and 7 others.
- **`elsewhere`:** another fuel, first decision or plan is refused.

**Where a number isn't a place:**

| Case | What happens | Name |
| --- | --- | --- |
| Two keys in the other order | Rows 1 and 2 change places | `crossed`, `wrong-suffix`, refused `NumberIsNoPlace` |
| A key that the plan doesn't draw | Two rows are one answer, and have one text | `one-place` |
| A key that the plan draws and nobody requests | It is 0 in every row, so later answers have no number | `not-requested` |

The right neighbour is `same-order`: with the plan's own order for this one block, the number is the place. Caches made for other keys are refused by their type (refused `OtherCaches`). 11 faults planted in `Reader.agda` were each refused, by the proofs or by a closed case.

## 5. Compiled

**12,000 requests agree** with an account in Python that follows each assignment on its own and writes the texts with CA32I's own account. They ask for 36,109 row numbers, and 14,227 have a row. Each of these texts went to a new process with other keys, fewer keys, one that nobody draws, or one twice. Status, answers and further rows were as expected. So were the same questions by the number and by reading from the start. 42,681 texts for another plan, fuel or first decision were refused.

**How often the number is wrong as a place:**

| Keys of the request | Rows | At another place |
| --- | --- | --- |
| In the plan's order | 2,758 | 1,230 |
| In the reversed order | 2,868 | 1,685 |
| With one that nobody draws | 3,356 | 2,441 |
| Without one | 2,428 | 1,192 |
| Mixed, one of them twice | 2,817 | 1,474 |

In each of these rows the answers from there differ too. The plan's own order doesn't help once there are splits.

**Time.** Median ms for five equal requests in one process, for the last row, keys in reversed order, names of about 70 bits:

| Plan | 16 rows | 16 rows with texts | On from the text | On by the number | From the start | From the text, and 16 rows with texts | By the number, and the same |
| --- | --- | --- | --- | --- | --- | --- | --- |
| One block of 4 names | 7.0 | 12.4 | 8.1 | 7.2 | 5.7 | 16.2 | 12.8 |
| One block of 18 names | 12.6 | 34.4 | 15.8 | 14.0 | 53.8 | 39.1 | 39.9 |
| 33 blocks of 2 names in a chain | 58.0 | 239 | 67.2 | 62.2 | 31.8 | 244 | 255 |
| 32 blocks of 4 names in a tree | 43.4 | 311 | 88.4 | 43.7 | 37.0 | 361 | 319 |

- **Going on from a row:** asking again by the number is the cheapest where reading from the start is long, and the text is close to it for one block (14.0 and 15.8 ms after 262,143 answers, from the start 53.8). For the two plans with many short blocks, reading from the start is the fastest of all, since few answers come before any row.
- **The solver.** With the text only the row's own block is solved. By the number all blocks are, since a number counts rows in every block: 1 start of the solver against 34 for 33 blocks. The texts of these plans cost more to read than that saves. Blocks with costly conditions would change this. None was tried.
- **Writing.** 16 texts of the plan with 32 blocks take 194,000 steps of writing digits, nearly all for the plan, 16 times.

**How it was measured.** Seven rounds after a warm-up, all ways mixed in each round, a new process each time. Starting and stopping take 4.2 ms. The machine was shared. A first run had wider ranges and the same picture, except that text and number changed places for 33 blocks. It was replaced by this one. Ranges, allocation and the most live data at any collection are in [`times.txt`](../../agda/ca32t/times.txt), samples in [`raw.csv`](../../agda/ca32t/raw.csv), counts in [`recorded.txt`](../../agda/ca32t/recorded.txt). Every output was compared, and the limit of 600 s wasn't reached.

## 6. Limits

- **Only plans whose results are lists of bits.** CA32I's format has no others.
- **The text is no proof that anybody read the row.** One written by hand is accepted if its place exists, as in CA32I.
- **All numbers count rows of the same fuel.** With more fuel a row may have another number, and the text of the old run is refused.
- **The timed plans have no conditions,** and no plan has more than 33 blocks.
- **That the caches are made late and once rests on how GHC compiles them.** The counts show it for these cases.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca32t/run.py record'`, then `time` | As in section 5. By hand, not in CI |
| `mypy --strict agda/ca32t/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca32t/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 73bb19a98bbc9efd3fbad2466d060bbc55da034a`, `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for section 5 only:** the reader of requests, the driver, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 8. Recommendation

1. **Hand on a text, never a row number,** when another process shall go on in the order of the search.
2. **Within one process keep the number and the keys.** Asking again costs no more than reading a text.
3. **If many rows need texts, write the plan once and a short place for each.** That is a new format and a step of its own.
4. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
