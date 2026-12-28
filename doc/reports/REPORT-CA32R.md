# Report: step CA32R (certified zeros together with the tighter upper limit)

28 December 2026 · Claude for Timothy Barbour · Brief: CA32R in `doc/TASK-AGDA-CA32.md` (PR 1315) · Builds on [CA32E](REPORT-CA32E.md), [CA32D](REPORT-CA32D.md) and [CA31R](REPORT-CA31R.md) · Trace [`doc/trace/CA32R.md`](../trace/CA32R.md) · Base `e391fb57d324871a2e0b74b87bf5825f4abbdd93` · Sources [`agda/clients/CA32R/`](../../agda/clients/CA32R), [`agda/test/refused/CA32R/`](../../agda/test/refused/CA32R), [`agda/ca32r/`](../../agda/ca32r)

## 1. Answer

**The two steps work together, and each does its own part.** CA32E's zeros save solves. CA32D's limit makes the upper limit smaller. In a table of rows and columns both count:

| 40 blocks | The number | CA31R | CA31R with zeros | Both |
| --- | --- | --- | --- | --- |
| **20 rows and 20 columns:** upper limit | 2,160 | 2,502 | 2,502 | **2,160** |
| Solves | | 780 | 400 | 400 |
| ms | | 113 | 66 | 63 |

**With the same zeros and the same solves the new client is never behind CA31R's.** This is proved for every choice of earlier blocks, and for all rounds and parts. Without zeros it holds against CA31R's client as it is.

**It can lose in solves.** CA31R's client gives back what it can't use. The new one goes on with triples that may lower its own limit, and sometimes they don't. In 110 of 8,197 small families it pays more and ends with the same limits.

**On the ring and on the parity families the new limit adds nothing.** The zeros do for the ring: 77 solves instead of 780.

## 2. How it works

1. All pairs are tested by position (CA32E). Those proved to be apart go into the ledger as zeros, and no solve is paid.
2. CA31R's client asks its rounds. At each look the upper limit is CA32D's, with all earlier blocks or with those that gain. The choice is a parameter.
3. **When CA31R's client has no question left, the triples for CA32D's choice come.** This goes on until none of them can lower the limit.

**The order in step 3 matters.** With CA32D's triples first, a family of six blocks has the limits 14 to 16 after 31 solves, where CA31R's client has 14 to 15 (`falls-behind`).

**All three prerequisites fitted as they are.** CA32E's proof that a ledger with zeros is sound (`zeros-sound`) is what CA32D's limit asks for (`Sound`). No theorem had to be restricted.

## 3. What is proved

| Statement | Name |
| --- | --- |
| **The number is between the limits, for every choice of earlier blocks,** every proof that pairs are apart, all rounds and parts | `union-around`, `Around.around` |
| If the limits meet, that is the number | `union-known` |
| **Never behind CA31R's client with the same zeros and solves** | `within-CA31R` |
| Never behind CA31R's client as it is, if no pair is tried | `within-CA31R-itself` |
| No solve is paid for a pair proved to be apart | `never-paid` |
| The general reason, for any ledger and questions: limits that are never wider, and the same questions as long as the other client has any | `Behind.never-behind` |

"Never behind" speaks of both limits. "Every choice" includes one that depends on the ledger.

**Not proved:** that the new client with zeros is never behind CA31R's without them. The plans can differ, as for CA32E. It held in section 5 for every family and every number of solves.

## 4. Controls

All hold by `refl`. The four columns are CA31R's client, the same with zeros, and the new one with zeros and all earlier blocks, or those that gain. In brackets: solves given back.

| Blocks | The number | CA31R | With zeros | All earlier | Those that gain | Name |
| --- | --- | --- | --- | --- | --- | --- |
| **Three columns and three rows,** 20 solves | 15 | 15 to 17 (5) | 15 to 17 (11) | 15 (11) | 15 (11) | `table` |
| A ring of four, 10 solves | 4 | 4 (4) | 4 (5) | 4 (5) | 4 (5) | `around` |
| **Parity, 11 solves** | 7, and 8 | 7 to 8 (1) | 7 to 8 (1) | 7 to 8 (1) | 7 to 8 (1) | `parity` |
| Four blocks, one pair apart, 10 solves | 29 | 29 to 30 (2) | 29 to 30 (3) | 29 (3) | 29 (3) | `one-solve-less` |
| **The new client loses,** 10 solves | 14 | 14 to 15 (1) | 14 to 15 (1) | 14 to 15 (0) | 14 to 15 (0) | `one-solve-lost` |
| Five blocks, 20 solves | 14 | 14 to 15 (7) | 14 to 15 (7) | 14 to 15 (7) | 14 (7) | `better-chosen` |

**Refused:** 15 as the upper limit for the table with CA31R's (`OldLimit`), 7 as the upper limit for a parity family (`Parity`), and CA32D's triples first as "never behind" (`ManyFirst`). Each has a passing neighbour. Twelve faults planted in `Combined.agda` and `Behind.agda` were each refused by a proof or a control.

## 5. Compared with exhaustive counts

[`run.py`](../../agda/ca32r/run.py) lists the rows of 8,197 families of up to six blocks. It checks six clients after every number of solves, with three settings of rounds and looks. In all of them:

- The number was between the limits, and more solves never widened these.
- The new client was never behind CA31R's with the same solves, also with zeros against without.
- If no tuple is in four blocks, the upper limit was the number in the end.
- Zeros never made the new client pay more.

With the round for the upper limit first, and looks between the rounds:

| Until the client has no question left | Solves | The number is known | The upper limit is the number |
| --- | --- | --- | --- |
| CA31R | 39,144 | 7,666 | 7,884 |
| CA31R with zeros | 36,203 | 7,670 | 7,884 |
| All earlier, with zeros | 36,539 | 7,742 | 7,983 |
| **Those that gain, with zeros** | 36,656 | 7,760 | 8,021 |

The last one pays more than CA31R's client in 179 families, and in 110 of these for the same limits. The families are made to overlap, so the shares say nothing about real queries.

## 6. Counted and measured

"Cells" are looked up in the ledger. "High" is how often a high number of a triple is asked for. Counted by GHC. Median of seven rounds in ms for the whole process, with a look after as many solves as there are further blocks. The table shows what is allowed for all pairs and triples, so each client stops by itself.

| Blocks | Way | Limits | Solves | Cells | High | ms |
| --- | --- | --- | --- | --- | --- | --- |
| **20 rows and 20 columns** | CA31R | 2,160 to 2,502 | 780 | 214,010 | 24,676 | 113 |
| | CA31R, zeros | 2,160 to 2,502 | 400 | 110,579 | 185 | 66 |
| | All earlier, zeros | 2,160 | 400 | 103,334 | 20,084 | 56 |
| | Those that gain, zeros | 2,160 | 400 | 123,309 | 40,059 | 63 |
| **Ring of 40** | CA31R | 640 | 780 | 114,630 | 1 | 216 |
| | Those that gain, zeros | 640 | 77 | 18,017 | 2 | 45 |
| **14 + 13 + 13 planes of a cube** | CA31R | 4,006 to 9,200 | 962 | 268,488 | 42,039 | 124 |
| | CA31R, zeros | 4,006 to 9,200 | 715 | 167,530 | 394 | 88 |
| | All earlier, zeros | 4,006 to 4,078 | 2,899 | 1,146,381 | 404,294 | 655 |
| | Those that gain, zeros | 4,006 to 4,078 | 2,899 | 1,434,069 | 615,178 | 873 |
| **Parity, even sums** | CA31R | 7 to 8 | 10 | 467 | 24 | 0.98 |
| | Those that gain, zeros | 7 to 8 | 10 | 549 | 52 | 1.07 |
| Ten bits, each block says that one is 1 | CA31R | 896 to 1,792 | 165 | 52,038 | 7,666 | 15.3 |
| | Those that gain, zeros | 896 to 1,792 | 165 | 55,254 | 10,288 | 16.4 |

- **The planes show the price.** The upper limit becomes the number, 4,078. That takes 2,899 solves and 0.9 s. With 780 solves allowed the limit is already 4,390, for 137 ms.
- **Losing in reads:** for ten bits and for parity 6% and 18% more cells are looked up, for the same limits.
- **All earlier or those that gain:** with enough solves they end alike here, and the first is quicker, 655 ms and not 873. With 780 solves for the planes the second is much better, 4,390 and not 6,694.
- For a path of 40 and for 40 blocks with two images the new limit adds nothing to the zeros, and costs nothing.

Times come from GHC's runtime, after a warm-up, interleaved, with a new process each time. Starting and stopping take 0.63 ms. Live data are at most 2.14 MB, measured in a further run with frequent collections. Limits of 60 s and 2 GB weren't reached. Every output was compared, and checked against a number worked out by hand. Ranges are in [`times.txt`](../../agda/ca32r/times.txt), counts in [`recorded.txt`](../../agda/ca32r/recorded.txt), samples in [`raw.csv`](../../agda/ca32r/raw.csv).

## 7. Limits

- **The last triples are asked for in one go for all blocks.** Between two looks a triple can be paid that an answer just made needless.
- **The lower limit gets nothing from CA32D.** For the planes it stays at 4,006.
- **A tuple in four or more blocks can leave a gap,** as in CA32D. For parity CA32P's question about four blocks is the way out.
- The test by position sees only conditions of the form "is 0" or "is 1".

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the five modules and the three refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca32r/run.py record'`, and `measure 7 agda/ca32r/raw.csv` | As in sections 5 and 6. By hand, not in CI |
| `mypy --strict agda/ca32r/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca32r/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory`, with the brief's base and with this step's, and `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for sections 5 and 6 only:** the reader of requests, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 9. Recommendation

1. **Use this client instead of CA31R's when the upper limit matters,** with zeros by position and those that gain. With the same solves it is never behind.
2. **Give it an allowance.** Without one it may pay many triples for the last bit of the upper limit.
3. **If solves are dear and the limits needn't be tighter,** take CA31R's client with zeros. It stops earlier.
4. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
