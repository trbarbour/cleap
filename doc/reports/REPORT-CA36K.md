# Report: step CA36K (why the interval can end wider)

30 December 2026 · Claude for Timothy Barbour · Brief: CA36K in `doc/TASK-AGDA-CA36.md` (PR 1571) · Builds on [CA35K](REPORT-CA35K.md) and [CA32D](REPORT-CA32D.md) · Trace [`doc/trace/CA36K.md`](../trace/CA36K.md) · Base `001d878051e87f7514eb0b44309bd2989dde4260` · Sources [`agda/clients/CA36K/`](../../agda/clients/CA36K), [`agda/test/refused/CA36K/`](../../agda/test/refused/CA36K), [`agda/ca36k/`](../../agda/ca36k)

## 1. Answer

**One more true answer can make the client's upper limit worse.** The cause is `if-gaining`, CA32D's choice of the earlier blocks that are taken together. It takes them one after the other, and each answer for a triple can change which ones it takes. The client alone looked at its limits before that answer came. With the queue it never looked at that moment.

**The smallest case found has five blocks of four bits, and one triple in the queue.** With enough credit for everything the client alone finds the number, 15. With the one extra answer it pays two solves more, has nothing left to ask, and ends with 15 to 16.

**With a choice that doesn't depend on the triples this can't happen,** and that is proved. If the second history ends with every answer of the first one, its limits are no wider, whoever paid, in what order, and whenever anybody looked. For the lower limit it holds with every choice.

**Looking once after all payments from the queue takes away nearly all of what CA35K's queue cost.** For 40 planes: 1.04 s and not 2.66 s, beside 0.88 s for the client alone.

## 2. The smallest case

The oldest block is 0. All pairs are paid first, and the plan is the same in both histories to the end. The client looks after each solve.

| | The client alone | One triple from the queue first |
| --- | --- | --- |
| Credit | 10 pairs and 7 more | 10 pairs, 1 for the queue, 7 more |
| Triples paid, in order | 0 1 3, 0 3 4 | **0 1 2**, 0 1 3, 0 3 4, 0 2 4 |
| Given back | 5 | 4 |
| Taken together for block 0 in the end | 1, 3 and 4 | 1, **2** and 4 |
| They save | 7 | 6 |
| Limits | **15 to 15** | **15 to 16** |

The first choice that differs is this one, for block 0. The answer for 0 1 2 makes room for block 2, which then keeps block 3 out.

**The same three payments in the same order can end either way.** If the queue pays 0 1 3 and 0 3 4, then somebody looks, and then it would pay 0 1 2, the number is known. If all three are one group, it isn't. With `all-earlier` both end with 15 to 16.

I searched by chance: 12,000 families of five blocks for each of 3, 4 and 5 bits, and 6,000 of four blocks for each, with one queued triple at a time. None with four blocks, or with three bits, ended wider. That isn't a proof that this case is the smallest.

## 3. What is proved

| Statement | Name |
| --- | --- |
| **Nothing is paid twice,** for any groups, any turns and any offers | `Paid.PAID-ONCE`, `Right.NO-REPEAT` |
| Each solve is paid or given back | `Paid.SPENT` |
| A client that is done has read the limits of its last ledger | `Paid.LOOKED`, `Right.READ-LAST` |
| **The union's number is always between the limits** | `Right.AROUND`, `UNION-AROUND` |
| Same pairs and at least the same triples give the same plan | `Inside.same-plan` |
| **And no lower lower limit,** for every choice | `Inside.LOWER` |
| **And no higher upper limit,** for a choice that doesn't depend on the triples | `Inside.UPPER`, `INSIDE`, `all-is-steady` |
| For `if-gaining` that is false | `Controls.gets-worse`, `tells-more`, `not-steady` |
| **Two histories from one state** | `Right.INCLUDED` |

`INCLUDED` needs: both start from the same state, reached from the opening; neither learns a pair after that; the second one has read its last ledger; it has an answer for each triple for which the first one has one; and the first one doesn't have the number from its four-block certificate. Then the second one's lower limit is no worse. Its upper limit isn't either if the choice is steady.

**Enough credit isn't enough.** The client asks only for triples that its choice needs, so the second history can be done without an answer that the first one has. The premise about answers has to be there. In the comparison below no family ended wider for want of it.

## 4. Compared with an independent account and model

[`run.py`](../../agda/ca36k/run.py) covers CA35K's 9,698 families of up to 7 blocks. The client pays the pairs, then the queue pays triples in groups, then the client goes on. All triples are offered in any order.

- **The account** follows each payment in its own ledger: none is paid twice, none is useless, and the queue reads and drops what it should. The same for moves by chance.
- **The model** works out plan, choices and limits from the rows of the blocks. It agrees at all 70,216 looks for 1,386 of the families.

With enough credit for all pairs and triples, and `if-gaining`:

| A look after | The client alone pays | Both pay | Families that end wider | Narrower |
| --- | --- | --- | --- | --- |
| Each payment | 45,124 | 45,683 | **2** | 1 |
| 2 payments | 45,466 | 46,116 | **2** | 0 |
| 4 payments | 45,769 | 46,498 | 0 | 0 |
| A full round | 46,006 | 46,792 | 0 | 0 |

**All four wider cases have the cause of section 2:** the same plan, and another choice for one block. [`recorded.txt`](../../agda/ca36k/recorded.txt) names them. With larger groups the client alone misses the good look too, so nothing is lost by comparison.

**With `all-earlier` no family ends wider,** at any distance between looks. But it isn't the better choice: 9,203 families end with the number, and with `if-gaining` 9,222.

**With a fixed credit it goes either way.** Both histories get all pairs and half of the triples that the client alone would pay:

| A look after | Wider with the queue | Narrower |
| --- | --- | --- |
| Each payment | 330 | 82 |
| 2 payments | 257 | 193 |
| 4 payments | 221 | 247 |
| A full round | 217 | 255 |

Wider here has another reason too. The queue's triples come in any order, and with half the credit some of the useful ones aren't paid.

## 5. Counted and measured

Up to 1,000 triples in the queue, after the client's pairs. `if-gaining`. The client looks after as many solves as there are further blocks. The limits at the end are the same in each row of a request.

| Request | The queue pays | Paid | Limits read | Cells | ms: median (range) | Allocated MB | Live MB |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 14 + 13 + 13 planes | Nothing | 2,899 | 76 | 1,401,881 | 879.09 (864.80-886.58) | 844.04 | 0.99 |
| | One at a time | 2,899 | 302 | 4,765,270 | 2657.63 (2605.85-2680.02) | 2133.15 | 2.10 |
| | In groups of 2 | 2,899 | 186 | 3,086,170 | 1841.77 (1816.82-1861.42) | 1332.00 | 1.94 |
| | In groups of 4 | 2,899 | 128 | 2,246,620 | 1444.49 (1426.09-1565.10) | 1270.56 | 1.87 |
| | **All in one group** | 2,899 | 71 | 1,421,545 | **1042.13** (1019.19-1096.27) | 845.31 | 1.89 |
| 40 lines in five directions | Nothing | 2,717 | 75 | 873,215 | 474.85 (467.06-485.74) | 590.04 | 0.57 |
| | One at a time | 2,638 | 381 | 3,957,114 | 2143.30 (2107.34-2209.28) | 3006.63 | 1.74 |
| | In groups of 2 | 2,638 | 223 | 2,364,864 | 1261.02 (1247.75-1323.52) | 1470.89 | 1.59 |
| | In groups of 4 | 2,638 | 144 | 1,568,732 | 933.77 (916.93-953.08) | 1317.96 | 1.51 |
| | **All in one group** | 2,638 | 65 | 772,600 | **494.31** (479.63-501.80) | 539.97 | 1.58 |
| 10 blocks with one bit each | Nothing | 165 | 40 | 55,798 | 16.07 (15.72-16.45) | 29.17 | 0.12 |
| | One at a time | 165 | 131 | 81,933 | 27.46 (26.90-27.81) | 36.21 | 0.20 |
| | **All in one group** | 165 | 11 | 10,714 | **8.87** (8.53-9.19) | 25.15 | 0.20 |

For the wheel, the path and the blocks with two images the client has the number after the pairs, so the queue isn't read, and all ways take the same to within 7 ms. All lines are in [`times.txt`](../../agda/ca36k/times.txt), and raw samples in [`raw.csv`](../../agda/ca36k/raw.csv).

Seven rounds after a warm-up, interleaved, on a quiet machine, for the whole process. Starting and stopping takes 0.6 ms. Live memory is the largest seen in one more run with frequent full collections. No run was stopped or left out. These are single programs on one machine, and not formal bounds.

## 6. Closed cases and refused files

`Controls.agda` has the two ledgers of section 2, and `Histories.agda` the whole histories, by `refl`. `Histories.agda` is a module of its own that no other one imports. The slowest one here, it took about 10 s by itself.

**Refused:** the number with the extra answer (`OneAnswerMore`), the same limits with one look at the end (`LookLater`), the theorem for `if-gaining` (`NotSteady`), and a triple that is paid twice in one group (`PaidAgain`). Each has a passing neighbour.

**Twelve faults planted in `Batches.agda` were each refused.** Two of them, about reads in vain, got through at first. So `three-times` was added, which refuses them.

## 7. Limits

- **`INCLUDED` is about what a history ends with.** It doesn't say that two histories end with the same answers.
- **Pairs are paid first.** Another pair can change the plan, and then the lower limit can get worse too. I saw that in a model of single ledgers with four blocks, and it isn't proved here.

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the seven modules and the four refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca36k/run.py record'`, and `measure 7 agda/ca36k/raw.csv` | As in sections 4 and 5. By hand, not in CI |
| `mypy --strict agda/ca36k/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca36k/roots.txt)`, paths under `agda/` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 001d8780…` and `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh clients` | Passed |
| The other parts of `agda/scripts/check.sh` | Not run locally. CI runs them on the PR |

**Trusted for sections 4 and 5 only:** the reader of requests, Agda's compiler, GHC and the Python account and model. No module declares a primitive or binds a builtin.

## 9. Recommendation

1. **Pay a queue's questions in one group, and look once.** It costs the least by far, and in the comparison no family ended wider.
2. **Keep `if-gaining`.** It finds more numbers than `all-earlier`, and what it loses here is 2 of 9,698 families.
3. **Don't take a later upper limit for the better one.** The client keeps the best it has seen, and that is needed.
4. **If the loss should go away altogether, keep the last choice and compare.** The earlier choice with the new answers is never worse than before. That is a proposal, and it would need each block's last choice to be stored.

No decision of Tim's is needed for this step to land.
