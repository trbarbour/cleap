# Report: step CA32P (one question about four blocks together)

28 December 2026 · Claude for Timothy Barbour · Brief: CA32P in `doc/TASK-AGDA-CA32.md` (PR 1315) · Builds on [CA31R](REPORT-CA31R.md) and [CA31D](REPORT-CA31D.md) · Trace [`doc/trace/CA32P.md`](../trace/CA32P.md) · Base `be9e3a710e05983cd126d2d6187236abf04083e6` · Sources [`agda/clients/CA32P/`](../../agda/clients/CA32P), [`agda/test/refused/CA32P/`](../../agda/test/refused/CA32P), [`agda/ca32p/`](../../agda/ca32p)

## 1. Answer

**For four blocks CA31R's client now has a way out when pairs and triples can't decide.** It completes the six pairs and the four triples, and then asks once how many tuples all four share. That question has an allowance of its own.

| Four blocks, ten solves | The number | CA31R's client | With one question for the four |
| --- | --- | --- | --- |
| Even sums | 7 | 7 to 8 | 7 |
| Odd sums | 8 | 7 to 8 | 8 |

**With ten solves and one question the number is always known** (`ten-and-one`, `union-exact`). This is proved for any four blocks, and whatever the client did before.

**What isn't needed is given back.** If the limits met before, nothing is used up. If a triple is empty, the four share nothing, and the question stays.

**The fourth number can't be read off the ledger.** The two families above have the same ledger after any pairs and triples, and the four share 1 tuple and 0 (`no-inference`).

## 2. How it works

**The sum is written without a minus:**

> union + pairs + the four = singles + triples

The number is the right side less pairs and four, with one subtraction at the end. It can't go below zero, because the union is the difference.

**The way out starts from any ledger.** First each pair and each triple gets its number: from the ledger if it has it, and else with a solve. Then:

1. If the limits of CA31D's plan meet now, that is the number.
2. If a triple is 0, the number is the sum without the four.
3. Otherwise the four are asked for.

**If the solves run out, nothing is lost.** The ledger keeps the answers, the question isn't asked, and one can go on with more solves.

## 3. What is proved

| Statement | Name |
| --- | --- |
| **union + pairs + four = singles + triples,** for any four members | `four`, `all-numbers` |
| If a triple is empty, so is what the four share | `empty-triple` |
| A question that isn't worth a solve has its right number in the ledger, in any order of its members | `known-right` |
| **The number is between the limits,** whatever is allowed | `attempt-good`, `union-around` |
| **Ten solves and one question are always enough, and then both limits are the number** | `ten-and-one`, `union-exact` |
| At most one question for the four is used up, and only if it gives the number | `one-at-most` |
| If the limits met before, everything is given back | `all-given-back` |
| No pair or triple that is known is paid again | `known-not-paid` |
| No rule that reads the ledger gives the fourth number for both families | `no-inference` |

All hold for any four members that each show finitely many things, except the last one, which is about the two families. The first is CA28P's sum for three members, used twice: for three of them, and for what these share with the fourth.

## 4. Controls

| Case | What it shows | Name |
| --- | --- | --- |
| Even and odd sums, ten solves | 7 and 8 with the question, 7 to 8 for both without | `decides` |
| The client has four solves, or none | The way out completes the rest | `completes` |
| Seven solves, and later three | The question is kept, and nothing is paid twice | `goes-on` |
| Four equal blocks | The limits have met. Five solves and the question are given back | `already-known` |
| Three bits, one triple is empty | 6 to 7 without the way out, 7 with it, and the question is left | `not-asked` |
| CA31R's family that stops after nine solves | 27 to 28. The way out needs the tenth, and then the number is 28 | `one-more` |

**Wrong on purpose:**

| Wrong | What happens | Name |
| --- | --- | --- |
| The pairs are taken off before the triples are added | 8 less 12 stops at 0, and the sum is 6. The number is 2 | `too-early` |
| The four are asked for before the triples are complete | The sum is 26, and the number is 28 | `left-out` |
| The fourth number is taken over from a family with the same pairs and triples | It is 1 and not 0 | Refused `Inferred` |
| Nine solves | The limits don't meet | Refused `OneShort` |

Thirteen faults planted in `Escape.agda` were each refused, among them a sum without the four, a triple looked for in one order only, and a question used up when the solves ran out.

## 5. Compared with exhaustive counts

[`run.py`](../../agda/ca32p/run.py) lists the rows of each block, for 8,000 families of four blocks, with 45 allowances each.

- The number was between the limits in all 360,000 requests.
- With ten solves in all and a question it was always known.
- The question was never used up if the limits had met, if a triple was empty, or if the number wasn't known after it.

| The client's solves, then 10 more and one question | The client knows the number | Known without the question | Asked for the four | Solves in the way out |
| --- | --- | --- | --- | --- |
| 0 | 57 | 7,457 | 486 | 42,348 |
| 6 | 5,949 | 1,565 | 486 | 3,801 |
| 8 | 7,562 | 262 | 176 | 614 |
| 10 | 7,706 | 190 | 104 | 77 |

**It pays to let the client finish first.** The question was then asked in 104 families instead of 486. The shares say nothing about real queries.

## 6. Counted and measured, against a table of all rows

The table marks each row of each block in a tree with a place for each tuple, and counts the marks. The families are those of section 1 with more bits that are shown and that nothing is said of. Counts are GHC's, times are the median of seven rounds in ms for the whole process.

| Even sums, with so many more bits | The number | Rows in the table | The client, ms | With the question, ms | The table, ms |
| --- | --- | --- | --- | --- | --- |
| 0 | 7 | 16 | 1.22 | 1.23 | 0.94 |
| 5 | 224 | 512 | 1.50 | 1.73 | 1.50 |
| 9 | 3,584 | 8,192 | 2.04 | 2.43 | 17.1 |
| 13 | 57,344 | 131,072 | 2.73 | 3.15 | 877 |
| 60 | 8,070,450,532,247,928,832 | Not tried | 11.5 | 12.8 | Not tried |

- **For three bits the table is as good,** and no solving is needed. From about eight bits the way out is faster, since it lists no rows.
- **The question costs 0 to 2 ms here.** It is the largest joint block, with the names of all four. For the even sums it takes 91 steps along names in the store, after 281 for all the rest, and with 60 more bits 18,781 after 46,421.
- The odd sums and four blocks that each say that one of four bits is 1 behave alike.

Times come from GHC's runtime, after a warm-up, interleaved, with a new process each time. Starting and stopping take 0.81 ms. Live data are at most 0.47 MB for the client and 23.7 MB for the table, measured in a further run with frequent collections. Limits of 60 s and 2 GB weren't reached. Every output was compared, and checked against a number worked out by hand. Ranges are in [`times.txt`](../../agda/ca32p/times.txt), counts in [`recorded.txt`](../../agda/ca32p/recorded.txt), samples in [`raw.csv`](../../agda/ca32p/raw.csv).

## 7. Limits

- **For four blocks only.** For five, the same sum needs the four-way questions of all five choices and one of five blocks. In general that is 2^n - 1 numbers.
- **The way out completes all pairs and triples,** also those that couldn't matter if one knew the answer.
- Limits from a lower and an upper bound on the four aren't used. Only 0 is.
- Not proved: that the way out needs the fewest questions.

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the five modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca32p/run.py record'`, and `measure 7 agda/ca32p/raw.csv` | As in sections 5 and 6. By hand, not in CI |
| `mypy --strict agda/ca32p/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca32p/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory`, `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for sections 5 and 6 only:** the reader of requests, the table of all rows, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 9. Recommendation

1. **Use this for four blocks when the exact number is wanted:** CA31R's client first, and then the way out.
2. **For few bits take the table of all rows.**
3. **Don't extend it to many blocks as it is.** The number of questions doubles with each block.
4. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
