# Report: step CA35S (the triple test inside the resumable client)

30 December 2026 · Claude for Timothy Barbour · Brief: CA35S in `doc/TASK-AGDA-CA35.md` (PR 1507) · Builds on [CA35D](REPORT-CA35D.md), [CA35K](REPORT-CA35K.md) and CA33F · Trace [`doc/trace/CA35S.md`](../trace/CA35S.md) · Base `b14331a2854d7c8ded0464c6457255e5b68eb63a` · Sources [`agda/clients/CA35S/`](../../agda/clients/CA35S), [`agda/test/refused/CA35S/`](../../agda/test/refused/CA35S), [`agda/ca35s/`](../../agda/ca35s)

## 1. Answer

**CA35D's test now works inside CA33F's client, and may pay for questions of its own from a budget.** Nothing is paid twice, the credit may come in any parts, and the limits are never wider than the client's own.

**The test is worth reading, but a further solve for it seldom is.** All 2,869,685 families of five blocks on three bits, with enough credit:

| | The number is known | Solves |
| --- | --- | --- |
| CA33F's client | 2,801,177 | 21,490,168 |
| The test read in the end, no probes | 2,845,817 | the same |
| Up to as many probes as it wants | 2,850,137 | 9,036 more |

A *probe* is a solve that only the test asks for. Of the 8,700 families with probes, 4,320 get their number that way. In the other 4,380 the probes find four blocks of which each three share something. Then pairs and triples can't tell the number to this test.

**If the budget is too small, the probes mostly tell nothing.** The test gives a number only when all that it needs is known. With twelve separate groups that need one probe each, eight probes leave the limits at 84 to 96. Twelve give 96.

## 2. How it works

| Step | What happens |
| --- | --- |
| 1 | The client pays for its own questions, as in CA33F, until it has none or its limits meet |
| 2 | If they don't meet, CA35D's verdict is read from the ledger. That costs no solve |
| 3 | If something is lacking and the budget isn't used up, one probe is paid |
| 4 | The client looks at its limits again, and goes on if it has a new question |

**The order of the probes:**

1. Pairs, since an empty pair frees every triple with it.
2. Groups of four neighbours. If one of the four triples is known to be empty, the group is passed. Otherwise its first triple without an answer is asked. So four blocks that share too much are found early.
3. The triples that only the sum needs.

**The order decides nothing.** Only CA35D's verdict on the ledger can give a number or name four blocks. The type `Told` asks for that verdict's equation.

An answer to a probe is kept under all six orders of its members. CA35K found that the client's limits can miss it otherwise.

## 3. What is proved

| Statement | Name |
| --- | --- |
| **No two questions that are paid have the same members,** whoever asks | `no-repeat`, `blocks-pay-once` |
| What was settled at the start is never paid | `known-not-paid` |
| **Credit in parts gives the same state as all at once** | `any-parts` |
| **Without a budget it is CA33F's client,** with the same limits and the same solves left | `original` |
| As long as that client would use all its solves, it is the same with a budget too | `same-while-busy` |
| **The limits are never wider than that client's** with the same solves | `not-wider` |
| Each solve is paid or left. Probes paid and budget left make up the budget | `all-spent`, `from-budget` |
| **The number of the union is between the limits,** for any credit, parts and budget | `around`, `union-around` |
| If solves are left, the limits meet, or the budget is used up, or four members are named of which each three really share something | `when-left` |
| So if of any four members three share nothing, and credit and budget are left, the number is known | `covered-known` |

The statements about credit, budget and repeats hold for any client of CA31R's kind and any certificate that asks one question at a time ([`Spent.agda`](../../agda/clients/CA35S/Spent.agda)). Those about the number hold for any members that each show finitely many things.

## 4. Controls

All hold by `refl`. Blocks have three bits x, y, z.

| Case | Result | Name |
| --- | --- | --- |
| **x = 0, x = 1, y = 0, z = 0, and x = y ≠ z,** no budget | 7 to 8 | `without-a-budget` |
| The same with one probe, and with a budget of nine | 8, one probe | `one-probe`, `not-more` |
| The credit ends just before the probe, or just after it | 7 to 8, or 8 | `to-the-solve` |
| The credit in five parts, one of them empty | The same, and the same questions | `in-parts` |
| **x = 0, y = 0, x = z, x ≠ z, and x = 0 with y = z** | 7 to 8. After two probes the four are named, and 16 solves stay left | `after-probes` |
| CA35D's triangle, and one block four times | The client's limits meet. No probe is paid | `client-is-enough` |
| A group with a pair that is known to be empty | It is passed | `known-zero`, `not-known` |
| A group of which three triples have answers | The fourth one is asked | `the-fourth` |

**Refused:** a number without a budget (`NoBudget`), four named after one probe (`OneProbeTooFew`), a question about a group that is done (`KnownZero`), payment for what the test lacks after the limits meet (`LimitsFirst`), and a certificate that tells the right number without CA35D's verdict (`NumberNotTold`). Each has a passing neighbour.

**Nineteen faults were planted in the code that computes.** Thirteen were refused by proofs or types and six by closed cases. Two of the six only change the order of asking. No case saw them at first, so two were added.

## 5. Compared with an account from the rows

[`run.py`](../../agda/ca35s/run.py) lists the rows of each block. It takes 66,372 families of five that stand for all on three bits, and 8,197 others with up to six blocks. Each runs in six ways: the client alone, without a budget, with a full one, with one of 0 to 2, the same with the credit in parts, and the test without the client.

**For each question that was paid the account checks that it told something new and that its members weren't paid before.** It also checks the limits, the budget, and that parts change nothing.

| | Five blocks | Others |
| --- | --- | --- |
| Families | 2,869,685 | 8,197 |
| The client's limits meet | 2,801,177 | 7,760 |
| Known with the test, no probes | 2,845,817 | 7,852 |
| Known with probes | 2,850,137 | 7,864 |
| Probes | 9,036 | 25 |
| Known also by the test alone | 2,076,084 | 6,771 |
| There the client pays, with probes | 14,712,382 | 19,909 |
| There the test alone pays | 15,413,483 | 22,079 |
| The client's limits meet, and it pays less than the test alone | 302,113 | 1,933 |
| They meet, and the test alone pays less | 0 | 0 |

**Where the client's limits meet and the test alone has the number too, the client never pays more in these families.** So it is right to let the client go first.

## 6. Counted and measured

The credit is enough for all pairs and triples. Median of seven rounds in ms for the whole process. "Cells" are looked up in the ledger. The verdict is read only where the client needs it.

| Blocks | Way | Limits | Solves | Of these probes | Cells | ms |
| --- | --- | --- | --- | --- | --- | --- |
| **40 blocks with two images** | CA33F's client | 512 | 58 | – | 16,945 | 14.1 |
|  | With the test | 512 | 58 | 0 | 16,945 | 12.8 |
|  | The test alone | none, four are named | 380 | 380 | 79,282 | 19.0 |
| 13 triangles and a block that shows everything | CA33F's client | 2,048 | 39 | – | 9,945 | 9.8 |
|  | With the test | 2,048 | 39 | 0 | 9,945 | 9.4 |
|  | The test alone | 2,048 | 91 | 91 | 24,193 | 13.5 |
| 13 triangles and a block that crosses them | CA33F's client | 1,648 | 104 | – | 45,058 | 25.0 |
|  | With the test | 1,648 | 104 | 0 | 45,058 | 21.6 |
|  | The test alone | 1,648 | 130 | 130 | 28,067 | 16.9 |
| **40 planes beside a triangle and a block that crosses it** | CA33F's client | 6,150 to 6,222 | 2,909 | – | 1,379,281 | 1,065 |
|  | With the test | 6,222 | 2,909 | 0 | 1,644,204 | 1,100 |
|  | The test alone | 6,222 | 2,909 | 2,909 | 475,725 | 307 |
| **12 groups of five, one probe for each** | CA33F's client | 84 to 96 | 180 | – | 130,685 | 117 |
|  | With up to 8 probes | 84 to 96 | 188 | 8 | 334,039 | 281 |
|  | With enough probes | 96 | 192 | 12 | 435,401 | 365 |
|  | The test alone | 96 | 192 | 192 | 28,284 | 32 |
| The same, and one more in which four share too much | CA33F's client | 91 to 104 | 192 | – | 152,995 | 145 |
|  | With enough probes | 91 to 104 | 194 | 2 | 227,605 | 201 |
|  | The test alone | none, four are named | 133 | 133 | 25,823 | 33 |

- **The ordinary limits finish sooner** in the first three. Then the test isn't read at all: exactly as many cells are looked up as by the client alone, and the ranges of the times overlap.
- **For the planes the ledger is enough,** as CA35D found. Reading it looks up a fifth more cells and costs no solve. The ranges of the times overlap.
- **A probe is dear, not for its solve but for the client's look at its limits after it.** Twelve probes take about 250 ms, and the 180 solves before them 117 ms.
- **Losing: where the test needs as many solves as the client, the test alone is about three times as fast.** It doesn't look at limits on the way. These solves are cheap. If a solve were dear, only their number would count.
- **For the 40 blocks with two images the four are named after 380 solves.** CA35D's plain way pays 2,660.

Times come from GHC's runtime, after a warm-up, interleaved, with a new process each time. Starting and stopping take 0.90 ms. Live data are at most 2.69 MB, measured in a further run with GHC's option `-G1` and frequent collections. Limits of 60 s and 2 GB weren't reached. The larger families' numbers were worked out by hand. Ranges and five more families are in [`times.txt`](../../agda/ca35s/times.txt), counts in [`recorded.txt`](../../agda/ca35s/recorded.txt), samples in [`raw.csv`](../../agda/ca35s/raw.csv).

## 7. Limits

- **The bounds in section 3 are about solves,** not about time. Times are measured, not proved.
- **If the credit or the budget runs out before the last probe, what the probes learned stays in the ledger,** but the limits seldom show it.
- **That the client never pays more than the test alone where its limits meet** was seen for small families. It isn't proved.
- **The verdict is made again after a list is done,** as in CA35D. It isn't kept up to date with each solve.

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the seven modules and the five refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca35s/run.py record'`, and `measure 7 agda/ca35s/raw.csv` | As in sections 5 and 6. By hand, not in CI |
| `mypy --strict agda/ca35s/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca35s/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base b14331a2…` and `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for sections 5 and 6 only:** the reader of requests, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 9. Recommendation

1. **Read the test when the client is done and its limits don't meet.** It costs no solve and gives 44,640 more numbers among the families of five.
2. **Leave the budget for probes at 0 unless the exact number matters.** Then give enough for all that is lacking, not a part.
3. **Where solves are cheap and the exact number is wanted, the test alone can be faster.**
4. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
