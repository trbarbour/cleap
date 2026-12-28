# Report: step CA31D (a smaller upper limit for a union, from two earlier blocks)

28 December 2026 · Claude for Timothy Barbour · Brief: CA31D in `doc/TASK-AGDA-CA31.md` (PR 1259) · Builds on [CA30R](REPORT-CA30R.md) and [CA30E](REPORT-CA30E.md) · Trace [`doc/trace/CA31D.md`](../trace/CA31D.md) · Base `c0e7d49f9158c8249a417565d5e62a1fa2ca18a7` · Sources [`agda/clients/CA31D/`](../../agda/clients/CA31D), [`agda/test/refused/CA31D/`](../../agda/test/refused/CA31D), [`agda/ca31d/`](../../agda/ca31d)

## 1. Answer

**The upper limit from two earlier blocks is proved for CA30R's ledgers.** It is never below the number of the union, whatever was solved. With the same ledger and plan it is never above CA30R's limit.

**For three blocks it is the number,** once the three pairs and the triple are solved. For more blocks it is the number when, for each block, two earlier ones hold all that it shares with any.

| Blocks | The number | CA30R's upper limit | Here | Solves: CA30R | Solves more |
| --- | --- | --- | --- | --- | --- |
| Three, each two share one tuple, none in all | 3 | 4 | 3 | 4 | 0 |
| Three bits, each block says that one is 1 | 7 | 8 | 7 | 4 | 0 |
| 40 in a ring | 640 | 656 | 640 | 780 | 0 |
| 2 rows and 38 columns of a table | 2,484 | 2,521 | 2,484 | 780 | 0 |
| 20 rows and 20 columns | 2,160 | 2,521 | 2,502 | 780 | 0 |
| Ten bits, each block says that one is 1 | 1,023 | 2,816 | 1,792 | 81 | 84 |

**It costs little.** With all pairs solved, 40 blocks take 0 to 4.4 ms more, of 5 to 120.

**No rule from these numbers can always decide.** Two families of four blocks have the same number for each block, pair and triple. One shows 7 tuples, the other 8. Both get the limits 7 to 8.

## 2. How it works

Let A and B come before X. What X shares with A or B is

> X∩A + X∩B − X∩A∩B

So it is safe to take off low numbers for the two pairs, and to add a **high** number for the triple. An unsolved triple has the smallest high number of its three pairs. For each block the best choice of one or two earlier blocks counts. Choices are never added up.

**Solving more triples.** CA30R's way runs first, with the whole allowance. It solves triples for its lower limit. What it leaves is for triples that can still make the upper limit smaller:

- The promise of a triple is what its two pairs would take off if it had only what is certain.
- For each block the best promise is solved first. When no promise is above the best choice so far, the rest needn't be solved.
- It stops when the two limits meet.

Triples don't change a pair, so the plan stays the same. No order is tried but the plan's.

## 3. What is proved

| Statement | Name |
| --- | --- |
| **Safe for every plan, after any questions in any order** | `savings-fit`, `after-questions` |
| **Safe for the program, with every allowance** | `solve-around`, `union-within` |
| **Never above CA30R's limit with the same ledger and plan.** This needs no premise about the ledger | `no-less-saved`, `no-higher` |
| Never worse than CA30R's program with the same allowance, for both limits | `solve-within`, `never-worse` |
| The number of an unsolved or solved triple is high enough | `possible-enough` |
| **It is the number** if the plan's questions are among those solved, and two earlier blocks hold what each one shares | `exactly-the-number`, `exact-after` |
| **So for up to three blocks, always** | `three-twofold`, `three-exact` |
| Every solve is paid for, and there are no more than allowed | `solve-reaches` |

**CA30R's condition on a ledger isn't enough here.** It says that a solved triple isn't too high. This limit also needs that it isn't too low (`Sound`). CA30R's questions give the true number, so every ledger they lead to has both (`solved-sound`).

**Not proved:** that the triples solved are the fewest, and that the limit is the best for its plan. The second is compared in section 5.

## 4. Controls

All of these hold by `refl`.

| Blocks | The number | With | CA30R | Here | Name |
| --- | --- | --- | --- | --- | --- |
| Each two share one tuple, all three don't | 3 | 3 pairs | 3–4 | 3–4 | `triangle` |
| | | and the triple | 3–4 | 3–3 | |
| Three bits | 7 | 3 pairs | 6–8 | 6–8 | `three-bits` |
| | | and the triple | 7–8 | 7–7 | |
| Four blocks, even sums | 7 | everything | | 7–8 | `undecided` |
| Four blocks, odd sums | 8 | everything | | 7–8 | `undecided` |

**The last two are the pair of the review, written with three names.** CA27F's blocks can't say that a sum of four bits is even. With x for a, y for a ≠ b, z for b ≠ c and w for c, the sum x + y + z + w is always even. If w stands for "c is 0", it is always odd. `same-numbers` checks all singles, pairs and triples.

Agda also checks all 2,197 triples of CA28P's thirteen blocks. With 0 to 3 solves the number is between the limits, and with 4 the upper limit is the number (`all-small`).

**Wrong on purpose:**

| Wrong | What happens | Name |
| --- | --- | --- |
| **CA30R's low number for the triple** | The limit is 6, and the number is 7 | `low-triple-fails`, refused `LowTriple` |
| All earlier blocks are taken off, and no triple is added | The limit is 0, and the number is 2 | `summed-fails` |
| The limit is claimed before the triple is solved | It is still 8 | Refused `UnknownTriple` |
| Even sums are claimed to be decided | It is still 8 | Refused `NotDecided` |

Each has a right neighbour next to it. Ten faults planted in `Two.agda` were each refused by a proof or a control, among them a low number instead of a high one, choices added up, any triple taken for the one asked for, a solve that isn't paid, and CA30R's limits forgotten.

## 5. Compared with exhaustive counts

[`run.py`](../../agda/ca31d/run.py) lists the rows of each block. **8,197 families of up to six blocks agree, each with every allowance,** 113,623 in all. Python also works out the best choice of one or two earlier blocks from the sets, along the plan that the program names. With all triples solved the program has the same limit each time.

| Families | Number |
| --- | --- |
| CA30R's upper limit isn't the number, with enough solves | 1,669 |
| This one isn't either | 282 |
| Of these, another order of the blocks would give it | 125 |
| Of these, no order gives it | 157 |
| Triples are solved after CA30R's way | 444 |
| They make the upper limit smaller than without | 215 |
| **One solve more makes the upper limit larger, at some point** | 3 |

In the 444 families the plans have 6,844 triples. 669 of them are solved after CA30R's way.

5,197 families are CA30R's kind, random with small images. 3,000 have large ones that overlap much. The shares say nothing about real queries.

## 6. Counted and measured

Counted by GHC. "Cells" are lookups in the ledger. "Asked" is how often a high number of a triple is asked for, and a low one. All pairs and triples are allowed. Median of seven rounds in ms for the whole process.

| 40 blocks | Solves | Solves more | Cells: CA30R | Cells more | Asked: high, low | ms: CA30R | ms: here |
| --- | --- | --- | --- | --- | --- | --- | --- |
| In a path | 780 | 0 | 12,591 | 0 | 0, 0 | 120.7 | 118.2 |
| In a ring | 780 | 0 | 28,607 | 7,528 | 1, 741 | 119.2 | 121.8 |
| 2 rows and 38 columns | 780 | 0 | 28,607 | 7,564 | 37, 741 | 19.1 | 21.8 |
| 20 rows and 20 columns | 780 | 0 | 32,090 | 15,111 | 57, 1,482 | 21.8 | 26.1 |
| With the same image | 39 | 0 | 8,424 | 0 | 0, 0 | 4.71 | 4.69 |

Where CA30R's limits meet, nothing is added. In the path and for the same image the two programs do the same work, and the differences are noise.

**Most of the added lookups aren't for the upper limit.** The low numbers asked for are those of CA30R's lower limit, which the program works out again along the same plan. A client that keeps CA30R's lower limit would save them. The high numbers need one lookup each.

**With no solve allowed the step costs the most for its size:** 1.5 to 2.0 ms more, for the same limits. Before a pair is solved there is nothing to take off.

**More solves can be a bad bargain.** For the ten bits, 84 triples more take the time from 2.9 to 5.0 ms. All triples have the same number there. Eight of them, one for each block after the second, would give the same limit, but nothing certain tells so beforehand.

Times come from GHC's runtime, after a warm-up, interleaved, with a new process each time. Starting and stopping take 0.41 ms, live data are at most 1.64 MB. Limits of 60 s and 2 GB weren't reached. Every output was compared, and checked against a number worked out by hand. Ranges are in [`times.txt`](../../agda/ca31d/times.txt), counts in [`recorded.txt`](../../agda/ca31d/recorded.txt), samples in [`raw.csv`](../../agda/ca31d/raw.csv).

## 7. Limits

- **The order matters.** 20 columns that each cross 20 rows share with 20 blocks, and only two of them count. The heaviest forest chooses the order, not this limit.
- **One solve more can make the upper limit larger,** because the plan changes. Both limits stay safe. CA31E and CA31R are about keeping the best ones.
- **A small rest of the allowance goes to the first blocks of the plan,** not to the best promise of all.

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the three refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca31d/run.py check'`, and `measure 7 agda/ca31d/raw.csv` | As in sections 5 and 6. By hand, not in CI |
| `mypy --strict agda/ca31d/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca31d/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base c0e7d49f9158c8249a417565d5e62a1fa2ca18a7`, `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for sections 5 and 6 only:** the reader of requests, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 9. Recommendation

1. **Use `Blocks.tighter` instead of CA30R's `Blocks.bounded`** where a client wants an upper limit for many blocks. It is never worse, and costs little beside the solves.
2. **For CA31R:** take `Sound` as the condition on a ledger, not CA30R's `Right`. Try one triple for each block first, before a second one for any.
3. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
