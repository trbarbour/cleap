# Report: step CA31R (solving in parts, with the smaller upper limit)

28 December 2026 · Claude for Timothy Barbour · Brief: CA31R in `doc/TASK-AGDA-CA31.md` (PR 1259) · Builds on [CA31E](REPORT-CA31E.md) and [CA31D](REPORT-CA31D.md) · Trace [`doc/trace/CA31R.md`](../trace/CA31R.md) · Base `067f8975fa1b3f043c7b0ded4667fcdcd6bac2c9` · Sources [`agda/clients/CA31R/`](../../agda/clients/CA31R), [`agda/test/refused/CA31R/`](../../agda/test/refused/CA31R), [`agda/ca31r/`](../../agda/ca31r)

## 1. Answer

**CA31E's client now works with CA31D's upper limit.** How the solves are divided still doesn't matter, and the best limits never get wider, though the plan is made again for each ledger. Both are proved.

**It is never worse than CA31E's client with the same solves.** This is proved for every number of solves, with the same looks.

| Blocks | The number | CA31E's client | Here |
| --- | --- | --- | --- |
| 40 in a ring, 780 solves | 640 | 640 to 656 | 640 to 640 |
| 2 rows and 38 columns of a table, 780 solves | 2,484 | 2,484 to 2,521 | 2,484 to 2,484 |
| Ten bits, each block says that one is 1, 165 solves | 1,023 | 896 to 2,816 | 896 to 1,792 |
| 8,197 small families: how often the number is known in the end | | 6,528 | 7,723 |

**Pairs and triples can't always decide, however many are solved.** CA31D's two families of four blocks show 7 and 8 tuples. Their clients have the same limits after any parts. Both 7 and 8 stay within them, so they never meet (`always-open`, `never-decided`).

## 2. How it works

**The client is CA31E's, with the limits as a parameter.** It is written for any ledger and any questions, so the theorems about parts don't depend on what is solved.

**A last source of questions follows the rounds.** CA31D lists for each block the triples that could still make the upper limit smaller. Here each block gets its best one, and then the list is made again with the answers. So every block has its first triple before any has a second one.

**The last source needs no fuel.** A client waits before each solve, and between two solves the list is made once. A client that is done either knows the number, or the last source has no question for it that is worth a solve (`opened-complete`, `resume-complete`).

**The caller says which rounds come first:**

- `three-first` has CA30R's three rounds, and is the one that is never worse than CA31E.
- `upper-first` solves one triple for each block before CA30R's own triples, which are for the lower limit. For the ten bits the last limits are known after 53 solves instead of 81.

## 3. What is proved

| Statement | Name |
| --- | --- |
| **Any parts give the same client and the same rest as their sum** | `parts-don't-matter`, `same-total` |
| **More solves only narrow the best limits,** whatever the plans in between are | `nested` |
| **The number is always between the best limits,** and between those for the moment | `union-around`, `around-now` |
| If the best limits meet, they are the number, and the client takes no more solves | `union-known`, `done-if-known` |
| **With `three-first` the limits are within those of CA31E's client,** after the same parts | `union-within-CA31E` |
| No question is paid twice, also not with its members in another order | `paid-once` |
| What is paid and what is left are what was given | `paid-and-left` |
| **Two families that give the same number for each block and each question have the same limits,** after any parts | `same-limits` |
| **So both numbers are within them. If the numbers differ, the limits never meet** | `both-inside`, `never-decided` |
| Nor can any other rule that reads the ledger give both numbers, after any questions in any order | `no-rule` |

The first two lines hold for any ledger, questions and limits. The others hold for any members with numbers, or for members that each show finitely many things, and all for CA27F's blocks. The enclosure and the last three lines hold for any rounds.

**CA31D's condition on a ledger is used** (`Sound`: no solved triple is too low), not CA30R's.

## 4. Controls

| Case | What it shows | Name |
| --- | --- | --- |
| Each two of three blocks share one tuple | CA31E's client ends with 3 to 4, this one with 3 to 3 | `triangle` |
| Four blocks over five bits | CA31D from the start again gives 14 to **15** after five solves and 14 to **16** after six. The client keeps 15 | `fresh-widens`, `never-widens` |
| Even and odd sums | 7 to 8 for both, with all ten questions solved. An eleventh solve is given back | `one-by-one`, `always-open` |
| The tuples in all four blocks | 1 in one family, 0 in the other. So one number more tells them apart | `four-tell` |
| Five bits | The triples that wait together: one for each block | `one-for-each` |
| A triple that can't help the upper limit | It isn't solved, though the limits don't meet | `gives-back` |
| All 2,197 triples of CA28P's blocks, one solve after the other | The number is always inside, the limits never get wider, and after four solves the upper limit is the number | `all-small` |

**Wrong on purpose:**

| Wrong | What happens | Name |
| --- | --- | --- |
| Only the limits of the newest plan are kept | They get wider | `moment-widens`, refused `NewPlanOnly` |
| The even sums are claimed to be decided | The upper limit is still 8 | Refused `Decided` |

Each has a right neighbour next to it. Ten faults planted in `Client.agda` and `Tight.agda` were each refused, among them CA30R's limits, a forgotten best limit, a solve that isn't paid, and a triple without a promise.

## 5. Compared with exhaustive counts

[`run.py`](../../agda/ca31r/run.py) lists the rows of each block, for families of up to six blocks of CA31D's two kinds. Both orders of rounds were run, with looks between the rounds, after each solve and after each three.

- **Everything a client keeps is the same for six divisions of the same number:** 49,182 clients.
- The number is between the limits after every solve, and they never got wider.
- With `three-first` they were within CA31E's after every solve. In the end they were always within CA31D's.
- **All 2,048 divisions of 0 to 11 solves** give the same limits for the even and the odd sums, for both orders and all three kinds of looks.

| Families, one solve after the other | Number |
| --- | --- |
| CA31D from the start again gets wider at some point | 502 |
| Of these, its upper limit gets larger | 3 |
| The number is known in the end, with looks between the rounds | 7,723 |
| The same with a look after each solve | 7,730 |
| With `upper-first`, the limits are at some point not within CA31E's | 354 |

**Between two looks the best limits are those of the last look.** So in 5,419 families CA31D from the start is narrower at some point if the client looks between the rounds only. With a look after each solve this was so in one family.

All families together take 39,089 solves with looks between the rounds and 38,156 with one after each solve. With `upper-first` it is 39,073 and 38,109. The shares say nothing about real queries.

## 6. Counted and measured

20 parts of 39 solves for 40 blocks, 19 parts of 9 for the ten bits. "Again" is CA31D from the start after each part. Counts are GHC's, times are the median of seven rounds in ms for the whole process.

| Blocks | Way | Solves | Looks | Upper limit | ms |
| --- | --- | --- | --- | --- | --- |
| 40 in a ring | Again | 8,190 | 101 | 640 | 1,581 |
| | CA31E's client, a look after every 39 | 780 | 24 | 656 | 172 |
| | Here, the same looks | 780 | 22 | 640 | 190 |
| | Here, looks between the rounds | 780 | 3 | 640 | 156 |
| 20 rows and 20 columns | Again | 8,190 | 102 | 2,502 | 378 |
| | CA31E's client, a look after every 39 | 780 | 24 | 2,521 | 77.0 |
| | Here, the same looks | 780 | 24 | 2,502 | 91.7 |
| | Here, looks between the rounds | 780 | 4 | 2,502 | 33.2 |
| 40 with two images | Again | 8,190 | 64 | 512 | 321 |
| | Here, a look after every 39 | 78 | 4 | 512 | 11.5 |
| | Here, looks between the rounds | 780 | 3 | 512 | 29.6 |
| Ten bits | Again | 1,704 | 111 | 1,792 | 48.4 |
| | CA31E's client, a look after every 9 | 81 | 13 | 2,816 | 4.8 |
| | Here, the same looks | 165 | 41 | 1,792 | 14.9 |
| | CA31D once, with all solves | 165 | 6 | 1,792 | 7.2 |

- **For 40 blocks the difference from CA31E is within the ranges of the samples.** CA31E's client looks as often, and each new look costs little more.
- **For the ten bits most of the work is wasted.** The last 84 solves tell nothing more, or 112 with `upper-first`. The client can't know that beforehand. A caller that watches the limits can stop.
- **The last source makes a look after each pass,** and a pass has at most one triple for each block. For the ten bits there are 28 passes. That is where CA31D once is faster.

Times come from GHC's runtime, after a warm-up, interleaved, with a new process each time. Starting and stopping take 0.60 ms, live data are at most 1.64 MB. Limits of 60 s and 2 GB weren't reached. Every output was compared, and checked against a number worked out by hand. Ranges are in [`times.txt`](../../agda/ca31r/times.txt), counts in [`recorded.txt`](../../agda/ca31r/recorded.txt), samples in [`raw.csv`](../../agda/ca31r/raw.csv).

## 7. Limits

- **`upper-first` can be behind CA31E for some solves,** because the lower limit waits. No theorem compares the two orders.
- **Not proved:** that the last limits are within CA31D's, and that the triples solved are the fewest. The first held in all comparisons.
- **The even and odd sums are written with three names,** as in CA31D. CA27F's blocks can't say that a sum of four bits is even.
- **The tuples in four blocks aren't asked for.** `four-tell` shows that they would decide this pair, and nothing about other families.
- As in CA31E, the client lives in one process and has no file format.

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the six modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca31r/run.py check'`, and `measure 7 agda/ca31r/raw.csv` | As in sections 5 and 6. By hand, not in CI |
| `mypy --strict agda/ca31r/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca31r/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory`, `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for sections 5 and 6 only:** the reader of requests, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 9. Recommendation

1. **Use this client with `three-first` instead of CA31E's** where an upper limit is wanted. It is never worse.
2. **Use `upper-first` where the upper limit matters more** and the blocks share much.
3. **Don't solve more pairs or triples to decide a union that stays open at the end.** Either accept the limits, or count the union in another way.
4. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
