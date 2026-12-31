# Report: step CA36H (CA35D's verdict carried through a probe)

30 December 2026 · Claude for Timothy Barbour · Brief: CA36H in `doc/TASK-AGDA-CA36.md` (PR 1571) · Builds on [CA35D](REPORT-CA35D.md) and [CA35S](REPORT-CA35S.md) · Trace [`doc/trace/CA36H.md`](../trace/CA36H.md) · Base `001d878051e87f7514eb0b44309bd2989dde4260` · Sources [`agda/clients/CA36H/`](../../agda/clients/CA36H), [`agda/test/refused/CA36H/`](../../agda/test/refused/CA36H), [`agda/ca36h/`](../../agda/ca36h)

## 1. Answer

**Yes, the verdict can be carried along.** CA35D's test goes through all pairs, triples and groups of four neighbours each time. Here only what is still open is kept and read again. It is proved that after every look the number is the same as by a fresh test, or missing in both.

| A look after each solve, beside other work | Cells read by a fresh test | Carried | Time added by a fresh test, ms | Carried, ms |
| --- | --- | --- | --- | --- |
| 12 separate regions, 192 looks | 931,446 | 12,154 | 312 | 8 |
| 40 blocks with two images, 380 looks | 5,091,919 | 2,419 | 1,017 | 14 |

**It pays off if there are many looks.** CA35S's client looks 13 times for the twelve regions. Then 76,236 cells become 10,524, but that is 27 ms of 404, and the ranges overlap.

## 2. How it works

| Stage | What is kept |
| --- | --- |
| Pairs | The sum of the pairs that have an answer, and a list of the others |
| Triples and fours | The sum of the triples of neighbours that have an answer, a list of the others, and the groups of four of which no three are known to share nothing |
| The end | The number, or four blocks of which each three share something. Then there is never a number |

**Triples are listed only once all pairs have answers.** So an empty pair takes all its triples and fours away before anybody looks at them. That is how it discharges several obligations at once, and nothing has to be taken back.

An answer never gets lost, so nothing that was passed is read again. A look can come after any number of solves. There are two ways:

| Look | Reads | Tells |
| --- | --- | --- |
| `glance` | Up to the first open triple and the first open group | Whether there is a number, and which |
| `sweep` | All that is open | Also exactly how many questions are missing |

The members are a list, so CA36S can use it for one region.

## 3. What is proved

| Statement | Name |
| --- | --- |
| **After a look of either kind the optional number is that of a fresh test on the same ledger** | `same-count` |
| What is carried fits the ledger after any solve, | `stands-still` |
| and after any look | `look-stands` |
| Looking again at the same ledger changes no number | `again-same` |
| **After a sweep the open questions are exactly those that the fresh test misses,** in the same order | `same-missing` |
| CA35S's client reaches the same states with it, for any parts of the credit, | `same-client` |
| **and has the same limits after each part** | `same-limits`, `blocks-same-limits` |
| A number is the size of the union | `is-the-union` |

They hold for any sound ledger, and `same-count` for any list of members. `same-limits` covers every state that the client reaches, with any budget, any parts and any kind of look after each.

**Not the same: the reason why there is no number.** The fresh test can name four blocks while pairs are still open. What is carried then waits for the pairs (`earlier-reasons`).

## 4. Controls

All hold by `refl`, in a module that no other one imports.

| Case | Result | Name |
| --- | --- | --- |
| **A late zero:** x = 0, y = 0, x ≠ y, and all tuples | With the pairs alone a triple and a group are open. The one empty triple gives 4 | `not-yet`, `late-zero` |
| An unchanged ledger, looked at again | The same | `unchanged` |
| x = 0, x = y, y = z, z = 1 | The fourth triple ends it: never a number | `named-late` |
| **Six planes, then four empty pairs** | The fresh test misses 35 questions, then 17. What is carried has 11 pairs open | `empty-pairs` |
| All pairs answered | 6 triples open, no group of four | `all-pairs-known` |
| Five of the six triples answered | A glance keeps 6, a sweep 1, as the fresh test. With the sixth both have 58 | `two-ways`, `both-the-same` |

**Refused:** a number before the one empty triple is known (`TooEarly`), a glance taken for a count (`GlanceIsNoCount`), and the fresh test's four before the pairs are known (`PairsComeFirst`). Each has a passing neighbour. Nineteen planted faults were each refused by a proof.

## 5. Compared

[`run.py`](../../agda/ca36h/run.py) has its own account of what is open, from the rows of each block. All pairs and triples are answered in groups of 0 to 4, in any order. After each group the fresh test and both looks are compared with it.

| | Five blocks on three bits | Others, up to six blocks |
| --- | --- | --- |
| Families | 8,297 (every eighth) | 8,197 |
| **Looks, all as predicted** | 99,592 | 67,919 |
| With a number | 17,249 | 15,866 |
| Never one | 13,881 | 10,620 |
| Families with an empty pair that takes two triples or more | 2,568 | 1,259 |
| The fresh test names four, the others wait for pairs | 7,985 | 6,416 |

## 6. Counted and measured

"Cells" are looked up in the ledger for the looks only, counted by GHC. Times are medians of seven rounds in ms for the whole process, with the solves.

| Request | Looks | Cells: fresh | Glance | Sweep | ms: no look | Fresh | Glance | Sweep |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| **12 regions, CA35S's client,** a look after each probe | 13 | 76,236 | 10,524 | 11,580 | 377 | 404 | 390 | 378 |
| 12 regions, the test alone, each solve | 192 | 931,446 | 12,154 | 88,488 | 25 | 337 | 33 | 65 |
| **The same, unchanged** | 101 | 504,899 | 8,485 | 19,808 | 23 | 185 | 29 | 38 |
| One region is too close | 133 | 722,147 | 8,608 | 52,727 | 27 | 295 | 37 | 51 |
| 13 triangles and a block that crosses them | 130 | 466,232 | 11,321 | 58,357 | 21 | 115 | 19 | 32 |
| **40 blocks with two images** | 380 | 5,091,919 | 2,419 | 145,681 | 24 | 1,041 | 38 | 76 |
| 12 blocks, each two share something and no three | 286 | 2,208,844 | 32,349 | **2,631,101** | 35 | 317 | 45 | 354 |
| 14 + 13 + 13 planes, each 100 solves | 30 | 2,862,015 | 81,407 | 524,591 | 292 | 1,218 | 339 | 457 |

- **A glance reads 7 to 2,100 times fewer cells.** All looks of a request together read as much as 0.2 to 4 fresh tests.
- **Losing: a sweep after each solve can read more than the fresh test.** With 12 blocks of which each two share something, all groups of four stay open for long. A sweep pays off only where the exact count is needed.
- **For the client's 13 looks the times overlap.** Its own work takes nearly all the time.
- **For the 13 triangles** a glance costs less than the spread of the times.

**Live data** are 0.35 to 2.7 MB. What is carried adds at most 0.25 MB, except for the planes: 2.5 instead of 1.5 MB, for the open triples of 40 blocks.

Times come from GHC's runtime, after a warm-up, interleaved, with a new process each time. Starting and stopping take 0.99 ms. Live data were measured in a further run with GHC's option `-G1` and frequent collections. Limits of 60 s and 2 GB weren't reached. All ways gave the same limits after each part. Ranges are in [`times.txt`](../../agda/ca36h/times.txt), counts in [`recorded.txt`](../../agda/ca36h/recorded.txt), samples in [`raw.csv`](../../agda/ca36h/raw.csv).

## 7. Limits

- **The numbers of cells are counted, not proved.** That a glance reads each answered question once is how it is built.
- **After a glance the lists aren't a count of what is missing.** They can still hold questions that have answers.
- **A look reads the whole family's list.** After a solve in one region the first open question may be in another. That is CA36S.
- **No reason earlier than the pairs.** A client that wants to stop early for four blocks must ask the fresh test.

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the six modules and the three refused files | Accepted, and refused with the messages they state |
| A copy of `Controls` with 5 in place of 4 in `late-zero`, by the audit's list of roots | Refused, so the closed proofs are still checked |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca36h/run.py check'`, and `measure 7 agda/ca36h/raw.csv` | As in sections 5 and 6. By hand, not in CI |
| `mypy --strict agda/ca36h/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca36h/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 001d8780…` and `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for sections 5 and 6 only:** the reader of requests, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 9. Recommendation

1. **Use `glance` where a client looks often,** and a sweep only before a count is shown.
2. **Keep CA35S's client as it is** for a few looks. It gains no time there.
3. **Build CA36S on `Carried` with one region's members.** `same-count` holds for them already.
4. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
