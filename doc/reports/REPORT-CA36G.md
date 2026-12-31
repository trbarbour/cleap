# Report: step CA36G (a sparse agenda for the lower limit that rises triple by triple)

30 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA36.md` (PR 1571), CA36G · Trace [`doc/trace/CA36G.md`](../trace/CA36G.md) · Base `001d878051e87f7514eb0b44309bd2989dde4260` · Sources [`agda/clients/CA36G/`](../../agda/clients/CA36G), [`agda/test/refused/CA36G/`](../../agda/test/refused/CA36G), [`agda/ca36g/`](../../agda/ca36g)

## 1. Answer

**CA35G's agenda can leave out every triple that has an empty pair, and nothing is lost.** The masses of all pairs are known before the agenda is made, so this needs no further solve. The final lower limit is the same, partial ones only rise, and each prefix of CA35G's agenda has a prefix of the sparse one with the same limits and at most as many solves.

**It pays where blocks lie apart.** For 60 blocks of which each shares tuples with only some others, 2,869 triples are left of 4,509. The table with its agenda takes 24 ms and not 70, and a whole run 161 ms and not 215. If no pair is empty, the table is still smaller, and the whole run takes as long as before.

**The table no longer has a place for each three blocks.** It holds chains that end behind the last triple that was asked for.

## 2. How it works

| Module | Content |
| --- | --- |
| `Sparse` | The chains, the test for an empty pair, the agenda, and the state from which CA35G's `refine` goes on |
| `Kept` | The sparse agenda is CA35G's one without the free triples, item by item |
| `Exact` | The theorems about limits and budgets |
| `Controls` | Closed cases |
| `Program` | What the compiled comparison does. Not in the verified core |

**Free** is a triple with a pair that has no mass in any term. The triple's tuples are among the pair's, so it has no mass either, and solving it would add 0. `wanted` drops it when a forest asks for it, before it reaches the table.

**Everything after the agenda is CA35G's:** the rows, `refine` with its budget, and the limits. So one unit of the budget is still one triple solved, but none of them is free.

## 3. What is proved

| Statement | Name |
| --- | --- |
| **The sparse agenda is CA35G's agenda without its free triples,** in the same order and with the same uses | `SAME-LIST`, `THE-SAME-BUT-FREE` |
| No triple is there twice, and none is free | `NO-REPEAT`, `NONE-FREE` |
| **A free triple has no mass** in any term | `FREE-IS-EMPTY` |
| **After g triples of CA35G's agenda the rows are those after the triples among them that aren't free** | `SAME-FOR-LESS` |
| These are never more than g | `kept-less` |
| The other way round, each sparse prefix is a prefix of CA35G's agenda | `AS-FAR` |
| **With the whole agenda done** the limits are CA34G's `both` below and `separate` above | `SAME-END` |
| **Each term's lower limit only rises,** and its upper one stays | `RISING`, `SAME-TOP` |
| The mass of the union is within the limits after any budget | `AROUND` |
| A budget in two parts gives the same state, and what is spent and what is left add up | `IN-PARTS`, `PAID` |
| After the shared forest's triples the lower limit is at least CA34G's `shared` | `SHARED-THERE` |

All hold for every number of blocks, positions and terms, also none. With CA30E's test for each term, no single forest has a lower upper limit (`NOT-ABOVE`).

## 4. Controls

| Case | Lower limits, CA35G's agenda | Sparse | Name |
| --- | --- | --- | --- |
| **Dense:** four blocks without a condition | Three triples | The same three | `dense` |
| **No useful triple:** two blocks where x is false, two where it is true | 4, 4, 4 | 4, and nothing to solve | `none-of-use` |
| **The last one raises the limit:** five blocks | 2, 2, 3, 3, 3, 3, 3, 4, 4 | 2, 3, 3, 4 | `last-raises` |
| CA35G's own cases | 4 and 14 triples | 2 and 3 triples | `before-too` |
| No term, or no block | 0 | 0 | `empty` |

| Wrong account | Refused file |
| --- | --- |
| A pair with no mass in the first of two terms is empty | `EmptyInOneTerm` |
| The sparse agenda is as long as CA35G's | `FreeOnesStay` |
| The last triple of the sparse agenda isn't needed | `LastLeftOut` |
| Both agendas have the same limit after the same number of triples | `SameBudgetSameLimit` |

Each refused file has a neighbour in it that is accepted. I also planted seventeen faults in copies of `Sparse`, such as a chain that ends too early, a test of one term only, or a triple that stays in the table and comes again. Agda refused all seventeen. The closed cases take well under a second, so they need no module of their own.

## 5. Compiled

[`agda/ca36g/run.py`](../../agda/ca36g/run.py) has the program print both agendas and the limits after each triple. An account that lists the tuples of each block builds the sparse agenda again, with a dictionary, and works out each limit.

**7,033 families agree:** the agenda with its order and uses, the limits after each triple, the limits after each prefix of CA35G's agenda, and two budgets each.

| Families | Number |
| --- | ---: |
| CA35G's agenda isn't empty | 5,274 |
| Nothing in it is free | 2,030 |
| **Everything in it is free** | 806 |
| Some triples are free and some aren't | 2,438 |
| The lower limit rises | 4,451 |
| **The last triple of the sparse agenda raises it** | 3,902 |

**Triples.** CA35G's agendas have 33,245, the sparse ones 22,244. Of these, 257 have no mass although each of their pairs has one. Up to the last rise, CA35G's agenda needs 23,464, of which 2,729 are free. The other 8,272 free ones come after the last rise, or in families where the limit never rises.

**Prefix by prefix, larger families.** "In different terms" are CA34G's: four terms, and each block lies in two of them.

| Family | Triples, CA35G's and sparse | The limit is final after, CA35G's | of these not free, and so sparse |
| --- | --- | ---: | ---: |
| 30 blocks, no pair empty | 406 and 406 | 406 | 406 |
| 30 blocks, only pairs share tuples | 104 and 0 | 0 | 0 |
| 30 blocks in different terms | 1,034 and 639 | 800 | 535 |
| 60 blocks in different terms | 4,509 and 2,869 | 3,445 | 2,365 |

In the first family only the last triple raises the limit above 0.

**Times, the table apart from the rest.** Each time is the median of seven interleaved rounds after a warm-up, for one new process, on a machine with four processors. "Table" is a run that makes the agenda and solves no triple, less a run without an agenda. "After it" is a run with all triples, less one that only makes the agenda. An empty run takes 4.0 ms.

| Family | Table: CA35G's, sparse | After it: CA35G's, sparse | Whole run: CA35G's, sparse |
| --- | --- | --- | --- |
| 30 blocks, no pair empty | 3.7 ms, 1.1 ms | 6.2 ms, 8.9 ms | 26.8 ms, 26.8 ms |
| 30, only pairs share tuples | 2.1 ms, 0.4 ms | 1.5 ms, nothing | 13.3 ms, 9.9 ms |
| 30 in different terms, 4 positions | 7.4 ms, 3.5 ms | 8.6 ms, 8.0 ms | 32.6 ms, 28.1 ms |
| 30 in different terms, 8 positions | 7.2 ms, 3.1 ms | 26.5 ms, 20.6 ms | 64.2 ms, 54.2 ms |
| 60 in different terms, 4 positions | 70 ms, 24 ms | 38 ms, 30 ms | 215 ms, 161 ms |

- **Differences of a few milliseconds are within the spread** of single runs. The bytes allocated are steadier. For the table they fall from 12.8 to 3.6 MB in the first family, from 9.7 to 0.4 in the second and from 188 to 49 in the last. After the table they are equal in the first family, so the 2.7 ms there are noise.
- For 30 blocks at 8 positions the spreads of the whole runs overlap, because one sparse run took 89 ms. In the second, third and last family they don't overlap.
- All rows with their spreads are in [`times.txt`](../../agda/ca36g/times.txt), the raw samples in [`raw.csv`](../../agda/ca36g/raw.csv). No run timed out.

**Live data hardly changes,** 4.0 and 3.7 MB for 60 blocks, and the same for 30. Most of it is the table of pairs. It is the most that was held, from a separate run with a complete collection after each 64 kB.

**Counts for 60 blocks.** 4,699 blocks and joint blocks are solved, not 6,339. The sparse table takes 313,908 steps to change places and 193,115 to read them. CA35G's takes 486,603 to change places, and its reading steps weren't counted. The test looks at 18,007 pairs and takes 137,505 steps in the table of pairs for that.

## 6. Limits

- **A triple can have full pairs and still no mass.** It stays in the agenda and costs a solve. To see it beforehand needs more than the masses of pairs.
- A pair counts as empty only if it has no mass in every term. A triple that is empty in some terms is solved for all.
- A place is found by walking along the chains, up to three times the number of blocks. A balanced tree would take fewer steps, but its proofs would be longer.
- Nobody knows beforehand which of the remaining triples raise the limit.
- The other limits of CA35G's step stay: the order is fixed, and the forests are the heaviest ones.
- CA35G's client is unchanged. Whether it should use this agenda is a separate decision.

## 7. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=001d878051e87f7514eb0b44309bd2989dde4260 agda/scripts/check.sh` | Part `clients` passed on the base, and this step's refused files by the script's own function. The inventory gate passed. The whole part `roots` and the study groups were left to CI |
| `agda/caf2/run.sh roots` with the four modules named in `agda/ca36g/roots.txt` | Passed. They reach only the core's builtins |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca36g/run.py record'`, and `time` | As in section 5. By hand, not in CI |
| `python3 -m mypy --strict run.py` | Passed |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All verified modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. Left to CI: the same check on GitHub's machine.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 4 inside Agda, and the finite comparison of section 5. **Observed in compiled code:** the counts. **Measured:** times and live data. **Trusted for section 5 only:** the parts of the program that read and print, Agda's compiler, GHC and the Python accounts.
