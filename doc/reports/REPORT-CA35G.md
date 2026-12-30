# Report: step CA35G (a lower limit that rises triple by triple)

30 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA35.md` (PR 1507), CA35G · Trace [`doc/trace/CA35G.md`](../trace/CA35G.md) · Base `7e6261fac493e606c37f0c6597398a549b8a5fa4` · Sources [`agda/clients/CA35G/`](../../agda/clients/CA35G), [`agda/test/refused/CA35G/`](../../agda/test/refused/CA35G), [`agda/ca35g/`](../../agda/ca35g)

## 1. Answer

**Yes. CA34G's lower limit can be had triple by triple.** A caller gives a budget of triples and gets an interval that holds the mass of the union, whatever the budget. Each further unit keeps or raises the lower limit, and with the whole agenda done it is CA34G's best one.

**It holds about half the live data of CA34G's way,** 2.4 MB against 4.5 MB for 30 blocks at 8 positions, because no solved triple is kept. Solving every triple this way takes about as long as all at once. Stopping early saves time when the blocks are many or long.

**Further triples often bring nothing.** Of 7,016 small families, 809 had triples besides the shared forest's, and in 47 of them the lower limit rose.

## 2. How it works

| Module | Content |
| --- | --- |
| `Refining` | The agenda, a row for each term, and `refine`, which takes a budget |
| `Exact` | The theorems |
| `Controls` | Closed cases |
| `Program` | What the compiled comparison does. Not in the verified core |

**The upper limits come first and stay.** Each term's own heaviest forest gives its upper limit, as in CA34G. That needs single blocks and pairs only.

**The agenda** (`agenda`) is a list. It names every triple that the shared forest or some term's own forest asks for, once, with its members in one fixed order. Beside it stands how often each forest asks for it. The shared forest's triples come first, then what the first term's forest asks for besides, and so on. A table with one place for each three blocks finds the forests that ask for a triple. No mass is in it.

**A row for each term** has two sums of triples: those of the shared forest and those of the term's own. Each gives a lower limit, in which missing triples count as 0. The higher one is taken (`bottom`).

**A unit of the budget** solves the next triple once, for all terms, and adds its masses to every sum that asked for it. Then the triple is forgotten.

**`opened` does the shared forest's triples** whatever they cost, and `spent` says how many they were. From there on `refine` takes a budget. What isn't needed is not spent.

## 3. What is proved

| Statement | Name |
| --- | --- |
| **The mass of the union is within the limits after any budget** | `ENCLOSES` |
| **Each term's lower limit only rises,** and its upper one stays | `MONOTONE` |
| **No triple is in the agenda twice,** whatever order its members were asked for in | `ONLY-ONCE` |
| Each triple done costs one unit, and never more than the budget is spent | `CHARGE`, `within-budget`, `what-is-left` |
| **A budget in two parts gives the same state** as at once | `SPLIT` |
| After `opened` the lower limit is at least CA34G's `shared` | `OPENED` |
| **With the whole agenda done** the lower limit is CA34G's `both`, and no budget gives more | `ALL-DONE`, `never-more` |
| The upper limit is CA34G's `separate` at every point | `TOP` |
| With CA30E's test for each term, no single forest has a lower upper limit | `CERTIFIED` |

All hold for every number of blocks, positions and terms, also none. Only `CERTIFIED` needs the test.

**`ONLY-ONCE` is about names of blocks.** Two equal blocks have two names, so a triple with one of them is another triple.

## 4. Controls

| Case | What happens | Name |
| --- | --- | --- |
| **Three blocks, three forests** | All ask for the same triple, and the agenda has it once | `one-for-all` |
| **Four blocks that need one more triple** | The shared forest's three triples give 3. The fourth gives 4, which is the mass and the upper limit | `one-more` |
| **A term's own forest that is worse below** | It gives 7 and the shared one 8, so 8 is kept. The sum goes 7, 7, 8, 8, 8, 10 and stays | `never-falls` |
| A budget that is too large, and one in two parts | The same state | `more-than-enough`, `in-parts` |
| No term, or no block | 0, and nothing to solve | `empty` |

| Wrong account | Refused file |
| --- | --- |
| A triple stands there for each forest that asks for it | `SharedPaidTwice` |
| A term's own forest replaces the shared limit | `WorseReplaces` |
| The shared forest's triples are enough | `TooFewTriples` |

Each refused file has a neighbour in it that is accepted. I also planted sixteen faults in copies of `Refining`, such as a triple that comes again for the next forest, members that aren't put in order, or the lower of the two limits. Agda refused all sixteen.

## 5. Compiled

[`agda/ca35g/run.py`](../../agda/ca35g/run.py) has the program print its forests, its agenda and the limits after each triple. An account that lists the tuples of each block builds the agenda again from the forests, as sets, and works out every limit from the triples that are done.

**7,016 families agree,** CA34G's, after each of 33,182 triples, and for two budgets each. A budget of 10¹² gives the same answer as the whole agenda and isn't counted down.

| Families | Number |
| --- | ---: |
| The agenda has more than the shared forest's triples | 809 |
| Two or more forests ask for the same triple | 4,033 |
| **A term's own forest is worse below than the shared one** | 16 |
| The lower limit rises after the shared forest's triples | 47 |
| It then reaches the mass | 23 |

Where it rises, the last rise needs 180 of 255 further triples, added over the 47 families.

**The other families** are CA34G's: four terms, one for each choice of the first two bits, and each block lies in two of them.

| Blocks | Shared triples | Further triples | The lower limit rises after so many further ones | Upper limit |
| ---: | ---: | ---: | --- | ---: |
| 10 | 36 | 39 | 8, then 12 after 3, 16 after 16 | 16 |
| 20 | 171 | 235 | 8, then 12 after 71, 16 after 169 | 16 |
| 30 | 406 | 628 | 8, then 12 after 193, 16 after 394 | 16 |

**The last third of the budget brings nothing here,** and the caller can see that: the interval is closed.

**Blocks and joint blocks solved,** for 30 blocks: 871 for CA34G's `cheap` (shared limit below), 1,499 for its `both`. The new way solves 465 before any triple, 871 with the shared forest's triples, 1,185 with half of the others and 1,499 with all. So nothing is solved twice, and each unit of the budget is one solve.

**Time and live data.** Each time is the median of seven interleaved rounds after a warm-up, for one new process, on a machine with four processors. Live data is the most that was held, from a separate run with a complete collection after each 64 kB. All rows with their spreads are in [`times.txt`](../../agda/ca35g/times.txt), the raw samples in [`raw.csv`](../../agda/ca35g/raw.csv). No run timed out.

| Blocks, positions | `cheap` | `both`, all at once | Shared triples | and half of the others | and all |
| --- | --- | --- | --- | --- | --- |
| 20, 8 | 22 ms, 1.3 MB | 28 ms, 1.9 MB | 21 ms, 1.1 MB | 24 ms, 1.1 MB | 26 ms, 1.1 MB |
| 30, 4 | 21 ms, 1.3 MB | 29 ms, 1.9 MB | 24 ms, 1.0 MB | 27 ms, 1.0 MB | 29 ms, 1.0 MB |
| 30, 8 | 48 ms, 2.9 MB | 64 ms, 4.5 MB | 44 ms, 2.4 MB | 52 ms, 2.4 MB | 55 ms, 2.4 MB |
| 30, 32 | 513 ms, 26 MB | 651 ms, 43 MB | 451 ms, 23 MB | 483 ms, 23 MB | 568 ms, 23 MB |

- **The live data doesn't grow with the budget.** It is that of the moment before the first triple, when the pairs are still in a table.
- **It has to be worked out step by step.** If the program reads the state only at the end (`L all`), the sums wait unevaluated, and 30 blocks at 8 positions hold 5.3 MB. The proofs can't show that.
- With 10 blocks, or with 16 terms that all have the same blocks, the times of all ways overlap. There it saves little.
- The spreads of `both` and of the new way with all triples overlap for 20 blocks, and for 30 blocks at 4 positions. In an earlier run they overlapped a little at 8 positions too. So I claim no gain in time from solving everything.

**The agenda costs little.** For 30 blocks, 60,598 steps change places in its table, and no block is solved for it. The table is also read once for each request, which wasn't counted.

## 6. Limits

- The agenda's table has a place for each three blocks, about n³/6 of them, whether a forest asks for it or not. That is 4,060 for 30 blocks. For several hundred blocks and few terms, another structure would be better.
- **Nobody knows beforehand whether further triples will help.** In 809 families there were some, and they helped in 47.
- The order of the agenda is fixed. The best one would need the masses of the triples. A triple with a pair that has no common tuple has mass 0 and could be left out without a solve. That isn't done here.
- The lower limit is that of the heaviest forests. Other forests may have better triples, as CA34G says.
- The pairs are still in a table while the forests are chosen, and that is most of the live data at the beginning.
- `opened` isn't bounded by the budget. `begun` with `refine` is.

## 7. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=7e6261fac493e606c37f0c6597398a549b8a5fa4 agda/scripts/check.sh` | Part `clients` passed on the base, and this step's own clients and refused files by the script's own functions. The parts `roots` and the study groups were left to CI |
| `agda/caf2/run.sh roots` with the three modules named in `agda/ca35g/roots.txt` | Passed. They reach only the core's builtins |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca35g/run.py record'`, and `time` | As in section 5. By hand, not in CI |
| `python3 -m mypy --strict run.py` | Passed |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All verified modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. Left to CI: the same check on GitHub's machine.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 4 inside Agda, and the finite comparison of section 5. **Observed in compiled code:** the counts. **Measured:** times and live data. **Trusted for section 5 only:** the parts of the program that read and print, Agda's compiler, GHC and the Python accounts.
