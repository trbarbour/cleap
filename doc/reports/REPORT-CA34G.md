# Report: step CA34G (a forest for each term)

29 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA34.md` (PR 1439), CA34G · Trace [`doc/trace/CA34G.md`](../trace/CA34G.md) · Base `792233c37b65f754441c27bf58c994f6867b4e09` · Sources [`agda/clients/CA34G/`](../../agda/clients/CA34G), [`agda/test/refused/CA34G/`](../../agda/test/refused/CA34G), [`agda/ca34g/`](../../agda/ca34g)

## 1. Answer

**A forest for each term can make the interval much tighter.** CA33G adds several terms to the weight of a tuple, and one forest served them all. If different terms are concentrated on different overlaps, no single forest suits them. For ten blocks of which each lies in two of four terms, the shared forest gives 8 to 28, and the separate forests give 16 to 16, which is the mass.

**The upper limit gets this almost for free.** All that two blocks have in common is solved once and kept, with a number for each term. The separate forests need the same pairs, so no further block is solved. That costs 7.6 ms instead of 6.9 for ten blocks of 256 possible tuples, of which 4.4 is starting the process.

**It is never worse above.** The upper limit of the separate forests is at most that of any single forest, in any order of the blocks. This is proved, given CA30E's test that each forest is a heaviest one. The test said yes in all 7,016 families.

**The lower limit costs more and isn't always better.** It needs three blocks at a time along the forest, and other forests ask for other triples: 130 solved blocks instead of 91. In 46 of the 7,016 families it was higher, and in 13 it was lower. The better limit of each term is always right and never worse than either.

**It seldom matters in small random families.** In 6,828 of the 7,016 the shared limits already were equal. Of the other 188, 92 got a tighter interval, and 28 an exact one.

**With few tuples, listing them is cheaper than any of this.** With 16 possible tuples it is. With 64 and twenty blocks, listing takes 15.9 ms, the shared limits 14.9 and the separate ones 21.1. With 256 all limits are ahead, by a factor of about three or more.

**Recommendation:** always take the upper limit from separate forests. Look at the lower limit of the shared one first, and work out the separate ones only if the interval is still open and matters. If there are only a few dozen possible tuples, list them. This stays a study; no landed module is changed.

## 2. How it works

| Module | Content |
| --- | --- |
| `Forests` | The table, the limits along a plan, and the ways |
| `Exact` | The theorems |
| `Controls` | Closed cases |
| `Program` | What the compiled comparison does. Not in the verified core |

**The table** (`measured`) has an entry for each block, each two and each three. An entry is the list of the masses in all terms, from one solution of the joint block and CA33G's one walk. It is a plain value whose entries are worked out when they are first read, so nobody has to say beforehand which triples are needed. Members can be asked for in any order.

**The plans** are CA30E's: an order of the blocks and a forest over them, grown from the heaviest edges (`grown-for`). The shared one looks at the added numbers, and a term's own one at its numbers only.

**The ways** differ only in which plan each term gets:

| Way | Lower limit | Upper limit |
| --- | --- | --- |
| `shared` | The shared forest | The shared forest |
| `separate` | Each term's own | Each term's own |
| `both` | The higher one in each term | The lower one in each term |
| `cheap` | The shared forest | Each term's own |

In all of them, limits are worked out for each term and then added, as in CA33G's `lower-by-terms`.

## 3. What is proved

| Statement | Name |
| --- | --- |
| The table has the masses of the joint blocks, for members in any order, also if one is named twice | `pair-right`, `triple-right`, `masses-right` |
| Along any plan, a term's limits are CA32G's for the blocks in that order | `lower-is`, `upper-is`, `one-plan` |
| **The added limits enclose the mass of the union, in each of the four ways** | `ENCLOSES` |
| `both` is within `shared` and within `separate` | `both-within` |
| **With the test, no single forest has a lower upper limit than the separate ones** | `never-above` |
| With the test for the added numbers, the shared forest is the best single one | `shared-best` |

All hold for every number of blocks, positions and terms, also none, and for every list of the union's tuples. The mass counts a tuple in each term that it has weight in, as in CA33G.

**What isn't true:** that the separate forests are never worse below. `lower-is-worse` is a case with six blocks.

## 4. Controls

| Case | What happens | Name |
| --- | --- | --- |
| **Three blocks, two terms that want different edges** | Shared 3 to 4, separate 3 to 3, the mass is 3 | `different-edges` |
| The same, with any single forest | At least 4 | `no-single-forest` |
| Each of the two terms alone | Exact | `each-alone` |
| **Terms that overlap** | All limits are 4. The union has three tuples, and one counts twice | `overlapping` |
| The same terms, other blocks | Shared 3 to 5, separate 4 to 4 | `both-ends` |
| **Separate forests that are worse below** | Shared 10 to 11, separate 9 to 11, `both` 10 to 11, the mass is 10 | `lower-is-worse` |
| **A term that is 0, first or last or alone; no term** | Nothing changes; 0 | `with-nought` |

| Wrong account | Refused file |
| --- | --- |
| One forest gives the same as one for each term | `OneForest` |
| A term is left out | `TermLeftOut` |
| The comparison with every single forest, without the test | `NoTest` |

I also planted eleven faults in copies of `Forests`, such as using the first term's numbers for every term, reading a triple as a pair, or taking the higher upper limit. Agda refused all eleven.

## 5. Compiled

[`agda/ca34g/run.py`](../../agda/ca34g/run.py) has the program print the forests that it chose. An account that lists the tuples of each block then checks each forest and works out both limits along it. It finds the greatest weight in Kruskal's way, where the program uses Prim's.

**7,016 families agree,** in all ways and with the mass of the union: 3,000 of CA33G's, 4,000 with more shared tuples, and 16 of the family below. 4,977 have two terms or more. In 4,078 a tuple has weight in two terms, and in 705 one term is 0 on every block beside others that aren't.

**The family for the times** has four terms, one for each choice of the first two bits, and each block has one condition on these two bits, six conditions in turn. So a block lies in two terms, and two blocks have one term or nothing in common. The other family has ten equal blocks, where the separate forests can't help.

**Work.** Ten blocks of different terms with 8 positions, and ten equal blocks with 16 terms. A reading of the table counts each step to the entry.

| Family | Way | Limits | Blocks solved | Readings for pairs | Readings for triples | Steps to sort edges |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| Different terms | upper, shared | 448 | 55 | 245 | 0 | 261 |
| | upper, separate | **256** | **55** | 716 | 0 | 870 |
| | `shared` | 128 to 448 | 91 | 1,325 | 204 | 261 |
| | `cheap` | 128 to 256 | 91 | 1,977 | 204 | 1,131 |
| | `separate` | **256 to 256** | 130 | 1,666 | 149 | 870 |
| | `both` | 256 to 256 | 130 | 2,991 | 353 | 1,131 |
| Equal, 16 terms | upper, shared | 98,004 | 55 | 318 | 0 | 54 |
| | upper, separate | 98,004 | 55 | 2,928 | 0 | 864 |
| | `shared` | 98,004 | 91 | 4,878 | 576 | 54 |
| | `both` | 98,004 | 91 | 12,366 | 1,152 | 918 |

**Time.** Milliseconds for one request in one new process, starting included: median (least to most) of seven rounds after a warm-up, the order mixed. A process without a request takes 4.4 (4.0 to 4.5). The number of possible tuples is 2 to the number of positions.

| Blocks | Positions | Upper, shared | Upper, separate | `shared` | `separate` | `both` | Union listed |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 10 | 4 | 5.3 (4.8 to 8.0) | 5.6 (4.6 to 7.2) | 6.0 (5.5 to 6.5) | 7.0 (6.7 to 9.0) | 7.2 (6.6 to 7.4) | **5.5** (4.8 to 6.4) |
| 10 | 6 | 5.7 (5.3 to 8.1) | 6.2 (5.7 to 7.4) | 7.2 (6.8 to 10.6) | 7.9 (7.6 to 10.8) | 8.1 (7.6 to 10.8) | 11.0 (10.6 to 11.4) |
| 10 | 8 | 6.9 (6.4 to 8.0) | 7.6 (6.8 to 8.2) | 8.4 (7.6 to 12.5) | 9.5 (9.0 to 12.3) | 9.7 (8.8 to 10.2) | 47.7 (47.2 to 72.4) |
| 10 | 10 | 7.4 (7.1 to 7.6) | 8.9 (8.2 to 10.9) | 10.1 (9.8 to 10.5) | 12.1 (11.3 to 18.2) | 11.8 (11.3 to 12.5) | 464 (462 to 467) |
| 10 | 32 | 23.5 (23.3 to 24.6) | 33.9 (32.9 to 36.0) | 48.4 (46.8 to 50.4) | 59.5 (58.4 to 60.9) | 57.7 (56.7 to 60.5) | |
| 20 | 4 | 7.2 (6.8 to 7.7) | 8.0 (7.5 to 8.9) | 11.4 (10.9 to 15.1) | 13.6 (13.3 to 14.5) | 14.4 (14.0 to 18.3) | **6.7** (6.2 to 8.2) |
| 20 | 6 | 9.1 (8.7 to 11.5) | 11.5 (11.1 to 15.8) | 14.9 (14.0 to 15.5) | 21.1 (20.1 to 23.2) | 20.1 (19.8 to 23.8) | **15.9** (15.3 to 16.2) |
| 20 | 8 | 10.6 (10.0 to 11.4) | 14.5 (14.1 to 17.5) | 22.7 (22.0 to 34.4) | 27.5 (26.2 to 29.4) | 31.5 (30.3 to 38.9) | 94.3 (91.6 to 125.9) |
| 20 | 32 | 72.0 (71.2 to 78.9) | 128 (125 to 147) | 228 (222 to 239) | 257 (253 to 268) | 285 (277 to 286) | |

**Where the terms agree nothing is gained.** For ten equal blocks with 16 terms, `both` takes 22.3 ms (21.3 to 31.0) and `shared` 20.5 (20.0 to 22.3).

**What this says:**

- **The further forests are arithmetic on numbers that are there.** For the upper limit no block is solved for them. Their cost grows with the number of terms and with the square of the number of blocks.
- **The tighter lower limit solves blocks,** here 39 more than the 91 of the shared one.
- **Listing wins with 16 possible tuples, and with 64 it lies between the two:** for twenty blocks it is cheaper than the separate forests and dearer than the shared one. From 256 on it is dearer than all.

**Live data** is higher with separate forests, since the numbers of the table stay until the last term has read them: 1.1 MB instead of 0.2 for the upper limit of twenty blocks with 8 positions, and 10.4 instead of 1.4 with 32. This is the most that a complete collection after each 64 kB found (`+RTS -A64k -G1`).

Four processors, and nothing else ran beside it. All cases are in `times.txt`, all rounds in `raw.csv`, and the counts in `recorded.txt`.

## 6. Limits

- The heaviest forest is the best one for the upper limit only. For the lower limit nobody looks for the best triples.
- The table holds the number of pairs times the number of terms, and that of triples as far as they are read.
- The family for the times was made so that the terms disagree. How often that happens in real requests isn't known.
- The program doesn't choose a way. The recommendation in section 1 is a rule for the caller.
- An entry has to be read from a list for each term, so many terms cost a little more than their number.

## 7. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=792233c37b65f754441c27bf58c994f6867b4e09 agda/scripts/check.sh` | I ran the parts that this step's files reach: `roots` and `clients` passed. Of the study parts I ran this step's own directories: each client accepted, each refused file refused for its reason, by `check.sh`'s own function. No file that the other groups read is changed since the base, and their landed state passed in CI. They are left to CI |
| `agda/caf2/run.sh roots` with the three modules named in `agda/ca34g/roots.txt` | Passed. They reach only the core's builtins |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca34g/run.py record'`, and `time` | As in section 5. By hand, not in CI |
| `python3 -m mypy --strict run.py` | Passed |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All verified modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. Left to CI: the same check on GitHub's machine.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 4 inside Agda, and the finite comparison of section 5. **Observed in compiled code:** the counts. **Measured:** times and live data. **Trusted for section 5 only:** the parts of the program that read and print, Agda's compiler, GHC and the Python accounts.
