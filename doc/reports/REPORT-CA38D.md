# Report: step CA38D (an upper limit from the number of visible rows)

1 January 2027 · Claude for Timothy Barbour · Brief: CA38D in `doc/TASK-AGDA-CA38.md` (PR 1701) · Builds on [CA37R](REPORT-CA37R.md), [CA37G](REPORT-CA37G.md) and [CA37E](REPORT-CA37E.md) · Trace [`doc/trace/CA38D.md`](../trace/CA38D.md) · Base `ee6f58ca95016c5ff6ebb078d4919f7ee78657e3` · Sources [`agda/clients/CA38D/`](../../agda/clients/CA38D), [`agda/test/refused/CA38D/`](../../agda/test/refused/CA38D), [`agda/ca38d/`](../../agda/ca38d)

## 1. Answer

**The cap is right, and it costs next to nothing.** A union that shows *j* bits has at most 2^*j* rows, whatever the hidden names are. The smaller one of this and the current upper limit is found with a few doublings.

**It settles family 311 at 32, without the 63 direct solves.**

**But it helps few families.** It saves solves in 84 of the 3,000 held-out families when one turn does all. The caller then needs 55,330 solves after the ordinary client instead of 59,633, 7% fewer. Times don't change by more than they vary.

**The reason:** 1,274 unions have all 2^*j* rows, but the cap ends a count only when its lower limit has reached 2^*j* too. Most sums don't get that far before the last solves. Direct counting alone never gets there early: one solve a turn saves 618 of 121,695.

**So I suggest keeping the cap as a cheap first step, and not expecting much from it.** It never costs a solve of any kind.

## 2. What is proved

For all blocks with any hidden names, all sound ledgers and safe limits.

| Statement | Name |
| --- | --- |
| A list of rows of *j* bits in which none is repeated has at most 2^*j* rows. For no bits that is one | `Universe.no-more-rows` |
| So has the union of any family | `Universe.union-fits` |
| `below j h` is the smaller one of *h* and 2^*j* | `Universe.is-smaller` |
| Each power made for it is 1 or at most 2*h* | `Universe.none-is-large` |
| Safe limits stay safe with the cap | `Universe.capped-safe` |
| If the lower limit is 2^*j*, the limits meet, nothing more is paid, and that is the number | `Universe.full`, `Right.full-stops` |
| The number is between the limits after any budgets, in any number of turns | `Right.safe`, `good-turns`, `low-enough` |
| After one cap, each turn is CA37R's own. Further caps change nothing | `Right.once-is-enough`, `taken-over` |
| If the limits meet, a turn does nothing | `Right.stops` |
| Direct counting pays no more than its budgets, and enough budget gives the number | `Right.no-more-than`, `enough-ends` |
| For one direct count, better limits at the beginning never cost a solve, in any turns | `Fewer.never-more`, `from-the-start` |

**Not proved:** that the whole caller never pays more with the cap. It also divides a budget between regions. The comparison checks it for each family.

## 3. The client

`Client.Capped.turn` cuts the upper limit to 2^*j* and then takes CA37R's turn. So the cap is there before the first verdict, before the change to direct counting and at each later turn.

`once-is-enough` says that the first cap does it all. A caller needs the cap at later turns only if it takes over a count that began without it.

**A limit of that case:** regions that are already open keep the limits they began with. Only the limits for the whole are cut.

**The power stops early.** With 10^9 bits and an upper limit of 3, the powers made are 1, 2 and 4.

## 4. Why not for search results

A search can give a row more than once. One hidden name that may be anything, and no visible bit, gives two results, both the empty row. The cap is 1, and the number of results is 2 (`Controls.results-are-more`).

The theorem asks for a proof that no row is repeated. For results there is none, and Agda refuses the attempt (`ForResults`). Unions count different rows, so they have it.

## 5. Closed cases

| Blocks | Without the cap | With it |
| --- | --- | --- |
| Family 311, 5 bits | 9 fours, then 32 to 47, then 63 direct solves | 32 as soon as the fours are paid. Eight are enough |
| Family 311, taken over at 32 to 47 | 63 direct solves | 32 at the next turn, none paid |
| The chain, *b* = 0, 16 of 16 rows | 15 to 24, then 26 direct solves | 15 to 16, then the same 26 |
| The chain, *b* = 1, 15 of 16 rows | 15 to 24, then 26 direct solves | 15 to 16, then the same 26 |
| Three blocks with hidden names and no visible bit | 0 to 3 | 0 to 1, and 1 to 1 from the largest block |
| The full block twice, and a smaller one | 3 pairs | Nothing paid |

**Smallest negative control:** the chain. The sum gives 15 and the cap 16, so the cap can't tell 15 from 16.

**Refused,** each with a passing neighbour: the chain settled by the cap (`NotSettled`), the number of results under the cap (`Above`), and the theorem for repeated rows (`ForResults`).

## 6. All 3,000 families

[`run.py`](../../agda/ca38d/run.py) asks each way with the cap and without it. All give the number that the account finds from the rows. CA37R's model follows each way that only counts directly. With the cap, the caller pays the same things in the same order, and stops earlier.

| Width | Families | Unions with all rows |
| --- | --- | --- |
| 3 bits | 847 | 522 |
| 4 bits | 1,018 | 435 |
| 5 bits | 1,135 | 317 |

After the ordinary client, 438 upper limits are above the cap. With it, the limits of 73 of these families meet at once. The caller reads the sum's verdict as well, and there it has 75 more numbers than without the cap.

**Where the number is known,** for CA37R's caller with enough budget in one turn:

| Stage | Families without the cap | With it | Pairs and triples saved there | Fours saved | Direct solves saved |
| --- | --- | --- | --- | --- | --- |
| At the end of the client | 1,714 | 1,789 | 258 | 122 | 3,661 |
| With pairs and triples | 172 | 176 | 0 | 17 | 0 |
| With fours | 208 | 192 | 0 | 0 | 63 |
| At the change to direct counting | 87 | 91 | 0 | 0 | 182 |
| With direct solves | 819 | 752 | 0 | 0 | 0 |

- **Most of the gain comes at once,** before the sum goes on. That is 4,041 of the 4,303 solves saved.
- **Of the 819 families that needed direct solves,** the cap settles 67 without any.

**Solves after the ordinary client:**

| Way | Without the cap | With it | Families that pay less |
| --- | --- | --- | --- |
| The sum, then direct, one turn | 59,633 | 55,330 | 84 |
| The sum, then direct, four a turn | 59,376 | 55,076 | 92 |
| Direct by region after the client, one turn | 72,058 | 68,077 | 73 |
| The same, one solve a turn | 71,916 | 67,933 | 88 |
| Direct alone, one turn | 121,711 | 121,266 | 18 |
| The same, one solve a turn | 121,695 | 121,077 | 170 |

- **The ordinary client** pays 84,209 pairs and triples in the ways that use it, and direct counting alone pays none.
- **Direct alone in one turn** gains only where a single block has all rows.
- **Small turns matter a little.** The limits are read at the beginning of a turn, so a count in one turn can't stop in the middle.
- **Inside the ordinary client** a cap could save at most 3,523 of its 82,789 solves, in 403 families, if it looked at its limits after each solve. This client doesn't do that.

## 7. Times

A whole process that answers a request five times, or 300 families once: the median and range of seven rounds in mixed order after a warm-up. Starting takes 1 ms.

| First 300 held-out families | Without the cap, ms | With it, ms | Allocated, MB | With it |
| --- | --- | --- | --- | --- |
| The ordinary client alone | 296 (261 to 364) | 277 (263 to 361) | 473 | 473 |
| The sum, then direct, one turn | 634 (555 to 775) | 609 (543 to 735) | 906 | 880 |
| The sum, then direct, four a turn | 803 (613 to 843) | 632 (594 to 840) | 970 | 971 |
| Direct by region after the client, one turn | 515 (395 to 536) | 409 (389 to 559) | 862 | 847 |
| The same, four a turn | 448 (397 to 551) | 406 (386 to 567) | 865 | 850 |
| Direct alone, one turn | 201 (145 to 215) | 148 (142 to 207) | 527 | 527 |
| The same, four a turn | 168 (148 to 210) | 194 (146 to 209) | 531 | 531 |

**These times don't show a gain.** The same work differs by up to a third between rounds on this machine. Allocation is steadier: 3% less for the sum in one turn and the same in turns of four, 2% less for direct counting by region, and the same for direct counting alone.

Family 311 allocates 23 MB instead of 40 with the sum, and the same 17 MB when it is counted directly from the start. **Live data** is at most 2.3 MB in all runs, with the cap or without it.

[`recorded.txt`](../../agda/ca38d/recorded.txt) has the counts, [`times.txt`](../../agda/ca38d/times.txt) the other requests, and [`raw.csv`](../../agda/ca38d/raw.csv) the samples.

## 8. Limits, and what follows

- The families are random and show three to five bits. With more bits a full union is rarer, and the cap matters less.
- No block here shows all rows except in 18 families. A user's union with an unrestricted block is settled at once from its largest block.
- **For CA38R:** the cap belongs before the first solve, and once is enough. To gain more, direct counting would have to raise its lower limit sooner.

`run.py` is run by hand. CI checks the modules and the three refused files.

## 9. Commands

| Command, in `agda/` | Result |
| --- | --- |
| `bash caf2/run.sh roots $(grep '^clients' ca38d/roots.txt)` | Accepted |
| `python3 -B caf3/gate.py inventory --base ee6f58ca…` | Accepted |
| `bash scripts/check-trace.sh`, in the root | Accepted |
| `python3 ca38d/run.py check` in the toolchain's shell | The recorded text |
| `python3 ca38d/run.py measure 7 raw.csv`, the same | `times.txt` |
| `mypy --strict ca38d/run.py` | No issues |

Sixteen planted faults, each in a copy, are caught. Fifteen are refused by Agda. In the other one the power doesn't stop early, and the check runs out of memory at the huge width.
