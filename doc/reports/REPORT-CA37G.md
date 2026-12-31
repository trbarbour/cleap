# Report: step CA37G (a budget for direct counting)

31 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA37.md` (PR 1637), CA37G · Trace [`doc/trace/CA37G.md`](../trace/CA37G.md) · Base `d9903a84b871aaf2d4d1d959928b16f54725d6b1` · Sources [`agda/clients/CA37G/`](../../agda/clients/CA37G), [`agda/test/refused/CA37G/`](../../agda/test/refused/CA37G), [`agda/ca37g/`](../../agda/ca37g)

## 1. Answer

**Direct counting now has a proof and a budget.** It can stop after any solve with safe limits and go on later without paying twice. When it ends, both limits are the number of tuples in the union.

**It is much faster than the unproved count of CA36R where many blocks overlap.** Nine blocks that all share something take 26 ms and not 2,234, and nineteen blocks with long hidden names take 18 ms and not 837. The reason is that a joint block is replaced by a small one with the same tuples before it goes into the next solve.

**It often beats the ordinary client too, but not always.** Twelve rings take 16 ms and not 47, and the count gives the number where the client leaves 84 to 96. If the ordinary limits meet at once, the client is faster, 2.0 ms against 4.9.

**A small budget says little.** After 50 solves the limits for twelve rings are 4 to 189. So a caller who can't pay for the whole count should ask the ordinary client first and hand its limits over.

## 2. How it works

| Module | Content |
| --- | --- |
| `Walk` | The count as a value that can stop, for any members and any way to solve two of them together. Limits, budgets, payments |
| `Packed` | The same for blocks. What a solve leaves becomes a small block again |
| `Turns` | What a budget pays for |
| `Right` | The number and the limits, for any members that obey three laws |
| `OfBlocks` | The laws for blocks, and the theorems for every family |
| `Controls` | Closed cases |
| `Program` | What the compiled comparison does. Not in the verified core |

**One identity.** The first block brings its own tuples less those that the others show too. Then come the others alone. What the others show of the first block is again a union, of its joint blocks with each of them. So each subtraction takes a part of one block from that block's number, and never cuts anything off.

**An empty joint block drops all its extensions.** It isn't put into the inner union, so no choice that contains these two is ever solved. The solve is paid and counted as empty.

**A block that is covered ends its part.** If a joint block has as many tuples as the first block, the others show all of it. It brings nothing, and the inner union isn't counted.

**The small block.** CA35F's solver gives each position a free bit, its opposite or a constant. That is written as a block with one name for each position and one for each free bit. Hidden names and old conditions are gone. The count comes from the same solve.

**The limits** are read from the work itself, from the inside to the outside. The best ones so far are kept.

## 3. What is proved

| Statement | Name |
| --- | --- |
| **When the work is done, both limits are the length of the union** | `counted-right` |
| **After any budgets the length is between the limits** | `around`, `unknown-around` |
| k blocks that show something need at most 2^k - k - 1 solves, one for each choice of two or more. **With that budget the number is known** | `one-turn`, `from-unknown`, `all-choices` |
| Each subtraction is from a number that is at least as large | `shared-inside`, `one-member` |
| A budget is paid in full, or the work is done and no more was paid | `charged` |
| **Work that is stopped and gone on with (`go`) does and pays the same as with both budgets at once,** also for the empty solves. This is about the work without the test whether the limits meet | `in-parts` |
| A turn never makes the limits wider. If they meet, it pays nothing | `narrower`, `no-need` |
| The small block shows the same tuples as the solution it is made from | `packed-shows` |

**Several turns can pay less than one.** `turn` pays nothing if the limits have met, although work is left, and only a new turn makes that test. Take three blocks of one bit, visited in this order: no condition, x is 0, x is 1. One turn with 4 pays 4 solves, 2 of them empty. Turns with 3 and 1 pay 3, 1 of them empty, because the limits meet after the third one. That turns never pay more than one turn is checked in section 5 and not proved.

These hold for every number of blocks, of positions and of hidden names, for every list of budgets, and from any safe limits. The solves of each block by itself aren't part of the budget: there is one for each block.

Not proved: that no choice of blocks is solved twice. The model checks it in section 5.

## 4. Controls

| Case | Limits, empty solves, all solves | Name |
| --- | --- | --- |
| **A ring of four, 11 solves** | 7 and 7, 0, 11 | `ring` |
| The same with 10, and with 5 | 5 to 9, and 4 to 14 | `too-small` |
| The same in parts of 3, 0, 4 and 4 | As with 11 at once | `in-parts` |
| Five blocks that are the same | 1 and 1, 0, 4 | `same-five` |
| **Three blocks that share something and one apart from two of them** | 8 and 8, 2, 14 | `skipped` |
| A block that shows nothing beside the ring | As without it | `with-none` |
| No block, and one | 0 and 4, nothing paid | `few` |
| Limits that meet before | Nothing paid | `nothing-to-do` |
| Three blocks of one bit, 4 solves at once, and 3 and then 1 | 2 and 2 both times; 2 empty of 4, and 1 empty of 3 | `less-in-turns` |

| Wrong account | Refused file |
| --- | --- |
| Ten solves are enough for the ring | `StopsEarly` |
| A solve that finds nothing in common isn't paid | `EmptyIsFree` |
| The solves before a stop are paid again after it | `PaidAgain` |

Each refused file has a neighbour in it that is accepted. I also planted twenty faults in copies of `Walk` and `Packed`. Agda refused eighteen at first. The other two made limits wider without making them wrong, and `found-counts` was added for them, which refuses both. The closed cases take well under a second, so they need no module of their own.

## 5. Compiled

[`agda/ca37g/run.py`](../../agda/ca37g/run.py) compares the program with a model in Python that shares no code with it. The model lists the tuples of each block, keeps a stack of open unions and notes which blocks each solve is for. For the larger families it counts with classes of names instead.

**10,000 families agree** in the limits, the solves and the empty ones, after every turn, in one turn and in several.

| Families | Number | Blocks that show something | Solves | Empty ones | One for each choice |
| --- | ---: | ---: | ---: | ---: | ---: |
| CA35F's comparison | 8,000 | 28,472 | 43,268 | 12,694 | 65,896 |
| 5 to 9 blocks, of which some four share a tuple | 1,500 | 10,542 | 61,313 | 16,543 | 265,398 |
| The same, with repeated blocks and an empty one | 500 | 4,494 | 28,110 | 7,114 | 431,006 |

In none of them is a choice of blocks solved twice. 15,474 turns stopped before the end. In 7 the limits met before the work was done, so the rest was never paid.

**Matched demand.** Each way gets what it needs to end. "Joint solves" are of two or more blocks together. "Conditions" are all that the solver takes in, those of single blocks included.

| Family | The number | The client: limits, joint solves, conditions | With CA36R's fours | This count: joint solves, empty, conditions | The unproved count: conditions |
| --- | ---: | --- | --- | --- | ---: |
| 24 blocks, the ordinary limits meet | 80 | 80, 0, 128 | The same | 276, 276, 4,944 | 4,004 |
| 12 separate rings, 48 blocks | 84 | 84-96, 120, 2,856 | 84, 132, 3,348 | 1,188, 1,056, 22,756 | 18,964 |
| 12 fives, 60 blocks | 96 | 84-96, 144, 3,096 | 96, 168, 3,816 | 1,464, 1,332, 27,744 | 30,382 |
| 16 fours with a common triple, 19 blocks | 112 | 112-128, 100, 1,759 | 112, 116, 1,968 | 236, 120, 4,767 | 5,159 |
| The same with long hidden names | 112 | 112-128, 220, 42,523 | 112, 236, 44,195 | 236, 120, **6,230** | 57,904 |
| 7 blocks, all overlap | 127 | 112-176, 56, 791 | 112-176, 91, 1,411 | 120, 0, 2,527 | 7,855 |
| 9 blocks, all overlap | 511 | 448-832, 120, 2,169 | 448-832, 246, 4,605 | 502, 0, **13,563** | 93,811 when not packed |
| 11 blocks, all overlap | 2,047 | 1792-3840, 220, 4,851 | 1792-3840, 550, 11,811 | 2,036, 0, 67,199 | Not asked |
| 9 blocks that are the same | 256 | 256, 8, 97 | The same | **8**, 0, 225 | 93,811 |
| 12 rings and an empty block | 84 | 84-96, 120, 2,858 | 84, 132, 3,350 | 1,188, 1,056, 22,758 | 18,966 |

The unproved count wasn't counted for nine overlapping blocks, since that takes too long with counters. The number there is from this count with whole joint blocks, which gives the unproved one's in the other families with no covered block.

**Limits after a budget,** with nothing known before:

| Family | The number | 50 solves | 500 solves |
| --- | ---: | --- | --- |
| 12 rings | 84 | 4-189 | 21-165 |
| 16 fours with a common triple | 112 | 64-248 | 112 (236 are enough) |
| 9 blocks, all overlap | 511 | 256-2176 | 319-703 |
| 11 blocks, all overlap | 2,047 | 1024-10752 | 1024-10752 |

**Times.** Median of seven interleaved rounds after a warm-up, one request in a new process, reading and printing included. An empty run takes 0.7 ms. No run came near the caps of 60 s and 2 GB.

| Family | The client | With CA36R's fours | The unproved count | This count |
| --- | ---: | ---: | ---: | ---: |
| 24 blocks, the ordinary limits meet | 2.0 ms | 2.0 ms | 3.4 ms | 4.9 ms |
| 12 separate rings | 46.9 ms | 52.7 ms | 12.7 ms | 15.9 ms |
| 12 fives | 96.0 ms | 104 ms | 19.0 ms | 19.4 ms |
| 16 fours with a common triple | 9.1 ms | 12.2 ms | 6.4 ms | 6.2 ms |
| The same with long hidden names | 238 ms | 246 ms | 837 ms | **18.3 ms** |
| 7 blocks, all overlap | 4.0 ms | 6.0 ms | 43.6 ms | 6.0 ms |
| 9 blocks, all overlap | 9.8 ms | 17.6 ms | 2,234 ms | **26.2 ms** |
| 11 blocks, all overlap | 24.0 ms | 51.5 ms | Not asked | 145 ms |
| 9 blocks that are the same | 1.2 ms | 1.3 ms | 2,212 ms | **1.5 ms** |

- **The client does more than count.** It keeps a ledger of answers and a plan for the next turn. For twelve rings it solves far less and still takes longer, so its time isn't in the solver.
- **Packing costs a little where conditions are few.** Twelve rings take 15.9 ms with it and 14.0 without, twelve fives 19.4 and 13.1.
- **Live data:** 2.2 MB for nine overlapping blocks, against 120 MB for the unproved count and 502 MB for this one without packing. Eleven overlapping blocks hold 11.7 MB, the rings 0.4. It is the most that a collection saw in a separate run with a complete collection after each 64 kB, so also shortly before the end.
- All rows with ranges and allocation are in [`times.txt`](../../agda/ca37g/times.txt), the raw samples in [`raw.csv`](../../agda/ca37g/raw.csv).

## 6. Limits

- **The number of solves can double with each block** if all overlap and none covers another. Nine blocks need 502 solves, eleven need 2,036. The budget is what protects a caller.
- Where nothing is shared, each pair is still solved once to see that. CA36R's client knows these pairs from its ledger. This count doesn't read a ledger.
- The order of the blocks is the family's. Another order could cover blocks earlier or give better limits for a small budget. That wasn't studied.
- The limits of a small budget are wide, because only the first blocks have been looked at.
- The bound 2^k - k - 1 is proved. The counts and times are observations.
- No landed client is changed. Whether one should use this count, and when, is a separate decision.

## 7. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=d9903a84b871aaf2d4d1d959928b16f54725d6b1 agda/scripts/check.sh` | Part `clients` passed, and this step's refused files by the script's own function. The inventory gate passed. The whole part `roots` and the study groups were left to CI |
| `agda/caf2/run.sh roots` with the six modules named in `agda/ca37g/roots.txt` | Passed. They reach only the core's builtins |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca37g/run.py record'`, and `measure 7` | As in section 5. By hand, not in CI |
| `python3 -m mypy --strict agda/ca37g/run.py` | Passed |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All verified modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. Left to CI: the same check on GitHub's machine.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 4 inside Agda, and the finite comparison of section 5. **Observed in compiled code:** the counts. **Measured:** times and live data. **Trusted for section 5 only:** the parts of the program that read and print, Agda's compiler, GHC and the Python accounts.
