# Report: step CA27F (how many tuples two blocks show together)

27 December 2026 · Claude for Timothy Barbour · Brief: CA27F in `doc/TASK-AGDA-CA27.md` (PR 1016) · Trace [`doc/trace/CA27F.md`](../trace/CA27F.md) · Base `d4b040b4e08da41f331411834f5893cb8300a5ec` · Sources [`agda/clients/CA27F/`](../../agda/clients/CA27F), [`agda/test/refused/CA27F/`](../../agda/test/refused/CA27F)

## 1. Answer

**The number of different tuples that at least one of two blocks shows comes from three of CA24K's counts, without listing a tuple:** the first block, plus the second, less the tuples that both show (`either-right`).

**What both show is again one block** (`joint-exact`). It has the names of the two side by side, all conditions of both, and one equation for each selected position. So its number is CA24K's too, 0 or a power of two.

**Any list of the union, each tuple once, has that length,** and together with the intersection it is as long as the two blocks' lists together (`sum`).

**If the joint conditions contradict each other, the blocks have no tuple in common,** and the two numbers may be added (`disjoint`).

The operations, theorems and controls are in the verified core. No axiom, no change to earlier modules. Nothing was compiled or timed.

## 2. How it works

A block has its own number of names, a selection of j of them, and conditions. The selected positions, in their order, are what the two blocks have in common.

| Step | What |
| --- | --- |
| Rename | The second block's names become the newer ones, the first block's the older ones. No name is in both |
| Join | All conditions of both, and position by position "the bit here equals the bit there" |
| Count | CA24K's classes for each block and for the joint one |
| Combine | First + second − joint |

**Renaming is what keeps hidden names apart.** A hidden bit may have to be 1 in one block and 0 in the other while both show the same tuple. Under one name that would be a contradiction.

The joint block is of the same type as the others, so it can be joined with a third one (`three`).

`twice^` of CA15B computes 2^c by two equal calls. In Agda's checker these aren't shared, and it didn't finish 2^31 in ten minutes. So `power-of` here doubles a number that is made once, and `tuples-right` proves that it is the same number.

## 3. What is proved

For any two blocks with the same number of positions, whatever their names, selections and conditions:

| Statement | Name |
| --- | --- |
| **The joint block shows a tuple if and only if both blocks show it** | `joint-exact` |
| **size of the union + size of the intersection = first + second** | `sum` |
| Any list of exactly the tuples of the union, each once, has the length `in-either` | `either-right` |
| The same for the intersection and `in-both`, and for one block and `tuples` | `both-right`, `tuples-right` |
| There is such a list of the union: the first block's tuples, then the new ones of the second | `union`, `union-lists` |
| If the joint conditions contradict each other, no tuple is shown by both | `disjoint` |

"Shows" is CA24K's `Attainable`: some row of all names of the block satisfies its conditions and has the tuple at the selected names. It is about conditions only. There is no search and no fuel in it. For a search, CA24K's `at-most` and `complete` say when its tuples are all of these.

## 4. Controls

x is the older name and h the newer one. The numbers are: first block, second, both, either.

| Case | Numbers | Name |
| --- | --- | --- |
| **Both show x. h must be 1 here and 0 there** | 2, 2, **2**, 2 | `hidden-conflict` |
| h also ties x: to 1 here and to 0 there | 1, 1, 0, 2 | `apart` |
| Both show x and h: equal here, different there | 2, 2, 0, 4 | `apart` |
| x is 1 here, x = h there | 2, 2, 1, 3 | `in-common` |
| No condition here, x is 1 there | 4, 2, 2, 4 | `in-common` |
| **The same tuples, with 1 row for each here and 8 there** | 2, 2, 2, 2 | `unequal-rows` |
| One block contradicts itself; both do | 0, 2, 0, 2; four zeros | `empty-block` |
| No position: the empty tuple, or none | 1, 1, 1, 1; 0, 1, 0, 1 | `nothing-shown` |
| One name selected twice, beside all four pairs | 2, 4, 2, 4 | `twice` |
| The same block with its positions exchanged | 1, 1, 0, 2 | `exchanged` |
| 32 names on each side, one preset on each | 2^31, 2^31, 2^30, 3·2^30 | `wide` |

**All small pairs.** There are 26 blocks of two names with at most one condition and one position, and 52 with two positions. For all 676 and 2,704 pairs, both numbers are those of tables that go through every row of each block (`all-small`). The tables know no store and no classes.

**Two wrong ways,** each with a passing neighbour:

| Wrong | It gives | Right | Refuted by | Right where |
| --- | ---: | ---: | --- | --- |
| The same names for both blocks | 0 in common | 2 | `not-shared-names`, `SharedNames` | The hidden conditions agree |
| Just add the two numbers | 4 | 2 | `not-added`, `JustAdded` | The blocks have nothing in common |

The two refused files each hold an accepted twin.

**Tested by hand, not in CI.** Six faults were put into copies of `Union`, and Agda refused the proofs each time: every name of the second block sent to one old name, the first block's conditions left out, the equations left out, the intersection not subtracted, a contradiction counted as one tuple, and a wrong doubling.

## 5. Limits

- **Two blocks.** For more, the same rule needs the intersections of each choice of blocks, so 2^n − 1 counts for n blocks. The joint block makes each of them possible, and nothing about their sum is proved here.
- The joint block has the names of both and j more conditions. The cost of solving it wasn't measured.
- The numbers count tuples, not rows. A tuple with eight rows counts once, so they can't be used to draw a row evenly.
- The positions are compared in their order. Blocks that show the same names in another order must be brought into one order first.
- Bits only, and CA13H's language without disjunction.
- `in-either` uses subtraction that stops at 0. By `sum` it never gets there early.

## 6. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the three modules and the two refused files | Accepted, and refused with the messages they state |
| `agda/caf2/run.sh roots $(cat agda/ca27f/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base d4b040b4e08da41f331411834f5893cb8300a5ec` | Passed |
| `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Proved:** section 3, for all cases. **Tested:** the closed cases of section 4, by reduction inside Agda. **Measured:** nothing.

No module of this step declares a primitive or binds a builtin.

## 7. Recommendation

1. **Ask `joint` first.** If its conditions contradict each other, add the two numbers. Otherwise subtract its count.
2. **Never put two blocks' conditions together under one set of names.** Rename first.
3. **Change nothing shared.** The doubling of `twice^` is worth a look if CA24K's numbers are ever wanted inside Agda for many classes.

No decision of Tim's is needed for this step to land.
