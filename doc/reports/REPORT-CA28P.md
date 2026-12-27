# Report: step CA28P (count the union of three blocks)

27 December 2026 · Claude for Timothy Barbour · Brief: CA28P in `doc/TASK-AGDA-CA28.md` · Trace [`doc/trace/CA28P.md`](../trace/CA28P.md) · Base `7d2ed620e4f2d8f172b2ced959d7d703ca1903de` · Sources [`agda/clients/CA28P/`](../../agda/clients/CA28P), [`agda/test/refused/CA28P/`](../../agda/test/refused/CA28P), [`agda/ca28p/`](../../agda/ca28p)

## 1. Answer

**Yes: seven counts give the number of different tuples that three blocks show together.** They are the counts of the three blocks, the three pairs and the triple. The theorem has no subtraction in it (`sum-of-three`):

> union + the three pairs = the three blocks + the triple

**Every overlap is a block of its own.** A pair is CA27F's joint block, and the triple is the joint block of a pair with the third. So each count is one solution of equations, and no tuple is listed.

**The triple can't be guessed from the pairs.** Let x be 1, let h be 1, and let x and h differ. Each two blocks share a tuple, and no tuple is in all three.

**The cost is small for three blocks.** Three blocks of 64 names take 5.5 ms for all seven counts, starting the program included. The triple is more than half of the work in the first family below, and nearly half in the second.

The definitions and theorems are in the verified core. No axiom, no change to earlier modules.

## 2. How it works

**`triple a b c` is `joint (joint a b) c`.** The names of the three blocks stand side by side. All conditions are kept, and two equations per position say that the shown tuples agree. Hidden names are renamed apart by `joint`, so a hidden 1 in one block doesn't contradict a hidden 0 in another.

**The program adds before it subtracts:** (blocks + triple) − pairs. Agda's subtraction stops at 0, so the order of the two steps matters for the proof.

## 3. What is proved

For any three blocks with the same number of positions, whatever their names, selections and conditions:

| Statement | Name |
| --- | --- |
| The triple shows a tuple exactly if all three blocks show it | `triple-exact` |
| **For every list of the union without repeats: its length + the pairs = the blocks + the triple** | `sum-of-three` |
| So the computed number is the length of any such list | `any-right` |
| There is such a list | `union-of-three` |
| If the first two blocks have no tuple in common, the triple has none | `no-pair-no-triple` |
| The triple has the names of all three blocks, their conditions, and two equations for each position | `triple-extent` |

**How each overlap is justified.** Call the blocks A, B and C.

1. A and B: CA27F's theorem for two blocks.
2. The union of A and B, with C: `either-and-both`, the same theorem for any two lists without repeats. The union of two blocks isn't a block, so CA27F's own theorem doesn't apply.
3. What C has in common with that union is what it shares with A or with B. These two overlaps have exactly the triple in common.

`balance` puts the three equations together.

## 4. Controls

| Case | Blocks | Pairs | Triple | Union | Name |
| --- | --- | --- | --- | --- | --- |
| Three different blocks with the same image | 2, 2, 2 | 2, 2, 2 | 2 | 2 | `coincident` |
| Each two share a tuple, all three don't | 2, 2, 2 | 1, 1, 1 | 0 | 3 | `pairwise` |
| The same with "equal" for "different" | 2, 2, 2 | 1, 1, 1 | 1 | 4 | `all-share` |
| Hidden names that clash if they are taken for the same | 2, 2, 2 | 2, 2, 2 | 2 | 2 | `hidden-collision` |
| One block apart from two equal ones | 1, 1, 1 | 1, 0, 0 | 0 | 2 | `partly` |
| One block without a tuple | 0, 2, 1 | 0, 0, 1 | 0 | 2 | `one-empty` |
| All three apart | 1, 1, 1 | 0, 0, 0 | 0 | 3 | `apart` |
| 16 shown names each, another one fixed in each block | 32,768 each | 16,384 each | 8,192 | 57,344 | `wide` |

Agda also compares all 2,197 triples of thirteen small blocks with a table of all rows (`all-small`). There are cases without any position, too (`nothing-shown`).

**Two wrong accounts,** each with a passing neighbour and a file that Agda must refuse:

| Wrong | Refuted by | Right where |
| --- | --- | --- |
| The pairs are taken off, and the triple isn't added again | `not-without-triple`, `NoTriple` | No tuple is in all three |
| The triple is the smallest pair | `not-guessed`, `FromPairs` | All three share what the pairs share |

**Tested by hand, not in CI.** Eight faults were put into copies of `Three` and `Lists`, and Agda refused the proofs each time: the triple left out, one pair used twice (in the sum, and in the numbers), the wrong third block in the triple, a pair in place of the triple, one block counted twice, subtraction before addition, and a shared element counted as new.

## 5. Compiled

[`agda/ca28p/run.py`](../../agda/ca28p/run.py) compares the program with an account in Python that lists the rows of each block, and knows no store and no classes. **8,197 triples of blocks agree** in all seven numbers, in the union and in the sizes of the joint blocks. In 3,309 of them all three blocks share a tuple, and leaving the triple out gives a wrong union in each. In 9 every pair shares one and the three don't.

**How large the joint blocks are.** Each block has w names, all or half of them shown. In the first family each block fixes one name. In the second, each hidden name is equal to a shown one, different from it, or free, and the images are the same. Steps are those of the store along names, by GHC's own counting.

| Each block | What is solved | Names | Conditions | Steps |
| --- | --- | --- | --- | --- |
| 16 names, all shown | one block | 16 | 1 | 1 |
| | one pair | 32 | 18 | 171 |
| | the triple | 48 | 35 | 630 |
| | all seven | 192 | 92 | 1,152 |
| 64 names, all shown | one block | 64 | 1 | 1 |
| | one pair | 128 | 66 | 2,211 |
| | the triple | 192 | 131 | 8,646 |
| | all seven | 768 | 332 | 15,288 |
| 64 names, half shown | one block | 64 | 32 | 528 |
| | one pair | 128 | 96 | 4,656 |
| | the triple | 192 | 128 | 12,352 |
| | all seven | 768 | 416 | 26,320 |

Names and conditions grow in proportion to w. **The steps grow with its square,** since each equation walks along the names.

**Times.** Seven rounds after a warm-up, interleaved, a new process each time. The time is that of the whole process, and starting and stopping alone take 0.63 ms.

| Each block | One block | One pair | The triple | All seven | From all rows |
| --- | --- | --- | --- | --- | --- |
| 8 names, all shown | 0.70 | 0.78 | 0.78 | 0.91 | 3.84 |
| 8 names, half shown | 0.92 | 0.88 | 0.73 | 0.90 | 1.23 |
| 32 names, all shown | 0.89 | 1.36 | 1.76 | 2.79 | not run |
| 64 names, all shown | 1.73 | 2.35 | 3.30 | 5.46 | not run |
| 64 names, half shown | 1.47 | 2.36 | 3.40 | 5.30 | not run |

These are medians in ms. Up to 8 names, only the rows can be told from the start of the program. All rows were made for 4 and 8 names only, because their number doubles with each name. The largest live data are 0.36 MB. No run was stopped or skipped. Ranges and allocation are in [`times.txt`](../../agda/ca28p/times.txt), the counts in [`recorded.txt`](../../agda/ca28p/recorded.txt), and the raw samples in [`raw.csv`](../../agda/ca28p/raw.csv).

## 6. More than three blocks

The same method needs a count for every choice of blocks. For n blocks of w names those are 2ⁿ − 1 counts over n·2ⁿ⁻¹·w names in all. This is arithmetic, not a measurement:

| Blocks | Counts | Names in all |
| --- | --- | --- |
| 2 | 3 | 4w |
| 3 | 7 | 12w |
| 4 | 15 | 32w |
| 8 | 255 | 1,024w |

**So I advise against a general version in this form.** A pair without a common tuple makes every larger choice that contains it empty. `no-pair-no-triple` proves this for three blocks, and a general version should start from there. How often real blocks are apart isn't known.

## 7. Limits

- **Three blocks, one selection of the same length in each.** The positions must mean the same thing in all three.
- **`in-any` always solves all seven.** It doesn't skip the triple when a pair is empty.
- **The pairs are solved apart from the triple,** though the triple contains the equations of a pair.
- **How the steps grow is counted, not proved.** `triple-extent` proves the sizes of what is solved.

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the five modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca28p/run.py record'`, then `check`, then `measure 7 agda/ca28p/raw.csv` | As in section 5. By hand, not in CI |
| `agda/caf2/run.sh roots $(cat agda/ca28p/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 7d2ed620e4f2d8f172b2ced959d7d703ca1903de` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Proved:** section 3, for all cases. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** counts, times and memory. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.

No module of this step declares a primitive or binds a builtin.

## 9. Recommendation

1. **Use `in-any`** where three blocks with the same positions are counted together.
2. **Don't generalise it to n blocks** before it is known how often real blocks have nothing in common.
3. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
