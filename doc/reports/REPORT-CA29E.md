# Report: step CA29E (three blocks with the empty joint blocks skipped)

27 December 2026 · Claude for Timothy Barbour · Brief: CA29E in `doc/TASK-AGDA-CA29.md` · Trace [`doc/trace/CA29E.md`](../trace/CA29E.md) · Base `b19ded70933e805712f383c5b68402905aaaf960` · Sources [`agda/clients/CA29E/`](../../agda/clients/CA29E), [`agda/test/refused/CA29E/`](../../agda/test/refused/CA29E), [`agda/ca29e/`](../../agda/ca29e)

## 1. Answer

**Yes: what is known to be empty can be skipped, and all seven numbers stay CA28P's** (`short-is`, for any three blocks). A pair is skipped if one of its blocks is empty. The triple is skipped if one of the pairs is empty.

| Blocks | Solved, of seven |
| --- | --- |
| No empty block, no empty pair | 7 |
| An empty pair, but no empty block | 6 |
| One empty block | 4 |
| Two or three empty blocks | 3 |

**The largest solution is the one that an empty pair saves.** For three blocks of 64 names that share nothing, the triple is more than half of the steps in the solver. Without it, 20 requests take 18 ms instead of 25. If two blocks are empty, they take 7 instead of 20.

**When nothing is empty it costs nothing that can be measured.** The same seven solutions are made, with the same steps.

**The triple is still solved on CA28P's pairwise example.** Each two blocks share a tuple there and all three don't, and nothing in the six smaller numbers says so.

The definitions and theorems are in the verified core. No axiom, no change to earlier modules.

## 2. How it works

`short` goes in three steps: the three blocks, then the pairs, then the triple. Each step gets the numbers of the one before as arguments, so no number is solved twice. `pair` and `common` look only at whether these numbers are zero.

## 3. What is proved

For any three blocks with the same number of positions, whatever their names, selections and conditions:

| Statement | Name |
| --- | --- |
| A block shows no tuple just when its number is 0 | `empty-shows`, `shows-empty` |
| If either block is empty, so is the pair | `first-empty`, `second-empty` |
| If any of the three pairs is empty, so is the triple | `no-triple₁₂`, `no-triple₁₃`, `no-triple₂₃` |
| **All seven numbers are CA28P's** | `short-is` |
| **The number of the union is `in-any`** | `in-any-is` |
| It is the length of every list of the union without repeats | `short-right` |

## 4. Controls

| Case | Blocks | Pairs | Triple | Union | Solved | Name |
| --- | --- | --- | --- | --- | --- | --- |
| Three equal images | 2, 2, 2 | 2, 2, 2 | 2 | 2 | 7 | `equal-images` |
| No two share a tuple | 1, 1, 1 | 0, 0, 0 | 0 | 3 | 6 | `all-apart` |
| One empty block, at each place | 0, 2, 2 | 0, 0, 1 | 0 | 3 | 4 | `empty-blocks` |
| Two empty blocks, or three | 0, 2, 0 | 0, 0, 0 | 0 | 2 | 3 | `empty-blocks` |
| One empty pair, at each place | 2, 2, 2 | 0, 1, 1 | 0 | 4 | 6 | `one-pair-empty` |
| Each two share a tuple, all three don't | 2, 2, 2 | 1, 1, 1 | 0 | 3 | 7 | `pairwise` |

Agda also compares all 2,197 triples of CA28P's thirteen small blocks (`all-small`).

**One wrong shortcut:** if the first block shares nothing with the second, it is taken to share nothing with the third either. `not-skipped-too-much` and `SkippedPair` refute it. It is right if the first block is empty (`skipped-neighbour`).

**Tested by hand, not in CI.** Six faults were put into copies of `Short`, and Agda refused the proofs each time: 1 instead of 0 for a skipped pair, the wrong number tested for a pair, the triple always skipped, a block joined with itself, the wrong pair of blocks, and the triple decided from a single block.

## 5. Compiled

[`agda/ca29e/run.py`](../../agda/ca29e/run.py) compares the program with an account in Python that lists the rows of each block, and knows no store and no classes. **8,197 triples of blocks agree** in all seven numbers, in the union and in how many are solved. In 13 of them all seven are solved and the triple is empty. The wrong shortcut gives a wrong union in 1,192.

**What is solved.** Each block has w names, and all are shown. Steps are those of the store along names. The counts of solutions and steps are GHC's own.

| Three blocks of 64 names | Solved | Names | Conditions | Steps |
| --- | --- | --- | --- | --- |
| All seven, any of these cases | 7 | 768 | 332 to 340 | 15,278 to 16,057 |
| The same image, skipping | 7 | 768 | 332 | 15,596 |
| No two share, skipping | 6 | 576 | 207 | 7,156 |
| The first pair is empty, skipping | 6 | 576 | 201 | 6,700 |
| The first block is empty, skipping | 4 | 320 | 70 | 2,280 |
| Two blocks are empty, skipping | 3 | 192 | 5 | 134 |

**Times.** Seven rounds after a warm-up, interleaved, a new process each time, 20 equal requests in each. Medians in ms for the whole process.

| Three blocks of 64 names | All seven | Skipping |
| --- | --- | --- |
| The same image | 46.5 | 48.4 |
| Each two share, all three don't | 40.4 | 39.6 |
| The first pair is empty | 34.9 | 28.0 |
| No two share | 25.5 | 18.0 |
| The first block is empty | 28.4 | 16.4 |
| Two blocks are empty | 20.4 | 6.9 |

In the first two rows both do the same work and allocate the same, and the ranges overlap. With 8 and 32 names the order is the same. Starting and stopping alone take 0.50 ms. The largest live data are 0.38 MB. No run was stopped or skipped. Ranges and allocation are in [`times.txt`](../../agda/ca29e/times.txt), the counts in [`recorded.txt`](../../agda/ca29e/recorded.txt), and the raw samples in [`raw.csv`](../../agda/ca29e/raw.csv).

## 6. Limits

- **Only emptiness is used.** A pair that equals one of its blocks, or two equal blocks, are solved like any others.
- **All three blocks are always solved,** and all pairs of blocks that aren't empty. An empty first pair doesn't stop the other two, because their numbers are needed.
- **A caller who can prove the triple empty in another way** has no place here to say so. `without-triple` of CA28P is then the right number.
- **How the steps grow is counted, not proved.**

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the refused file | Accepted, and refused with the message it states |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca29e/run.py record'`, then `measure 7 agda/ca29e/raw.csv` | As in section 5. By hand, not in CI |
| `mypy --strict agda/ca29e/run.py` | Passed |
| `agda/caf2/run.sh roots $(cat agda/ca29e/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base b19ded70933e805712f383c5b68402905aaaf960` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Proved:** section 3, for all cases. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** counts, times and memory. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.

No module of this step declares a primitive or binds a builtin.

## 8. Recommendation

1. **Use `in-any-short` where three blocks may be empty or apart.** It never solves more than `in-any`.
2. **Change nothing shared.** `in-any` stays as it is for clients that want all seven solved.

No decision of Tim's is needed for this step to land.
