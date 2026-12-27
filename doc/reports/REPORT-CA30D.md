# Report: step CA30D (a larger lower limit for the union of many blocks, from triples)

27 December 2026 · Claude for Timothy Barbour · Brief: CA30D in `doc/TASK-AGDA-CA30.md` · Trace [`doc/trace/CA30D.md`](../trace/CA30D.md) · Base `087b1f369ed54d39dcb70968ec6951830119a4de` · Sources [`agda/clients/CA30D/`](../../agda/clients/CA30D), [`agda/test/refused/CA30D/`](../../agda/test/refused/CA30D), [`agda/ca30d/`](../../agda/ca30d)

## 1. Answer

**The proposed correction holds for every finite family.** Let U be the number of different tuples that the blocks show together, S the sum of the single blocks and P the sum of all pairs. Let each block have a forest over the blocks before it. Each edge of that forest gives one triple: its two ends and the block. With T the sum of these triples:

> S + T ≤ U + P (`triple-inequality`)

So S + T − P is a lower limit. It is never below CA29D's S − P.

**It is an equality in exactly one situation** (`triple-equality`, both directions): whenever a block shows a tuple, the earlier blocks that show it are connected in that block's forest.

**One forest is enough, and then the two limits meet just when the number is known.** Let F be the forest of CA29D's upper limit, and let each block take the part of F before it. Then the two limits are equal just when the upper one is U (`meet-exactly`). So a client sees from two numbers whether the upper limit is exact. No tuple has to be looked at.

**The price is about twice as many solutions as for S − P, and larger ones.** For n blocks and a path as forest, (n − 1)(n − 2)/2 triples are added to the n(n − 1)/2 pairs. For 40 blocks of 44 names, the time rises from 123 to 476 ms. For 40 blocks with the same image of 256 tuples, it rises from 18 to 51 ms, and the limit from 0 to 256, which is the number.

The definitions and theorems are in the verified core. No axiom, no change to earlier modules.

## 2. How it works

**A plan** gives each block a forest over the blocks before it, in CA29D's type. A block can't take itself or a later one, because it has no name for them there. `prefixes F` makes the plan from one forest.

**The proof uses CA29D's upper limit a second time.** Take a new block X and the family "what each earlier block has in common with X".

- Its union N is all that X shares with earlier blocks. X brings its tuples less N.
- The sum of its single members is X's share of P.
- Its edges are the triples. A triple of a, b and X shows what "a with X" and "b with X" have in common (`once`).

CA29D's `upper` for this family says: N + triples ≤ X's pairs. Adding this up over the blocks gives the inequality. CA29D's condition for exactness gives the one here. Nothing is counted over tuples, as in CA29D.

**A triple is CA28P's** `triple a b c`, with the names of all three blocks side by side (`term`). CA28P's `triple-extent` says how large it is.

## 3. What is proved

`Exact.General` has the theorems for any members that show finitely many things. `OfBlocks` applies them to CA27F's blocks, for any number of blocks, names, selections and conditions:

| Statement | Name |
| --- | --- |
| **blocks + triples ≤ union + pairs, for every plan** | `triple-inequality` |
| **Equality just when each tuple's earlier blocks are connected for each later block that shows it** | `triple-equality` |
| S − P ≤ S + T − P ≤ union, with the subtraction that stops at 0 | `between-corrected` |
| Under that condition the computed limit is the union | `corrected-is` |
| **Leaving out edges is safe:** the limit gets lower or stays | `fewer-safe` |
| **With one forest, the two limits are equal just when the upper one is the union** | `meet-exactly` |
| For three blocks with an edge between the first two, the limit is always the union, and CA28P's number | `three-blocks` |

"Connected" is CA29D's: no colouring with two colours separates the blocks, unless it cuts an edge between two of them.

As in CA29D, the equality is stated for the sum, because the subtraction stops at 0.

## 4. Controls

| Case | S − P | With triples | Union | Upper | Name |
| --- | --- | --- | --- | --- | --- |
| CA29D's four blocks where neither limit was the number | 0 | **3** | 3 | 5 | `improved` |
| Four times the same single tuple | 0 | 1 | 1 | 1 | `identical` |
| The tuple is in blocks 1, 3 and 4 of a path, block 2 is empty | 0 | 0 | 1 | 2 | `order-matters` |
| The same blocks with the empty one last | 0 | 1 | 1 | 1 | `order-matters` |

In the third case, block 4 can also take a forest of its own, with block 3 below block 1. Then the limit is 1 (`own-forest`). `left-out` leaves out one triple after another. Agda also checks that the limit is the number for all 2,197 triples of CA28P's thirteen small blocks (`all-small`).

**Wrong accounts:**

| Wrong | Refuted by | Right where |
| --- | --- | --- |
| **Every triple is added.** Four equal single tuples: 4 + 4 − 6 = 2, and the union is 1 | `every-fails`, `Every` | Three blocks, or no tuple in all four (`every-neighbour`) |
| A block's forest has an edge to the block itself | `Itself`: no such name exists | The edge is between earlier blocks |

**Tested by hand, not in CI.** Seven faults were put into copies of `Triples` and `Exact`, and Agda refused the proofs each time: the pair used instead of the triple, only the newest edge of a forest, only the newest block's triples, pairs and triples exchanged, each triple counted twice, any edge allowed in "fewer", and connectedness asked for when an earlier block shows the tuple instead of the new one.

## 5. Compiled

[`agda/ca30d/run.py`](../../agda/ca30d/run.py) compares the program with an account in Python that makes the set of tuples of each block, and finds connected blocks by a search along edges. **7,197 families of up to six blocks agree** in the sums, both of CA29D's limits, the limit with the given plan and with the parts of the forest, and the number from all choices. In each one the account also checks the inequality, both conditions for equality, and that the limits meet when the theorem says so.

| Families | Number |
| --- | --- |
| The triples raise the limit | 2,249 |
| S − P is the number | 4,398 |
| The corrected limit is the number | 6,372 |
| It is, and the upper limit isn't | 1,409 |
| Neither limit is the number | 766 |

These families are small and random, so the shares say nothing about real queries.

The account also repeats the review's finite check, without the program: of all 65,536 families of four images of four things with a path, the triples add something in 44,800, and the corrected inequality is an equality in 50,625. Both numbers are the review's.

**Solutions needed,** as counted in the compiled program. `run.py` requires n + n(n − 1)/2 + the number of edges in the plan. "In turn" means that two disjoint images of 128 tuples take turns. There a path connects nothing, and a forest with each block below the one two places before connects everything.

| Blocks | Family and forest | S − P | With triples | Union | Solutions, S − P | Solutions, with triples | All choices |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 10 | a path, neighbours share tuples | 176 | 176 | 176 | 55 | 91 | 1,023 |
| | the same image, path | 0 | 256 | 256 | 55 | 91 | 1,023 |
| | in turn, path | 0 | 0 | 256 | 55 | 91 | 1,023 |
| | in turn, below its like | 0 | 256 | 256 | 55 | 83 | 1,023 |
| 40 | the same image, path | 0 | 256 | 256 | 820 | 1,561 | not run |
| | in turn, below its like | 0 | 256 | 256 | 820 | 1,523 | not run |

**Times.** Seven rounds after a warm-up, interleaved, a new process each time. Medians in ms for the whole process.

| Blocks | Family | Upper limit | S − P | With triples | All choices |
| --- | --- | --- | --- | --- | --- |
| 6 | path | 0.78 | 0.99 | 1.77 | 6.20 |
| | same image | 1.08 | 1.66 | 2.74 | 27.4 |
| 10 | path | 1.47 | 2.76 | 4.79 | 1,510 |
| | same image | 1.69 | 3.15 | 5.03 | 19,700 |
| 20 | path | 4.26 | 11.9 | 35.7 | not run |
| | same image | 2.65 | 6.35 | 14.3 | not run |
| 40 | path | 15.9 | 123 | 476 | not run |
| | same image | 3.84 | 17.9 | 51.4 | not run |

Starting and stopping alone take 0.58 ms. A block in the path of 40 has 44 names, so a triple has 132. Each request also carries its plan, 780 numbers for 40 blocks, whichever limit is asked for. The largest live data of either lower limit are 1.44 MB. In the timed rounds no run was stopped. The separate memory run for all choices of 10 blocks with the same image was stopped at the limit of 60 s, so its live data are unknown. Small checks of other files ran on the same machine during some of the rounds. Ranges and allocation are in [`times.txt`](../../agda/ca30d/times.txt), the counts in [`recorded.txt`](../../agda/ca30d/recorded.txt), and the raw samples in [`raw.csv`](../../agda/ca30d/raw.csv).

## 6. Limits

- **The plan is supplied.** A bad forest gives nothing, as the "in turn" family with a path shows. Nothing here chooses one.
- **The limit depends on the order of the blocks,** because each block looks only at earlier ones.
- **All pairs are needed.** With one pair missing it can be wrong, as for CA29D. A missing triple is harmless.
- **Every triple of the plan is solved,** also where one of its pairs is already known to be empty. CA28P's `no-pair-no-triple` would allow leaving those out. In the path of blocks above, that would be all of them.
- **The number of solutions is counted, not proved.**

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the five modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca30d/run.py check'`, then `measure 7 agda/ca30d/raw.csv` | As in section 5. By hand, not in CI |
| `mypy --strict agda/ca30d/run.py` | Passed |
| `agda/caf2/run.sh roots $(cat agda/ca30d/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 087b1f369ed54d39dcb70968ec6951830119a4de` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Proved:** section 3, for all cases. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** counts, times and memory. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.

No module of this step declares a primitive or binds a builtin.

## 8. Recommendation

1. **Use `corrected (prefixes F)` beside `at-most F`** when S − P is too low. If the two are equal, the number is known.
2. **Skip triples with an empty pair** in a later step, before the limit is used for many blocks that share little.
3. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
