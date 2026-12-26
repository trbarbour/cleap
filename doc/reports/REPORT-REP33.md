# Report: step REP33 (an independent search for a pair that 23 tests miss)

25 December 2026 · Claude for Timothy Barbour · Brief [REP33](../TASK-LEAN-AFTER-625.md) · Base `c353322b` · Lean 4.36.0 · Tests `Cleap/Tests/REP33Separate.lean` · Search `scripts/rep33/` · Trace [REP33](../trace/REP33.md)

## 1. Answer

**The search found no pair.** Within the bounds below, two pieces that agree in the 23 needed orders of REP29 also agree in the other three, `(y, x₁)`, `(y, x₂)` and `(y, x₃)`.

The setting is REP29's: a closed program gives three bits `(x₁, (x₂, x₃))`, a piece with these fields free gives a bit `y`, and an *order* is a client that asks for some of the four bits, one after another. 26 orders decide every client (`fields_iff`), and 23 of them are needed.

* The search enumerates pieces and environments. It uses neither the averaging argument of REPORT-REP29 nor a solver.
* It finds what it should find: REP27's two pairs for two fields, pairs that one needed order alone tells apart, and a pair for an open order once the order `y` is left out of the 23.
* Its idea of "this order tells the pieces apart" is Lean's, on all 26 orders of 58 pairs, checked by the kernel.

**This is no proof.** It says nothing about larger pieces or environments than those in section 4.

## 2. What is searched

**Environment.** A few shared coins, and for each field a decision tree over them. A field may ask for different coins, and for a different number of them, depending on what it reads, and fields share coins. In the notation of the outputs, `a0b01` asks for the coin `a`; if that is false it gives 0, otherwise it asks for `b` and gives it.

**Piece.** A decision tree: a result (`F`, `T`), a coin of its own (`t`), or a field (`1`, `2`, `3`), with a piece for each answer. `t(F|T)` branches, and `1;T` goes on in the same way for both answers. The *depth* is the number of questions on a path.

**Every such pair of trees is a source program** (`EnvData.tm`, `PieceData.tm` in the tests). So there are no abstract trees here that no program realizes, and a hit would be a counterexample.

**How all pieces of a depth are covered.** Two pieces that show the same after every state of the environment, for every list of at most two fields asked next, can replace each other inside any piece. So one of them is kept. From the pieces of depth `n − 1` kept that way, all pieces of depth `n` are formed and sorted by what the 23 orders show. A hit is two neighbours that agree there and differ in one of the other three.

**Symmetry reductions.** Environments that differ by the names of the fields, by the names of the coins, or by negating the value of a field count once. All three open orders are asked for in each environment, so the fields are rotated without loss. The enumeration of pieces has no reduction beyond the one above.

**Places.** A client also sees the place of a choice. REP29's examples give all coins one place, so a client sees the order of alternatives and not whose coin it was. Every search was made that way, and some also with a place for each coin of the environment. Coins of a piece have one place in all of them.

**Hashes.** What an order shows is a tree, compared by a 64-bit hash. A false hit can't occur: each hit is run again by a second evaluator that uses no hashes and no states (`see`), and the program stops if the two differ. A pair could be missed only if two different trees had the same hash.

## 3. Controls

| Control | Result |
| --- | --- |
| REP27, two fields: only `(y, x₁)`, only `(y, x₂)` | found, in 53 and 90 of 355 environments (`two_first`, `two_second`) |
| Three fields, one needed order alone, depth 2, all 93,100 environments | found for `y`, `(a, y, b)` in four of six roles and `(y, x₂, x₃)` |
| The same, depth 3, 300 environments drawn at random | `(x₃, y, x₁)` in addition |
| Deeper pieces (`deep`, section 4) found for `(a, y)`, `(a, y, b)`, `(a, b, y)` and `(a, b, y, c)`; with the rows above every kind of needed order except `(x₁, x₂, x₃, y)` |
| `y` left out of the 23, one of the open orders asked for | found, in 54 of 93,100 environments at depth 2 (`nearMiss_right`) |
| One of the other 22 left out | no pair in an open order at these depths |
| With places, one needed order alone, depth 2, all 4,569 environments with two coins | found for `y` only |

The needed orders with two or three fields before `y` have long examples (up to seven questions in REP29), which is why the exhaustive searches can't find them and `deep` was added. The row on the other 22 doesn't say that the open orders rest on `y` alone. The last row shows that the searches with places are a weaker check: a client sees more, and small pieces that agree in many orders are rarer.

**Against Lean.** `scripts/rep33/separate.rs row` and `rows` print pairs as data for `Cleap/Tests/REP33Separate.lean`, which turns them into source programs. For each pair the kernel decides all 26 orders (`Row.check_sound`), and the set of orders that differ is the one that the search printed. The pairs are the controls above (`found_right`, `nearMiss_right`), 36 pairs from random environments (`sampled_right`), and 15 with a place for each coin of the environment (`sampledPlaces_right`).

```text
Row.Right : for each of the 26 orders, the two pieces agree in it (SameOn, REP29) iff the search says so
found_right, nearMiss_right, sampled_right, sampledPlaces_right : ∀ r ∈ …, r.Right …
```

## 4. Bounds and results

"All" means that the enumeration was completed within these bounds. "Drawn" environments are a random sample with seed 33. All searches together compared 39.4 billion pieces, and none stopped early or ran into a limit.

| Search | Coins | Coins that a field asks for, at most | Environments | Depth of pieces | Pieces compared | Pairs |
| --- | --- | --- | --- | --- | --- | --- |
| `sweep-1-coin` | 1 | 1 | all, 9 | all of 3 | 321,156 | none |
| `sweep-2-coins` | 2 | 2 | all, 4,569 | all of 3 | 2,289,851,956 | none |
| `sweep-3-coins` | 3 | 2 | all, 93,100 | all of 2 | 92,495,900 | none |
| `sweep-3-coins-sample` | 3 | 2 | 20,000 drawn | all of 3 | 25,423,623,034 | none |
| `sweep-4-coins-sample` | 4 | 3 | 4 listed | all of 3 | 1,202,924 | none |
| `sweep-3-long-fields` | 3 | 3 | 3 listed | all of 3 | 1,552,016 | none |
| `sweep-depth-4` | 2 or 3 | 2 | 4 listed | all of 4 | 2,196,962,846 | none |
| `deep-silent` | 2 or 3 | 2 | 7 listed | up to 11, not all | 16,863,792 | none |
| `deep-uneven` | 3 | 2 | 60 drawn | up to 8, not all | 370,604,668 | none |
| `deep-2-coins` | 2 | 2 | 60 drawn | up to 7, not all | 115,244,326 | none |
| `places-sweep-2-coins` | 2, with places | 2 | all, 4,569 | all of 3 | 2,315,267,236 | none |
| `places-sweep-3-coins` | 3, with places | 2 | all, 93,100 | all of 2 | 92,536,736 | none |
| `places-sweep-3-coins-sample` | 3, with places | 2 | 5,000 drawn | all of 3 | 6,328,373,400 | none |
| `places-deep` | 3, with places | 2 | 20 drawn | up to 5, not all | 143,055,608 | none |

`deep` goes beyond the depths that can be enumerated. It takes two pieces that some client tells apart, puts them at the ends of every context of three questions, and looks for a pair among the results. Pairs that differ in fewer orders than those before are used again in the same way. It covers only pieces built like that, so it isn't exhaustive at its depth.

Not covered: more than three coins except in the listed environments, results other than bits, and pieces whose own coins have different places.

## 5. What it means together with REP32

Step REP32 proved in Lean, while this search ran, that the 23 orders decide every client (`three_iff`, [REPORT-REP32](REPORT-REP32.md)). The two results agree. A pair found here would have shown an error in the statement or in one of the two models.

This search was designed, and all its controls and all but three of its searches were finished, before I read that report. I had read the argument on paper in REPORT-REP29, section 4; the search uses nothing of it.

## 6. Recommendation

Use the 23 orders for three fields on the strength of REP32's theorem. This search gives no reason to doubt it, and needs no larger run. Q22 needs nothing more from it.

The comparison with Lean is the reusable part. A later step with other families of clients can print its rows in the same way.

## 7. Trust and reproduction

* The Lean theorems use `propext` and `Quot.sound` at most, pinned in the test module. No existing declaration is changed.
* The negative result rests on `scripts/rep33/separate.rs`, on `rustc` and on the hash. Lean checks the verdicts on particular pairs, not the enumeration.
* The bounds in `run.sh` were fixed before the sweeps. Three things changed after its first start. The control "one of the 23 left out" reported too few pairs and was repeated in full after a repair. The searches with `places` were added before any sweep had run. The random samples of `deep` were cut from 200 and 50 environments to 60 and 20 for time, before any of their output was seen.

```sh
rustc --edition 2021 -O scripts/rep33/separate.rs -o /tmp/separate   # rustc 1.97.0
sh scripts/rep33/run.sh /tmp/separate /tmp/rep33                     # about 4 hours
/tmp/separate check a01,b0a00,c00 '1;2;T' '2;1;T'                    # the orders that tell two pieces apart
lake build Cleap.Tests.REP33Separate
```

The outputs are in `scripts/rep33/results/`. Hardware: four cores of an Intel Xeon at 2.1 GHz, 15 GB of memory, Linux.
