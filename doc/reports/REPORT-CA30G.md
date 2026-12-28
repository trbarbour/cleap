# Report: step CA30G (weights by any signed name of a class)

27 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA30.md` (PR 1202), CA30G · Trace [`doc/trace/CA30G.md`](../trace/CA30G.md) · Base `087b1f369ed54d39dcb70968ec6951830119a4de` · Sources [`agda/clients/CA30G/`](../../agda/clients/CA30G), [`agda/test/refused/CA30G/`](../../agda/test/refused/CA30G), [`agda/ca30g/`](../../agda/ca30g)

## 1. Answer

**The weight of a tuple doesn't depend on which name stands for a class, nor on its sign, if both weights change places along with the sign.** This is proved for every row and every tuple, for all conditions, selections and weights, zero included.

**CA29F asked for the weights of the store's own free name.** A caller can now give them for any name of the class, or for its opposite. The store says whether that name agrees with the free one, and the pair is turned if not. A name of another class, or one that the conditions decide, is refused.

**The smallest case that goes wrong has one name.** Its opposite has the weights 1 and 2. If the name is `false`, its opposite is `true`, so the row weighs 2. Without the turn it weighs 1.

**A hidden class never notices a wrong sign,** because it has the sum of the two weights. A seen class does, unless its two weights are equal. So a missing turn can stay unseen until such a class is selected.

**The classes stay independent by assumption.** No choice of signed names gives the weight "1 if two free names are equal, else 0".

**Compiled,** the turn can't be seen for 64 names and costs 7 ms of 36 for five requests with 256 free names.

**Recommendation:** use these names where CA29F's weights come from a caller. CA29F needs no change.

## 2. How it works

| Module | Content |
| --- | --- |
| `Represent` | The part that runs. No proof |
| `Exact` | The theorems |
| `Controls` | Closed cases, and what goes wrong |
| `Program` | What the compiled comparison prints. Not in the verified core |

The caller gives for each free class a signed name r and a pair of weights, for r's bit `false` and `true`. The meaning is `by-names`: a row weighs the product of the weights of these bits. No store is in that definition except the number of classes.

1. `class-of` goes from a name to its class in CA13H's store, and collects the signs on the way.
2. `signs-of` finds for each given name whether it is the opposite of the free name. It says `nothing` if a name isn't of the class at its place.
3. `turn` changes the two weights of a pair if the sign asks for it. **Both alternatives are carried over**: the weight for `true` becomes the one for `false`, and the other way round.
4. CA29F's landed product does the rest.

`between` has the signs from one choice of names to another, so weights can be moved from one to the other without the free names.

## 3. What is proved

For all stores σ, selections, weights P and tuples. S and S′ are the signs of two choices R and R′.

| Statement | Name |
| --- | --- |
| In a row of σ each name has the bit of its class, with the sign that `class-of` gives | `named` |
| By the caller's names a row weighs CA29F's row weight, with the turned pairs | `by-names-right` |
| **Another choice of signed names, with the pairs turned along: each row weighs the same** | `invariant` |
| **So does each tuple** | `same-tuple` |
| The tuple's weight is the sum of what the caller means over CA27E's extensions. By CA29F's `over-rows` they are exactly the satisfying rows that show the tuple, if any does | `fibre-by-right` |
| **Hidden classes, and the weight of all rows, are the same for any signs, right or wrong** | `hidden-either`, `whole-either` |
| **For one seen class a missing turn does no harm exactly if its two weights are equal** | `harmless` |
| Each store has a choice: its own free names, which turn nothing and give CA29F's weight | `own-signs`, `own-tuple` |
| **For two free names, no signed names and weights give "1 if equal, else 0"** | `still-apart` |

## 4. Controls

Three names a, b and c with the condition a ≠ b, so a is free, b is its opposite and c is another class. The weights are 1 and 2 for a, and 5 and 6 for c, with `false` first.

| Case | Weight |
| --- | --- |
| **Sign reversal.** b = 1 is selected. Named by a with (1, 2), by b with (2, 1), by the opposite of a with (2, 1), by the opposite of b with (1, 2) | 11 each time (`reversal`) |
| b's weights (2, 1) taken for a's | 22, wrong (`not-turned`) |
| **Only one alternative carried over:** b gets (2, 2) | 22 for b = 1, wrong; right for b = 0 (`one-alternative`) |
| **A hidden class.** c by its opposite, pair not turned | 11, still right (`hidden-class`) |
| The same with c selected | 15 and not 18, wrong (`seen-class`) |
| **Repeated coordinates:** b twice, or a and b together | 11, counted once (`repeated`) |
| **Zero weight.** b = 1 weighs 0 and b = 0 weighs 3 | 0 for b = 1 and 33 for b = 0. Without the turn the two change places (`zero-weight`) |
| A name of another class, one class twice, a decided name | Refused (`refusals`) |
| Both weights 4 | 44 with and without the turn (`equal-weights`) |

**Why one name is the smallest:** without a name there is no class, and so no weight (`smallest`).

| Wrong account | Refused file |
| --- | --- |
| The pair of a name is that of its opposite | `NotTurned` |
| Only the weight for `true` is carried over | `OneAlternative`: 22, not 11 |
| c stands for the class of a and b | `OtherClass` |
| A wrong sign does no harm, as with a hidden class | `HiddenLikeSeen`: 15, not 18 |

I also put nine faults into copies of `Represent`. Agda refuses each: one alternative only, never a turn, the sign of a definition or of the caller forgotten, any class taken, all classes taken for one, the first signs left out between two choices, a meaning without the sign, and a decided name taken for a class.

## 5. Compiled

[`agda/ca30g/run.py`](../../agda/ca30g/run.py) compares the program with an account in Python that adds up the rows and knows no store. **5,000 requests agree** by one choice of names, by a second one with the pairs turned along, by the sum over the extensions, and for the weight of all rows. In 2,979 a row shows the tuple, in 509 of them it weighs 0, and in 1,363 a class is seen at two coordinates or more. A name of another class is refused at 2,276 requests.

Without any turn, among the 3,416 requests whose conditions can hold:

| Named by an opposite name | Requests | Another weight |
| --- | ---: | ---: |
| No class | 1,281 | 0 |
| Hidden classes only | 883 | 0 |
| A seen class | 1,252 | 933 |

In the other 319 the two weights are equal, or another factor is zero. In 175 a weight of zero is lost.

**Work,** by GHC's own counting. "Own" is CA29F's product with the pairs turned beforehand. "Any" is by the newest name of each class, negated in turns. "Second" moves the weights to a second choice first.

| Names | Way | Steps to the classes | Classes compared | Pairs turned or kept | Coordinates rewritten |
| --- | --- | ---: | ---: | ---: | ---: |
| 64 free, 32 selected | Own | 0 | 0 | 0 | 2,016 |
| | Any | 2,080 | 2,080 | 64 | 2,016 |
| | Second | 6,240 | 6,240 | 128 | 2,016 |
| 256 free, 128 selected | Own | 0 | 0 | 0 | 32,640 |
| | Any | 32,896 | 32,896 | 256 | 32,640 |
| | Second | 98,688 | 98,688 | 512 | 32,640 |
| 256 in opposite pairs, 64 selected | Own | 0 | 0 | 0 | 16,320 |
| | Any | 16,512 | 8,256 | 128 | 16,320 |

A name and a class are unary places, so finding all classes takes about n²/2 steps for n free names, as CA29F's own rewriting does. The second choice looks up three times, since the program checks the second names once for the turn and once more for the product.

**Times** in milliseconds for five equal requests in one new process: median (least to most) of seven rounds after a warm-up, the order mixed. A process without a request takes 3.64 (3.47 to 3.78). All requests have the same form and length, so the reading is in all times.

| Names | Own | Any | Second | Sum over extensions |
| --- | ---: | ---: | ---: | ---: |
| 16 free, 8 selected | 4.15 (3.76 to 4.35) | 4.17 (3.81 to 4.82) | 4.26 (4.05 to 4.59) | 14.74 (14.01 to 15.41) |
| 16 in opposite pairs, 4 selected | 4.11 (3.80 to 4.60) | 4.11 (3.97 to 4.98) | 4.15 (3.89 to 4.32) | 4.73 (4.21 to 5.05) |
| 64 free, 32 selected | 6.64 (6.07 to 7.13) | 6.82 (6.61 to 6.97) | 7.48 (7.15 to 11.13) | |
| 256 free, 128 selected | 28.94 (28.12 to 30.95) | 35.67 (34.22 to 36.57) | 46.63 (45.24 to 47.88) | |
| 256 in opposite pairs, 64 selected | 23.54 (23.07 to 24.53) | 25.50 (25.07 to 26.41) | 27.47 (27.26 to 29.24) | |

**Memory.** For 256 free names the turn allocates 15% more (94.3 against 82.0 MB for five requests). The most live data that a collection saw stays below 1 MB, by GHC's `-t`, which depends on when a collection runs. Four processors. Checks of mine were stopped for the timing; the load that they had left behind is in `times.txt`. All rounds are in `raw.csv`, which the program reads again after writing: four fields in each line, with quotes around the names of the cases, since those have commas.

## 6. Limits

- The caller must give one name for each free class, in the order of the classes: by their free names, the newest first. A wrong place is refused, and not repaired.
- Independence is an assumption about the weights, and this step doesn't test it. It shows that a change of names neither creates nor removes a tie between classes.
- As in CA29F, a tuple that no row shows still gets a number. Ask CA27E's `shown-test` first.
- No draw, and no weights that aren't natural numbers.

## 7. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=087b1f369ed54d39dcb70968ec6951830119a4de agda/scripts/check.sh` | Passed, all twelve parts, in one tree with the files of CA30I and CA30J, which share nothing with these. The parts were run separately on one machine, up to three at a time |
| `agda/caf2/run.sh roots $(cat agda/ca30g/roots.txt)` | Passed. The three modules reach only the core's builtins |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca30g/run.py check'`, and `time` | As in section 5. By hand, not in CI |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All verified modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. Left to CI: the same check on GitHub's machine.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 4 inside Agda, and the finite comparison of section 5. **Observed in compiled code:** the steps. **Measured:** the times. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.
