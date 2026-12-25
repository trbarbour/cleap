# Report: step CA18B (derive pruning hints from a generated guard)

25 December 2026 · Claude for Timothy Barbour · Brief [CA18B](../TASK-AGDA-CA18.md#ca18b) · Builds on [CA15E](REPORT-CA15E.md) and [CA11H](REPORT-CA11H.md) · Trace [`doc/trace/CA18B.md`](../trace/CA18B.md) · Base `e246aad5` · Sources [`agda/clients/CA18B/`](../../agda/clients/CA18B), [`agda/test/refused/CA18B/`](../../agda/test/refused/CA18B), [`agda/ca18b/`](../../agda/ca18b)

## 1. Answer

**Yes, for guards that compare a number with a sum.** The hints of the landed payment query are now computed from what the generator made, and proved. Nobody writes a hint.

- **The guard is read from the generated source term.** For `change`, which pays `t` with at most `b` coins of one and `c` of two, the reader finds `x + (y + y)` owed to `t`.
- **The hints are computed from the generated numbers.** Before a number is read, they announce the bits that it and all later numbers still need, or that no way is left.
- **One theorem covers every sum**, every target, all lifted numbers, every fuel and every budget of the solver. The payment query is an instance, and so is a second query that I generated with another sum.
- **The pruned search returns the same answers in the same order at every fuel.** Settled, its outcome is that of the reference, and it has the certificate that the unpruned search has.

**The generated tree alone isn't enough.** The trees for nine and for ten units are equal when at most eight can be paid, so no function of the tree finds the target. The guard is still in the source term, which the generator makes together with the program.

**The saving is in nodes, and finding the hints has a price.** Paying 120 with up to 120 and 60 coins takes 9,571 nodes instead of 249,061. But this version also compares keys about 1.26 million times, because the solver finds an unknown by walking along a list. I measured no time, and claim no speed.

All of this is in the verified core. It is a study, and the runtime is unchanged.

## 2. The smallest examples

At most four coins of one and two coins of two:

| Units | What the root announces | Reference | Pruned |
| ---: | --- | --- | --- |
| 9 | No way is left | 54 nodes, no answer | **No node.** The whole tree is skipped |
| 8 | Take four, take two | The one payment | The same |
| 4 | Nothing: every coin may be used or not | 67 nodes, three payments | 30 nodes, the same three. After `x = 3` and `x = 1`, no `y` fits, so `y` isn't read |

The last line shows why the hint must be computed again after each number. Parity is known only when `x` is.

## 3. The construction

1. **`guard-of`** goes through the bindings of a generated term to a call of `settled` on `minus t g`, and reads `g` as a sum of variables and units. It recognises the three callees by comparing terms. It answers nothing for any other shape.
2. **`run g`** is the lifted program of such a sum, at the places in the supply that the generator uses. For all `t`, `b` and `c`, the generated tree equals the one built from the guard that was read. Agda accepts this by `refl` (`tree-seen`).
3. **`bits`** goes through the variables that are still to be read. For each it takes the least and the greatest value of the others, keeps the ways of this number that can still make up the rest, and notes the choices where only one side is left.
4. **`hinted`** is the tree with these bits announced before each variable.

**Where the guard gets lost.** The generated subtraction wraps one `less` per unit around the rest of the program. A failure shows only when the last number is read, and all failing leaves look alike. So the information has to come from the source term, and the hints have to stand before the numbers and not at the guard.

## 4. What is proved

| Statement | Name |
| --- | --- |
| A number whose value passes a test has the bits that `needed` gives | `Numbers.needed-right` |
| Without its hints, the tree is the guard's own lifted program | `Justified.erased` |
| **Every success below an announced condition satisfies it**, under every assignment and whatever was decided before | `Justified.justified` |
| **The same answers, in order and with repetitions, at each fuel** | `Pruned.answers-kept` |
| No skipped subtree has a derivation, at any fuel | `nothing-lost` |
| If the walked part isn't cut, the answers are all there are | `all-found` |
| Settled, the reference's outcome, if the solver's list has every key | `outcome-kept` |
| For the payment query, all of this for the generated tree itself | `Payment.tree-seen`, `same-result` |
| The pruned result has the certificate for the generated source term | `pruned-certified` |
| No function of the generated tree gives the target | `Controls.no-target` |

**What rests on the reader, and what doesn't.** No proof assumes that the reader recognises the right functions. Each query has two equations, `term-seen` and `tree-seen`, that Agda checks by computing. If the reader took another function for `minus`, these would fail.

**Keys.** The answers need no hypothesis on them. A key that is missing from the list gives no constraint, and one that comes twice is harmless. Only the status needs the full list, and the payment query proves that it has it.

## 5. Controls

| Case | What happens | Name |
| --- | --- | --- |
| Satisfiable | Three payments stay in order, and seven subtrees are skipped between them | `pays-four`, `four-skipped` |
| Contradictory | Refuted at the root after two constraints, before any choice | `too-much` |
| Cut before the failure | With fuel 3 the reference is cut. The pruned search says "not known", and settling gives "cut" | `cut-first` |
| Cut where it was walked | The status is known at once | `cut-seen` |
| Undecided | Without budget nothing is skipped, and all answers stay. With one constraint at a time, the contradiction is found one choice later | `no-budget`, `one-at-a-time` |
| **The hint of one branch moved above its sibling** | Two of three answers are lost, and it is proved that the moved hint isn't justified | `moved-loses`, `moved-unjustified` |
| A guard that draws again (`redrawn`) | The reader leaves it alone | `left-alone` |
| A subtraction that stops at zero (`forgiving`) | The reader leaves it alone. Put there all the same, the hint loses an answer | `left-alone`, `misread-loses` |
| The second query, with a fee | The same payments in its own order, since it reads `y` first | `with-fee` |

**Refused files**, each with an accepted twin: `MovedHint`, `ForgivingGuard`, `StatusOfWalk`, `MissingKey`.

**Random guards.** An account in Python finds the needed bits in another way: it lists every path through a number and takes what the passing ones have in common. Agda agrees with it by `refl` on 120 random guards and on all 66 payments with up to three coins of one and two coins of two, at every fuel up to enough. The random numbers include failures, repeated keys and lists with a key left out.

**Eleven faults** are all noticed. The proofs refuse ten. The eleventh lets the reader take any function for `minus`, and only the control `left-alone` notices it. My first control missed it: the landed lenient query subtracts from a literal zero, and the reader refused it for that reason. `forgiving` differs from `change` in that one function only.

## 6. Work

At most `b` coins of one and `c` of two. With fuel `b + c` the status is settled without any more search.

| `t`, `b`, `c` | Fuel | Nodes, reference | Nodes, pruned | Constraints looked at | Number parts read, reference | Number parts read, pruned | Number parts read for hints | Keys compared |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 4, 4, 2 | 6 | 67 | 30 | 32 | 142 | 69 | 126 | 162 |
| 120, 120, 60 | 180 | 249,061 | 9,571 | 7,920 | 712,295 | 26,285 | 375,937 | 1,256,500 |
| 240, 120, 60 | 180 | 243,453 | 6 | 8 | 701,257 | 430 | 24,757 | 1,084 |
| 241, 120, 60 | 180 | 243,451 | 0 | 2 | 701,073 | 0 | 20,855 | 0 |

- **Small queries lose.** For four units, reading the numbers for the hints costs about as much as the whole reference search.
- **The status may need a second search.** With fuel 90, paying 241 visits no node, but the status isn't known. Settling it visits all 100,011 nodes that the reference visits.
- **What is checked:** Agda agrees with the counts of nodes and constraints on the small cases above. The larger figures, and both kinds of discovery cost, are the Python account's model of the program. A key comparison goes through a list of bits, and arithmetic isn't counted.

`agda/ca18b/recorded/count.txt` has all eleven rows.

## 7. Limits

- **Sums only.** The guard is "`t` minus a sum of variables and units", with `t` a number that is known. A product, a call of another function, or two guards in a row aren't read. The variables may have any lifted numbers.
- **Each query needs its two equations.** They hold by `refl` for both queries, but there is no theorem that the generator always produces this shape. Such a theorem would be about the generator's reflection code, which Agda runs and doesn't verify.
- **Bits are announced only up to the first open choice.** If both sides of a choice are possible, nothing is said about what lies behind them. So a lower bound on `x` alone isn't announced.
- **Where the hints are computed.** They are part of the tree and computed when the search arrives there, each time from the whole numbers. Nothing is kept from one to the next.
- **Nothing was compiled or timed.**

## 8. Recommendation

1. **Let the generator hand over the guard** with the source term, if this goes further. The term has it, and the tree doesn't.
2. **Before a measurement, give the solver a direct way from a key to its unknown**, and compute the ranges once. Without that, the discovery costs would hide the saving.
3. **Keep the status apart from the answers**, as CA15E says. A generated guard doesn't change that.

No decision of Tim's is needed for this step to land.

## 9. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca18b/replay.py compare'` takes about three minutes, `fault` eight, and `count` a few seconds. CI doesn't run them.
- `agda/caf2/run.sh roots $(cat agda/ca18b/roots.txt)`: exit 0.
- `agda/scripts/check.sh` with `CLEAP_AGDA_BASE` set to the base commit: all eight parts passed.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged.
