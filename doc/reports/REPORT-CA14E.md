# Report: step CA14E (a pair binder beneath a live outer binder)

25 December 2026 · Claude for Timothy Barbour · Brief [CA14E](../TASK-AGDA-AFTER-528.md#ca14e) · Continues [CA12G](REPORT-CA12G.md) · Trace [`doc/trace/CA14E.md`](../trace/CA14E.md) · Baseline `996a0f86` (#528) · Sources [`agda/clients/CA14E/`](../../agda/clients/CA14E), [`agda/test/refused/CA14E/`](../../agda/test/refused/CA14E)

## 1. Answer

**CA12G's rule for a match on a pair needs no change beneath ordinary binders.** With the binders judged by the rule of `bindᵉ`, the source derivations correspond one to one with the derivations of the generated program, and the final decisions agree. This is proved for any number of binders above one match, for open terms, and for any earlier decisions of the caller.

**The narrowing obligation that CA12G left open is stated, and it holds** for the match and for the binders above it. Only its transfer into the shared language is missing (section 4).

**Small tests with coins are weaker than they look here.** The outer value and the two fields have one type, so a wrong index still type-checks. Swapped fields give the same answers for two fresh coins. An outer variable that is shifted once instead of twice passes with fresh coins and with a shared one. Three triples of numbers, each with two of them equal, separate all four arms that I tried (section 5).

This is a proof study in a local extension. `Exp`, the generator and the refusal `MatchOnPair` are unchanged.

## 2. The scope and the guards

A `Scoped` term is a match, or a binder above a `Scoped` term. In the arm beneath one binder, `here` is the second field, `there here` the first, and `there (there here)` the outer value. Each further binder adds one `there` for a variable above it and moves neither field.

| Guard | Arm for `x` and `pair a b` | Demands |
| --- | --- | --- |
| `matched` | `b` if `x = a`, else failure | all three |
| `matchedSecond` | `a` if `x = b`, else failure | all three |
| `twiceFirst` | `x`, after comparing `a` with itself | `x` and `a` |
| `twiceBack` | `a`, after comparing `a` with itself | `a` |
| `second` | `b` | `b` |
| `keep` | `x` | `x`, and of the pair the constructor alone |

The guards are lifted by the unchanged generator. Their arms are written by hand as source terms in [`Expected`](../../agda/clients/CA14E/Expected.agda), which imports the source language alone. `certify` can't read a match, but it can read the same right-hand side with the fields as arguments. It finds the terms written by hand (`by-hand`), and the arms used in the proof are these terms too (`arms`).

## 3. What is proved

| Statement | Name |
| --- | --- |
| Two derivations of one result that make the same choices are equal | `Scope.unique-scoped` |
| The program is the forcing of the pair followed by the arm. The binders force nothing | `Link.linkˢ` |
| The derivations for any demanded part of the result, or for a whole observed value, match the source derivations together with a demand on the variables | `Demandedˢ`, `Observedˢ` |
| Corresponding ones end with the same decisions, as far as lookups tell | `same-end` in both |
| These are the least union of the decisions for the pair and those for the arm | `field-labels` |
| For a closed program: one derivation for each source derivation, with the decisions that the translation reads off it | `closedˢ`, `closed-labelsˢ` |

The proof is an induction on the binders. At the bottom it uses CA12G's results. Above, each fact has the clause that `Link` has for `bindᵉ`, and `CA12G.Correspond` then gives the theorem. The caller's premises are the usual two: nothing is decided yet in the program's region, and the values passed in hold no identity of that region.

`Cases`, section 7, has an open example. The caller's coin is already decided. It is bound again as the outer value, and it is the first field as well. The program decides only the coin of the second field, and it demands the caller's value once.

## 4. The narrowing obligation

`Meaning.Narrow` proves of every construct of `Exp` that a derivation depends only on what it demands. It holds, with the same choices, in every environment that has that much. [`Narrow.Obligation`](../../agda/clients/CA14E/Narrow.agda) states this for any judgement:

- **moved**: from a derivation with the demand `Δ` in one environment, one in any environment that has at least `Δ`;
- **alike**: the moved derivation makes the same choices.

`for-the-match` and `for-the-scope` prove it, and `narrowˢ≅` concludes that the derivations with one demand are the same in all such environments. The proof uses `narrow` for the pair and for the arm as it stands.

**What is still missing** is the clause inside `Meaning.Narrow` itself. It is mutual with the other constructs, so it can be written only once the match is a constructor of `Exp`. I expect the text above to carry over, with recursive calls for the uses of `narrow`. That is a judgement and not a proof. The correspondence in section 3 doesn't depend on this result.

## 5. The controls

The rows are in [`Cases`](../../agda/clients/CA14E/Cases.agda): 29 programs, each computed from the source rule and from the generated program, with the decisions on the outer coin and on the coins of the fields.

**Do the answers tell shared from fresh draws?** The number is how often each of 0 and 1 is an answer. Every entry is computed twice: from the program, and from a meaning for plain numbers together with a list, written by hand, of the draws that each arm looks at.

| Guard | `pair (fresh coin) (fresh coin)` | `pair x (fresh coin)` | `pair d d` | What it tells |
| --- | --- | --- | --- | --- |
| `matched` | 2 | 2 | 1 | the doubled draw only |
| `matchedSecond` | 2 | 1 | 1 | fresh from both others |
| `twiceFirst` | 2 | 1 | 2 | the outer value in the first field only |
| `twiceBack`, `second`, `keep` | 1 | 1 | 1 | nothing |

No single guard tells all three apart by its answers. `matched` and `matchedSecond` together do. The final decisions tell more: `matched` flips three coins with the first pair and two with the second.

**A field that is read twice.** Suppose that each use were a draw of its own. `twiceFirst` would then have the same answers with the same frequencies (`redraw-unseen`), so it can't show that a field is shared. `twiceBack` has twice as many answers then (`redraw-seen`). A test of a repeated field has to return the field as well.

**Wrong arms for `matched`.** The numbers are an outer value with a pair of numbers.

| Arm | 2 with (2, 5) | 5 with (2, 5) | 2 with (5, 5) | Caught by coins, with fresh fields or `x` in the first |
| --- | --- | --- | --- | --- |
| correct | 5 | none | none | |
| fields swapped | none | 2 | none | only with `x` in the first field |
| outer variable not shifted | none | none | 5 | yes |
| outer variable shifted once | 5 | 5 | 5 | **no** |

**Failures.** With `pair failure failure`, `keep` answers and `matched` doesn't. With a failure before the pair neither answers. If the outer value fails, `keep` has no answer, and `second`, which doesn't read it, has one.

**Ignored choices.** `keep` counts no coin of the fields, and `second` counts neither the outer coin nor that of the first field.

The order of the source's list differs from the program's search for `twiceFirst`, in two of the three pairs. The rows are the same. No theorem here speaks of order.

## 6. Limits

- One match, at the bottom of a chain of binders. It can't stand in an argument, under a constructor or in a branch, and matches don't nest.
- Pairs of natural numbers only. The arm and what is bound are terms of today's `Exp`.
- The `Scoped` terms of the programs are written by hand. Each is checked against its generated program, and `certify` proposes none.
- The tables cover the arms and pairs listed. They don't show that these tests catch every wrong index.
- Nothing is said of fuel or cost. Nothing was compiled or timed.

I wrote the expected rows from the declarations. In the case of `twiceFirst`, I took the order of the program's list from its computed output.

## 7. Evidence

| Check | Result |
| --- | --- |
| `agda/scripts/check.sh`, on a clean checkout of `0b8961a` at the baseline | Exit 0 in 16 minutes on four cores: all seven parts. The six modules were accepted and the five refusals refused as expected |
| `agda/caf2/run.sh roots`, same checkout, all six modules | Exit 0: all in the compatible core under `--safe -W error`. They reach 12 (`Expected`), 16 (`Scope`), 18 (`Narrow`), 52 (`Link`), 64 (`Programs`) and 75 (`Cases`) modules |
| `agda/scripts/check.sh modules studies1 studies2 clients`, with the same files on `main` at `207bcf8` | Exit 0 in 16 minutes. The other parts don't read these files and weren't run there |
| `agda/caf3/gate.py check`, on the same trial with this step's inventory | Passed |
| Refusals, each with an accepted twin above the wrong line | Five: the outer variable unshifted, the fields swapped, the outer value for a fresh draw, the pair left out, an ignored outer choice counted |
| `MatchOnPair` | Unchanged, and still refused |

There are no postulates and no holes, and `Agda.Builtin.Strict` isn't reached.

**Replay**, from the repository's root:

```
nix-shell --pure agda/toolchain.nix --run 'cd agda && agda clients/CA14E/Cases.agda'
nix-shell --pure agda/toolchain.nix --run 'cd agda && agda clients/CA14E/Narrow.agda'
agda/caf2/run.sh roots clients/CA14E/Expected.agda clients/CA14E/Scope.agda clients/CA14E/Narrow.agda clients/CA14E/Link.agda clients/CA14E/Programs.agda clients/CA14E/Cases.agda
agda/scripts/check.sh
```

**Checked, observed, assumed.** Every statement that names a definition is checked by Agda. The tables of section 5 are computed by Agda's evaluator, not by a compiled program.

## 8. Recommendation

**Keep the match out of the source language until a client needs it**, as CA12G advised. This step removes one reason for doubt: a guard beneath a binder needs no new rule, and narrowing isn't an obstacle.

If the constructor is added later, its tests should have the three triples of numbers for the indices, and `matchedSecond` with `matched`, or the final decisions, for sharing.
