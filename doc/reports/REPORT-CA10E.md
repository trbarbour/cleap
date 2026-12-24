# Report: step CA10E (what a larger fuel preserves)

24 December 2026 · Claude for Timothy Barbour · Brief [TASK-CA10E](../TASK-CA10E.md) · Trace [`doc/trace/CA10E.md`](../trace/CA10E.md) · Base `e9da3fdc` · Sources [`agda/clients/CA10E/`](../../agda/clients/CA10E), [`agda/test/refused/CA10E/`](../../agda/test/refused/CA10E), [`agda/ca10e/`](../../agda/ca10e)

## 1. Answer

**With more fuel the present search keeps every occurrence that it had found, with its derivation and in the same order.** This holds for every finite tree, every value, and any decisions made before the search. New answers may appear anywhere: before, between or after the old ones. So the old list isn't in general the beginning of the new one.

**Once exhausted, the search stays exhausted and its ordered list never changes again.** The height of the tree is enough fuel. The least enough fuel is `need`, which can be smaller.

**None of this follows from what CA8 certifies**, since that speaks of one fuel at a time. Section 5 has providers that pass at every budget and break each conclusion. Another scheduler has to prove the premises of section 4 itself.

Everything is proved in the compatible core. `Outcome`, `Certificate` and all shared modules are unchanged. The conclusions are about this fuel policy on finite trees. They say nothing about the fairness of an unbounded search.

## 2. The laws

`Fuel` proves these for `search n δ t` with any `δ` and `t`. Write `extend` for the map from positions of `v` at `n` to positions at `m`, given `n ≤ m`.

| Law | Name | How it is proved |
| --- | --- | --- |
| `extend` keeps the derivation: `sound m (extend x) ≡ sound n x` | `within-reads`, `extend-reads` | Recursion on the tree |
| The old list is a sublist of the new one, in order, and `extend` follows it | `within`, `in-order` | The same recursion; `extend` is defined from it |
| `sound` is injective at each fuel | `sound-injective` | From `find-sound` |
| `extend` is injective | `extend-injective` | From the two rows above |
| `extend` from `n` to `n` is the identity; two steps make one | `extend-identity`, `extend-compose` | Both sides have the same reading, so they are equal |
| Any map that keeps derivations is `extend` | `only-one` | The same |

The identity and composition laws hold pointwise for any proofs of `n ≤ m`, so it never matters which proof is given. No function extensionality is used.

**Decided choices.** A choice that `δ` decides is followed at any fuel, also at zero. A list can grow only below an open choice met at zero fuel, where the old list is empty. For example `choice a (ret 4) (ret 5)` with `a` decided to the left gives `[4]`, exhausted, at every fuel (`followed`, `stays`).

## 3. Exhaustion, and how much fuel

- **It persists** (`persists`), and then the whole result is the same: `stable` proves `search n δ t ≡ search m δ t`.
- **A sufficient bound**: `height t`, by the existing `exhausts`. All results from there on are equal (`stable-from-height`).
- **The least bound**: `need δ t`. The search is exhausted at `n` exactly when `need δ t ≤ n` (`enough`, `needed`), and `need` is at most the height (`need≤height`).

The two differ when a path meets a choice again, or when the choice was decided before. `again` has height 2 and needs 1. `branch`, already decided, has height 1 and needs 0. For a certificate that must hold at some fuel, the height will do. To say that a smaller fuel cuts, use `need`.

**In the source.** `Source.Through` takes any tree and any translation, and carries all the laws over to source derivations. Its reader is by definition the `source` of CA8's certificate. `family-reads` says so for the generated family:

`source (certified q m) (family-extend q n m p x) ≡ source (certified q n) x`

**For `upTo k` height and least fuel are both `k`**, for every `k` (`up-to-height`, `up-to-least`). So `upTo k` is exhausted from fuel `k` on and cut below it. This rests on identities: each choice of `upTo` has a longer one than those above it.

**The translation must be the same at both fuels.** The two equal pairs of `two-zeros` can be named either way round, and CA8's certificate accepts both. With one naming at fuel 1 and the other at 2, one position stands for two different occurrences (`translations-matter`). `certified` fixes one translation for each query, so this doesn't arise there.

## 4. What another scheduler has to prove

`Budgets` states the laws for any `Provider`: a result for each budget, one fixed `read`er for each, that is injective (`distinct`) and reaches every derivation on exhaustion (`complete`). The premises about two budgets are separate.

| Conclusion | Needs, beside `Provider` |
| --- | --- |
| `extend`, injective, with identity and composition | `Nested`: each occurrence is found again with more budget, with the same reading |
| After exhaustion the positions correspond one to one, so the bag is settled | `Nested` |
| After exhaustion the ordered answers are equal | `Ordered`: `Nested` by a sublist |
| Exhausted at a larger budget too, so the results are equal | `Persistent` as well |
| Some budget is enough | `Finishes`: a bound, such as `height` here |
| Any of these for source derivations | One translation for all budgets |

`Provider` asks for what #451's smaller certificate gives, at every budget: `founded` is `read`, `once` is `distinct`, and `all` with `agrees` gives `complete`. I haven't tried this adapter, since that interface is CA10A's.

A right-first search that uses fuel in the same way should satisfy `Ordered` by the same recursion with the sides exchanged. That is an expectation, and not a result.

## 5. What fails

| Claim | Counterexample |
| --- | --- |
| The old list is the beginning of the new one | `late-left`: `[2]` at fuel 1, `[0,1,2]` at fuel 2 (`not-a-prefix`) |
| If the values do begin alike, positions stay | `sevens`: `[7]`, then `[7,7,7]`. The old 7 goes from place 0 to place 2, and the new place 0 is another derivation (`seven-moves`, `stay-breaks`) |
| Sound, and exact on exhaustion, so it finishes | `silent` always reports an empty cut. `stuck` always reports `[7]`, cut, for a tree that also yields 8. It is `Ordered` and `Persistent` too |
| Lists that grow keep their occurrences | `switching`: `[7]`, `[7]`, `[7,7]` for two derivations of 7. The first 7 is the left one and the second is the right one. The values grow as sublists, and it finishes and persists (`switching-loses`) |
| Occurrences are kept, so the ordered list settles | `turning`: `[7,8]`, then `[8,7]`, both exhausted |
| Occurrences are kept in order, so the status persists | `forgetting`: `[7]` exhausted, then `[7]` cut |

`switching` answers the brief's question about counts in its strongest form. Equal lists at successive budgets don't show that the same occurrences were found.

For `upTo` the old list happens to be a prefix in the cases tested by CA8, `[2]` then `[2,1,0]`, since each left branch is one answer. A client shouldn't rely on it.

Six refused files each have an accepted twin before the refused line: `SamePlace`, `LessFuel`, `OneTooFew`, `StableAfterCut`, `SwitchedOccurrence`, `OpenFuel`.

## 6. Trust

Each of the four modules was checked as a root from no interface files, in a copy without the Cubical library and without `src/Univalence`. Agda's `--dependency-graph` gives what each reaches, recorded in `agda/ca10e/closure.txt`.

| Root | Our modules reached | Builtin modules |
| --- | --- | --- |
| `Budgets` | 4 | 8 |
| `Fuel` | 5 | 8 |
| `Controls` | 6 | 8 |
| `Source` | 37 | 14 |

Every one of our modules reached has exactly the options `--safe --cubical-compatible`, under a library file with `--safe -W error`. There is no postulate and no new assumption. What is trusted is Agda's checker with these builtins. `Source` also rests on CA8's proof of the translation, and reaches the reflection builtins through the generator. The general laws and the controls don't.

## 7. Limits and cost

- **Finite trees only**, and fuel that counts open choices on a path. Nothing here speaks of a tree that is produced without end, or of a scheduler with another budget.
- **The laws compare runs from the same decisions.** Adding a decision selects among derivations, and isn't progress.
- **Nothing was compiled.** The maps are for proofs. A client that wants old positions at a larger fuel at run time would pay for a second search as well.
- **`exact-sound` is proved a second time** in `Fuel`, 14 lines, since `Search.Certificate` keeps it private.
- **Size:** 735 lines in four modules, about a third of them controls. The three that don't import the source link check in about six seconds from clean. `Source` takes about three minutes, almost all of it CA8's imports.
- **Maintenance:** one trap cost the most time. Where a clause is absurd in a position, Agda may split the equations inside the positions instead and then warn (`UnsupportedIndexedMatch`), which is an error here. Writing the absurd clauses out avoids it.

## 8. Reproducing this

- The replay: `agda/ca10e/check.sh`, about three minutes. `agda/ca10e/check.sh search` leaves out `Source` and takes seconds. CI doesn't run this script.
- The whole pilot check: `agda/scripts/check.sh`. Its five parts were run on the tested tree, side by side, and passed: 102 files accepted, 84 refused as expected, and the compiled clients and routes answered as before.
- Versions: Agda 2.8.0.2 from `agda/toolchain.nix`, which is unchanged. The tested revision and its CI run are named in the pull request.

## 9. Recommendation

1. **Keep progress apart from the certificate of one run**, as a property of a scheduler. A client that asks twice should ask for `Ordered` and `Persistent`, or for `Nested` if only the bag matters.
2. **Let the joint step apply `Budgets` to the right-first search** if its provider can prove `Nested` or `Ordered`, and claim no progress otherwise. The two searches at one cut need not contain one another, and nothing here compares them.
3. **Move into shared code only on a second use.** The first candidates are `exact-sound`, by making it public, and `need`.

No decision of Tim's is needed for this step to land.
