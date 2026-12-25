# Report: step CA10A (a small certificate for answer occurrences)

24 December 2026 · Claude for Timothy Barbour · Brief [TASK-CA10A](../TASK-CA10A.md) · Trace [CA10A](../trace/CA10A.md) · Base `e9da3fd6` · Sources [`agda/clients/CA10A/`](../../agda/clients/CA10A), [`agda/test/refused/CA10A/`](../../agda/test/refused/CA10A), [`agda/ca10a/`](../../agda/ca10a)

## 1. Answer

**Yes: a client can depend on the source, the outcome and a reader of positions, and on nothing else.** [`Answers e r`](../../agda/clients/CA10A/Answers.agda) has four fields and names no tree, fuel or search. From it alone follow equal bags for two finished providers, the place of every answer of a cut run in a finished one, and proofs of absence. A provider needs no equation about how it ran.

**What it leaves out is now proved too.** An always-empty cut satisfies it, and so does a certificate that exchanges the two derivations of a repeated answer. A separate law for providers excludes the second, and CA8 meets it. Progress is CA10E's subject.

**I recommend `Answers` as what clients see**, with CA8's `Certificate` kept as evidence on the provider's side. One shared change would make the separation complete: moving three small definitions out of `Kics.Runtime` (section 4). Whether to keep the smaller certificate is Tim's decision, at the joint review of this round.

Every proof is in the compatible core, with `--safe` and warnings as errors. No shared file was changed.

## 2. The interface

```agda
record Answers {τ : Ty} (e : Exp ∅ τ) (r : Outcome (Val τ)) : Set where
  field
    founded : {v : Val τ} → v ∈ answers r → _yields_ {τ} e v
    once    : {v : Val τ} (m m′ : v ∈ answers r) → founded m ≡ founded m′ → m ≡ m′
    all     : Exhausted (status r) → {v : Val τ} → v ∈ answers r ≅ _yields_ {τ} e v
    agrees  : (x : Exhausted (status r)) {v : Val τ} (m : v ∈ answers r) → to (all x) m ≡ founded m
```

`founded` and `once` hold after any run. `all` and `agrees` need exhaustion.

| Consequence, in `Answers` unless noted | What it says |
| --- | --- |
| `one-lookup` | For a fixed reader, any bijection with that forward map finds the same position for each derivation |
| `same-reader` | The same for two certificates whose readers agree at each position |
| `absent` | A value that a finished run doesn't list has no source derivation |
| `part-of`, `part-of-once` | Any run's answers, also after a cut, have distinct places in a finished one |
| `part-of-founded` | Those places have **the same source derivation**. This is new against the sketch in the joint review, and it makes the map fit for clients that look at labels |
| `one-bag` | Two finished providers: for each value the positions correspond one to one |
| [`Scores`](../../agda/clients/CA10A/Scores.agda)`.reordered`, `one-score` | A client: one list is a reordering of the other, so every score in a commutative monoid is equal |

[`Examples`](../../agda/clients/CA10A/Examples.agda) states this for every query of CA8, every number and any two fuels that suffice (`any-fuel`), and against the source's own list (`as-reference`). Up-to at fuels 2 and 7, and the pair of zeros at 1 and 4, are written out.

## 3. For a provider

The introduction lemma, in [`Provider`](../../agda/clients/CA10A/Provider.agda), with `e`, `r` and `D : Val τ → Set` implicit:

```agda
introduce : (translation : (v : Val τ) → _yields_ {τ} e v ≅ D v)
          → (read : {v : Val τ} → v ∈ answers r → D v)
          → (distinct : {v : Val τ} (m m′ : v ∈ answers r) → read m ≡ read m′ → m ≡ m′)
          → (exact : Exhausted (status r) → {v : Val τ} → v ∈ answers r ≅ D v)
          → (same-map : (x : Exhausted (status r)) {v : Val τ} (m : v ∈ answers r) → to (exact x) m ≡ read m)
          → Answers {τ} e r
```

`D` is whatever derivations the provider has. At `D = Derivation [] t` the first premise is CA8's `Translation e t`, for any tree. `introduce-lookup` asks for less: for an injective reader, a lookup that the reader undoes is enough, and the bijection follows.

| Provider | `D` | Where |
| --- | --- | --- |
| CA8's search | derivations in the tree | [`FromSearch`](../../agda/clients/CA10A/FromSearch.agda) |
| The source's own list | the source derivations | [`FromSource`](../../agda/clients/CA10A/FromSource.agda)`.reference` |
| That list reversed | positions in another list | `FromSource.backwards`, by `introduce-lookup` |

The last two have no tree, no fuel and no equation about a run.

**The separate law.** `Follows a translation read` says that the certificate `a`, taken through the named translation, reads each position as the provider did. Every certificate made by `introduce` meets it (`introduce-follows`), and CA8's does with its own `soundness` (`certificate-follows`). It leaves exactly one reader (`follows-unique`).

## 4. What is imported and generated

> The extraction tried here is a part of the study since step [CA11J](../trace/CA11J.md): the first four roots no longer reach `Kics.Runtime`. The table and `extracted.txt` are those of `3f7ca768` and before.

`agda/ca10a/run.sh` asks Agda for a fresh dependency graph of each module, and compares it with [`closures.txt`](../../agda/ca10a/closures.txt). Each module of the project that is reached has the core's options and no others. Beyond these there are only Agda's builtins.

| Root | Modules of the project reached | Of the search and its proofs |
| --- | --- | --- |
| `Answers`, `Provider`, `Consumer` | 5, 6, 6 | `Kics.Runtime` only |
| `Scores` | 14 | `Kics.Runtime`, `Kics.Supplies`, `Link.Follow`, `Link.States`, by way of `CA9C.Observers` |
| `FromSource` | 8 | `Kics.Runtime` only |
| `FromSearch` | 37 | all of CA8's proof |

**So the present imports do prevent full isolation, in three places.**

1. **`Outcome`, `Status` and `Exhausted` are defined in `Kics.Runtime`, beside `Tree` and `search`.** This is the one indirect reference in the type `Answers`. The minimum extraction is a module with these three definitions, which `Kics.Runtime` re-exports. The run tries it on a copy: `Answers`, `Provider` and `Consumer` then reach no search, and CA8's adapter is still accepted unchanged.
2. **`CA9C.Observers` keeps its lemmas on lists beside those on trees.** The run splits it on a copy too, and then `Scores` reaches no search either.
3. **`Query` is defined in `Search.Programs` with the generated programs.** A client that names CA8's requests reaches them. One that takes any source expression, as `Consumer` does, doesn't. I haven't tried moving it.

[`Consumer`](../../agda/clients/CA10A/Consumer.agda) is a small client that runs its evidence: for each answer of one provider it prints the position of that very occurrence in another. Translated alone it generates 6 modules of the project ([`generated.txt`](../../agda/ca10a/generated.txt)). The whole program, with all providers, generates 47, since the providers' proofs are used when it runs. **So I claim no saving in program size from the smaller interface.** What becomes small is what a client is checked against.

The compiled program gives the 18 answers in [`expected.txt`](../../agda/ca10a/expected.txt), which I wrote by hand before running it. For example, with places in the reference:

| Request | Outcome | Places |
| --- | --- | --- |
| Up-to 2, fuel 1 | cut, 2 | 0 |
| Up-to 2, fuel 2, placed in the reversed list | exhausted, 2 1 0 | 2 1 0 |
| The reference, placed in a cut search | exhausted, 2 1 0 | none are promised |
| Pair of zeros | exhausted, twice (0,0) | 0 1 |
| Pair of zeros, swapped certificate | the same | **1 0** |

## 5. Controls

All in [`Controls`](../../agda/clients/CA10A/Controls.agda) unless named.

- **The empty cut** certifies itself for every program (`empty-cut`). A cut with any one derivable answer does too, so a larger budget may lose what a smaller one returned (`unsteady-answers`, `not-kept`).
- **A consistent swap passes.** `relabel` shows this for any rearrangement of the source derivations of each value, put into both forward maps and undone in the inverse. `Twice` does the exchange for any finished list with one value twice. At the first position the swapped reader gives the second derivation (`swapped-first`), so the commuting equation with the original reader fails there (`readers-differ`).
- **With the reader fixed** the same exchange of the bijection alone is refuted (`fixed-reader`).
- **The law excludes the swap** (`swapped-strays`, and `not-following` for CA8's pair of zeros).
- **A finished list with an answer lost, doubled or wrong** has no certificate (`lost`, `doubled`, `wrong`).

Five files must be refused, each with an accepted twin: the swapped reader under the law, the swapped bijection with the reader kept, a place in a cut list, the empty list as a finished run, and asking `Answers` for the run behind it.

## 6. Limits

- **The law is relative to the translation that it names.** If the translation is rearranged in the same way, the swapped certificate meets the law again (`relabel-follows`). So `Follows` ties a certificate to a provider's reader through one agreed translation. It isn't evidence about which branch the compiled program took.
- **The source expression is trusted to be the intended one,** as in CA8. Comparing with the reference doesn't test that, since both are given the same expression.
- **Nothing is said about finishing.** `part-of` needs the second provider to have finished.
- **Only CA8's two queries have a certified search here.** The theory is for any closed expression of the pilot's language.

**Cost of maintenance.** The nine modules have about 600 lines with comments, of which the interface and its consequences are 86. Proofs about the closed pair of zeros made Agda compare whole certificates: the first version ran out of 15 GB. Stated for any certificate and then applied, the module is accepted in about 16 seconds once the pilot is checked. New clients should do the same.

## 7. Recommendation

1. **Give clients `Answers`.** Let a provider use `introduce`, and state `Follows` beside its certificate.
2. **Extract `Outcome`, `Status` and `Exhausted`** when the shared pilot is next edited. In the trial CA8's proof is accepted unchanged. `agda/scripts/check.sh` has to change with it, since it looks for `Kics.Runtime.T_Outcome` in generated code.
3. **For the join with CA10B:** its reader and exactness fit `introduce` with its own `D`. `one-bag` then gives the completed bag, and `part-of-founded` the label-sensitive client.
4. **For Lean (Q22):** the four fields and `part-of-founded` are a statement of the client guarantee without the search. The fixed-reader argument needs no function extensionality.

## 8. To repeat it

```
agda/ca10a/run.sh            # graphs, the compiled answers; at 3f7ca768 also the trial extraction
agda/scripts/check.sh        # the whole Agda check, which includes the new modules and refusals
```

Not run by CI: `agda/ca10a/run.sh`.
