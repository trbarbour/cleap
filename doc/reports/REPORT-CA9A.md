# Report: step CA9A (when is the conversion forced by the interface?)

24 December 2026 · Claude for Timothy Barbour · Brief [TASK-CA9A](../TASK-CA9A.md) · Trace `doc/trace/CA9A.md` · Base `68e2d39e` · Sources `agda/clients/CA9A/`, `agda/test/refused/CA9A/`, `agda/ca9a/`

## 1. Answer

**The interface forces the conversion when it gives a way to build a map into the new representation, and a proof that two maps with the same observations agree.** All three examples have this form. The conversion, both inverse laws, and the agreement of direct and composite routes then follow, in the compatible core and without univalence.

| Example | What determines the map | What leaves it open |
| --- | --- | --- |
| Labelled choice | One question: "which of the two codes?" | Naturality, invertibility, equal branches, or complement alone |
| Product | The two projections | A hidden cache, which no projection shows |
| Natural numbers | Zero and successor | A second spelling of zero |

**Structured univalence adds one thing here: dependent clients move in one step.** It isn't needed for the conversion or for its laws. For these small clients that isn't a reason to put it in the core.

**We recommend the local module `CA9A.Canonical` (23 lines of code) as a pattern to copy, not a shared framework.** Section 6 gives the reasons.

## 2. The labelled choice (`Labels`)

`KeepsMap f` is the branch law for any function `f : Side → Code`. CA7's `Keeps c` is, by definition, `KeepsMap (to c)`.

| Statement | Proof |
| --- | --- |
| The law at the codes alone gives `f s ≡ straightTo s` | `one-question`, by `rebuild` and `labels` |
| The whole law and agreement with `straightTo` imply each other | `keeps→straight`, `straight→keeps` |
| For a correspondence the law settles the inverse too | `keeps→inverse` |
| Any one pair of unequal labels is a complete test | `any-two-labels` |
| The same map comes from the two injections of `⊤ ⊎ ⊤` | `straight-derived`, `keeps→labels`, `labels→keeps` |

**Why one question is enough.** Naturality says that choosing and then applying `k` equals applying `k` to both branches and then choosing. Any answer `choose l r` is the image of `choose left right` under the function that sends `left` to `l` and `right` to `r`. So a natural selector is `pickSide` of exactly one side (`determined`, `asked-unique`). Naturality is a hypothesis here. We don't derive it from the type.

**The crossed map** is invertible, natural (`crossed-natural`) and right on equal branches (`crossed-equal-branches`). It passes a test at `l` and `r` only if `l ≡ r` (`crossed-only-equal`), so any two unequal labels refute it.

**Booleans and bits.** Exactly two maps preserve complement: the usual one and the active-low one (`two-remain`, `they-differ`). Adding `false ↦ b0` leaves one (`one-label`).

## 3. Products (`Products`)

A `Product A B` has two projections, pairing from any context, both projection equations and pointwise uniqueness. There are three implementations: a record, a data type that stores the second field first, and the pair of `Kics.Base`.

- **Derived by uniqueness:** identity, both round trips, direct against composite (`three-agree`), and commuting with a change of context (`pair-context`, `repair-pair`).
- **A fast path** `reverse`, written by pattern matching, is accepted from its two projections, each by `refl` (`reverse-derived`).
- **A swap of two fields of one type** has an inverse, and is right on equal fields only (`swapped-only-equal`, `swapped-fails`).

**With an ignored Boolean cache, exactly the uniqueness of maps *into* the cached pair is lost.** Pairing and both equations survive for either cache value. `fill true` and `fill false` have the same projections and differ. `no-only` shows that no choice of pairing restores uniqueness, provided there is a pair at all. Maps from the cached pair into a real product stay unique (`drop-unique`). One round trip is exact (`drop-fill`). The other holds for the projections, and no encoder makes it exact (`no-encoder`). The relation that repairs this is CA9B's subject.

## 4. Natural numbers (`Naturals`)

The binary numerals have digits 1 and 2, as in CU0, so each number has one spelling. An algebra is a type in `Set` with a point and an endomap.

**Initiality of the binary numerals is proved on the numerals themselves.** A digit reads the rest of the numeral in the algebra whose step is two steps. Uniqueness uses a native `double`. No Peano number occurs in the proof. So the inverse laws of `toBin` and `toNat` follow from two independent initiality proofs, and the derivation isn't circular. We didn't need to transfer initiality through an encoding.

- **Direct decoder and encoder.** `decode` works by doubling. `encode` takes off one digit at a time, with fuel. Each equals the derived map once it is shown to preserve zero and successor (`decode-derived`, `encode-derived`). Their inverse laws then need no induction (`decode-encode`, `encode-decode`).
- **Addition, the second client.** `plus-agrees` says that any two operations with addition's two recursion equations correspond. The native digit-wise `_⊕_` needs only `⊕-step`, a finite case analysis with induction on the digits. `toBin-+` and `toNat-⊕` are then one line each.
- **A redundant zero.** In digits 0 and 1, `end` and `o end` both spell zero. Decoding still preserves zero and successor, and `value (spell n) ≡ n` holds. No encoder restores the spelling (`raw-no-encoder`). Uniqueness fails too: `positive` and `written` are both homomorphisms, and differ at `o end` (`raw-not-initial`).

## 5. The route through the Structure Identity Principle (`Structured`)

This module is full Cubical, and **experimental evidence** under the known limits of `--safe` there ([CA8 §4](../TASK-CA8.md#4-foundational-safeguards)). Nothing in the core imports it, and the core can't: `CoreImportsStructured` is refused.

**Setup.** The carrier is a type, the structure is two labels, and a morphism is an equivalence that keeps both. The library route worked, by its product of two pointed structures. The one hypothesis on law fields is that the codes form a set, proved as `isSetCode`.

| What is unique | Statement | Needs |
| --- | --- | --- |
| The function | `function-unique` | The core's `one-question`; no inverse |
| The structured equivalence | `equivalence-unique` | Codes form a set |
| The path between structured types | `path-unique` | The line above, and the principle |

- **The labels matter.** Without them there are two different paths `Side ≡ Code` (`bare-paths-differ`). So a bijection of carriers doesn't give a unique path.
- **The branch law as structure.** Restricted to results that are sets it is a proposition, and again leaves one equivalence (`branch-equivalence-unique`). For results in the circle it has two different proofs, even for the right map (`circle-law-varies`). So CA7's law over all types can't be assumed to be a proposition. We don't know whether its proofs uniform in *all* types are unique.
- **Moving a dependent client.** `moved` transports any family over labelled types, with its laws. `weight-observed` and `swap-observed` state what the moved operation does in terms of `straightTo`. `moved-unique` says that no other labelled path would give another result.
- **Initiality in sets and for all types.** The core's theorem is about functions. For a target that is a set, it gives a contractible type of homomorphisms (`initial-in-sets`). For any target we proved contractibility for Peano numbers directly (`nat-higher`). The binary numerals get it along a path built from the core's comparison (`bin-higher`). A single function can have different evidence that it is a homomorphism (`evidence-varies`), so equality of functions alone doesn't settle this.

## 6. What each route costs

Lines of code, without comments and imports:

| Example | Supplied by hand | Derived | By `refl` |
| --- | --- | --- | --- |
| Choice | Interface 23, three instances 15 | `relabel`, inverses, composites | All case equations; `straightTo` keeps the labels |
| Product | Interface 24, three implementations 35 | `repair`, inverses, composites, change of context | Both projection equations; the fast path's obligations |
| Numbers | Interface 36, Peano 11, binary 44 | `toBin`, `toNat`, inverses | Zero; the successor only for Peano; closed runs |

| Second client | Extra lines | What it reused |
| --- | --- | --- |
| Booleans and bits | 11 | Everything: no new proof of an inverse |
| Direct decoder | 14 | Uniqueness |
| Direct encoder | 62, mostly about fuel | Uniqueness |
| Addition | 21 general, 27 for `_⊕_` | Uniqueness, into an algebra with another point |
| Moved weight, then moved swap | 9, then 9 | 41 lines of setup |
| Higher initiality of binary | 4, after 8 for the structure | The core's comparison and `nat-higher` |

**`Canonical` saves little text.** Its derived part is 13 lines, and each kind of object pays about 12 to instantiate it. What it gives is a list of the obligations: a comparison, that it preserves the structure, and uniqueness. It leaves the choice of structure to a person, and can't check it.

**Checking** each module again, with its imports already checked, took 0.1 to 0.4 s for the four core modules and 2.6 s for `Structured` (three runs each, on four cores).

**Running** (`agda/ca9a/run.sh measure`, three runs, within 10% except where a range is given). All routes give the answers that the theorems say.

| Work | Native | Through the derived maps |
| --- | --- | --- |
| Add 100,000 ten times | 0.01 s | 1.0–1.1 s |
| The same twenty times | 0.01 s | 4.3–4.6 s |
| Decode 5 · 2¹⁸ | 0.01 s | 0.12–0.17 s |
| Decode 5 · 2²⁰ | 0.04 s | 0.55 s |

These include start-up. **So uniqueness is best used to justify the fast map, not to run the derived one.** The driver has 18 generated modules, 78 kB of Haskell, and none from the Cubical comparison.

## 7. Recommendation

1. **Keep the comparisons in the core.** Before a conversion is accepted, name the observations that determine it, and one wrong but invertible map that they refuse.
2. **Copy the pattern of `Canonical` when an interface has three or more implementations, or a fast path.** For two implementations and no fast path, two short inverse proofs are simpler. No registry, no inference, and no change to CA7.
3. **Use the structured path only when several dependent clients have to move.** The setup is 41 lines, and each client still needs its own observation equation.
4. **For CA9B:** the cached pair and the redundant zero fail in the same way. Existence survives and uniqueness into the representation doesn't.

## 8. Checks, trust and limits

| Command, on Agda 2.8.0.2, cubical 0.9 and GHC 9.12.4 | Result |
| --- | --- |
| `agda/scripts/check.sh`, from a clean copy | 65 files accepted, 62 refused as expected, all routes as before; 7.3 minutes on four cores |
| `agda/ca9a/run.sh` | Compiled; 13 answers equal `agda/ca9a/expected.txt`, which was written apart from the program |
| `agda --dependency-graph` on `Labels`, `Products` and `Naturals`, in a copy without `Univalence` and `Structured` | Accepted; they reach only `Canonical`, `Kics.Base`, `Kics.Bag`, builtins and, for `Labels`, `Interface.Choice` |

- **Refused files**, each with an accepted twin where the claim has one: `CrossedLabels`, `SwappedFields`, `CachedUnique`, `RedundantZero`, `LostCarry`, `CoreImportsStructured`, `BarePath`.
- **Trusted:** Agda and, for the compiled run, its GHC backend, GHC, and one postulate for input and output. The run isn't part of CI.
- **Universe.** Results and algebras range over `Set`, not over larger universes.
- **Proposed only:** that other CLeaP interfaces fit this pattern. We tried no search, store or constraint. The examples have no effects and no partial information.
- **"Equivalent"** for the branch law means that each side implies the other. `isPropKeepsInSets` gives more, for sets only.
