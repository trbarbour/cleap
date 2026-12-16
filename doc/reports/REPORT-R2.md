# Report: step R2 (sort-safe products)

16 December 2026 · brief: `doc/TASK-R2.md` · code: `KicsLean/Sorts.lean`, `KicsLean/SortedModel.lean`, `KicsLean/SortedSearch.lean`, `KicsLean/SortedTests.lean`, `KicsLean/Products.lean`, `KicsLean/ProductQueries.lean`

Every theorem of the brief, Z1 to Z18, is proved, with no `sorry` and no new axiom. Every headline theorem depends on at most `propext` and `Quot.sound` (L13's target), and the concrete runs depend on none. The headline results:

> **L14 for one product signature.** The cross-sort map of step R1 is well-scoped and **not compatible** (`x4`). Every map a round of a typed program reports is compatible (`searchAt_compatible`). Every compatible well-scoped map has one coherent model that satisfies it and gives every sorted ID a term of its sort (`smodel_spec`). So every reported answer of a typed program whose reported maps are well-scoped has an instance (`searchAt_has_instance_sorted`), including answers whose holes have a product sort. Well-scopedness (W3) of maps with product-sorted variables is not yet proved in general; it is checked on the runs (§2.5).
>
> **L17 for joint answers.** For every exhaustive run, `(x =:= succ y) &> (x, y)` covers `(a, b)` iff `a = b + 1`, `(x =:= succ y) &> (x, z)` covers it iff `a` is positive, and `(x =:= y) &> (x, y)` covers it iff `a = b`. `(1, 7)` separates the first two (`separates`).

## 1. Status

### Acceptance criteria

| Criterion | Status |
| --- | --- |
| `lake build --wfail`, `lake test`, `check-forbidden`, `check-classical`, `check-compat`, `test-checks` pass | Met |
| Z1–Z18 proved | Met |
| Axioms pinned, at most `propext` and `Quot.sound` | Met; `lake test` R9: 3,339 declarations, 0 need `Classical.choice` |
| New modules in `scripts/check-classical.sh` | Met: the six new modules, and step R1's `SortCounterexample` and `OpenAnswer`, which were missing |
| `doc/TRACE.md` §17 | Met |
| This report | This file |

Changes outside the new modules: six import lines in `KicsLean.lean`, eight entries in `scripts/check-classical.sh`, one row in `doc/CHECKS.md`, `doc/TRACE.md` §17, and this report with its brief. No existing theorem or definition changed.

### Theorems and pinned axioms

`∅` means no axioms; `p` means `propext`; `pQ` means `propext` and `Quot.sound`.

| Id | Theorem | Axioms |
| --- | --- | --- |
| Z1 | `Srt`, `Srt.ctors`, `Srt.field`, `Srt.field_ctors` (field sorts are position-determined), `hasSort`, `Srt.witness`, `hasSort_witness` | p |
| Z2 | `SortCtx`, `Site`, `sortOf`, `CtorOK`, `AliasOK`, `Compatible`; `compatibleB_iff` (checker sound and complete) | pQ |
| Z3 | `SortCounterexample.x4`: `D = [(i, alias j)]` is well-scoped and not compatible with `[i ↦ N, j ↦ N × N]` | pQ |
| Z4 | `z4_sameSort`, `z4_independent`, `z4_shared` (compatible); `z4_shared_wrong` (the pair aliased to the number is not) | pQ |
| Z5 | `sortOf_canonF`, `sortOf_canon`; `isBranch_canon`, `ctorOK_canon`, `aliasOK_canon` | pQ |
| Z6 | `addAliasF_compatible` (merging included, at every fuel), `addBind_compatible`, `addBinds_compatible` | pQ |
| Z7 | `branchMaps_compatible`, `checkConstraint_compatible`, `children_compatible` | pQ |
| Z8 | `z8`: aliasing the first fields of `(x₀, 0)` and `(x₁, succ _)` succeeds, aliasing the pairs fails; `z8_agree`: with agreeing second fields the merge succeeds and stays compatible | ∅ |
| Z9 | `smodel`, `smodel_spec` (coherent, satisfies the map, sorted); `smodel_canon` (one term per canonical class) | pQ |
| Z10 | `IVal`, `IVal.encode`, `IVal.decode`, `hasSort_encode`, `decode_encode`, `encode_decode`, `decode_spec`, `decode_none`; `RVal`, `IVal.toR_toI`, `RVal.toI_toR` | pQ |
| Z11 | `SortedTerm`; instances for `N.L`, `Bool.L`, `Pair.L α β` | |
| Z12 | `sorted_has_instance` | pQ |
| Z13 | `searchAt_compatible`, `searchAt_has_instance_sorted` | pQ |
| Z14 | `freePair_run`, `freePair_untyped_fails`, `freePair_sorted`, `freePair_instances`; `nested_run`, `nested_maps`, `nested_instances`, `nested_value`; `z14c_typed`, `z14c_probe`, `z14c_no_instance` | ∅ for runs; pQ |
| Z15 | `ScopedComplete`; `Pair.L.probe_agree`, `children_wellScoped`, `simulate`, `model_instance`, `probe_approx`; instances `Agrees`, `Completes`, `LawfulProbe` for tuples | pQ; `probe_approx` p |
| Z16 | `pairSucc_covers_iff`, `pairSucc_sound`, `pairSucc_answer` | pQ |
| Z17 | `pairFresh_covers_iff`, `pairFresh_sound`, `pairFresh_answer`, `separates` | pQ |
| Z18 | `pairDiag_covers_iff`, `pairDiag_sound`, `pairDiag_answer` | pQ |
| | `runs`: each query exhausts at round 1 with one answer, 2 nodes | ∅ |

## 2. Design findings

**2.1 D28 works as designed, and the proofs were short.** A proof-level context, an untyped runtime map and a compatibility predicate were enough. Preservation through every map operation, merging included, took about 170 lines. The reason is finding 2.2.

**2.2 Position-determined field sorts make the sort of an ID independent of the map.** In this signature the sort of field `t` does not depend on which constructor was chosen (`Srt.field`, law `field_ctors`). So `sortOf Γ (arg t i)` is computed from `sortOf Γ i` alone. Then:
- canonicalisation keeps the sort by a ten-line induction that uses only the alias entries (`sortOf_canonF`);
- preservation proofs never ask how the map grew;
- the merge case recurses on argument holes whose field sorts agree by construction.

**This breaks for sums.** For `Either a b`, field 0 has sort `a` under `left` and `b` under `right`. Then `sortOf (arg t i)` must read the decision of `i`, which lives at `canon i`, and the canonicalisation lemma becomes a statement about the map. It would need idempotence of `canon`, and preservation would have to show that adding a decision at an undecided `c` does not change the sort of any in-scope ID (true, since nothing is in scope below `c`). I estimate that as a few hundred more lines, not a redesign. A cheaper alternative keeps field sorts position-determined: number child positions disjointly across constructors (`left` uses field 0, `right` field 1), at the cost of a child-numbering law in D30. **Recommendation:** record both options and evaluate them in E1 before D28 commits to either.

**2.3 `DecisionMap.model` fails at one free pair, with no alias.** `p := free` at `N × N` reports the open hole `p`. The untyped model gives `p` the term `app 0 []`, which is no pair, so the answer has no instance under it (`freePair_untyped_fails`, computed by the kernel). The sorted model gives `(0, 0)`. This is smaller than REVIEW-24-36's counterexample: it needs no alias, only a variable of product sort. So a type with product-sorted holes gets no instance proof of `Completes.has_instance` through the untyped model. That field only asks for *some* valuation, and a lone free pair has one, `(0, 0)`. Once goodness admits the alias term of Z14c, though, there is no instance at all (`z14c_no_instance`).

**2.4 Compatibility is not needed for coherence or satisfaction.** `smodel` is coherent and satisfies every well-scoped map (`smodel_coherent_sat` takes no compatibility hypothesis). Compatibility is used for exactly one thing, sortedness: an undecided class gets the witness of the sort of its canonical ID, and that is the sort of every member only if aliases join one sort.

**2.5 W3 is still per type.** `searchAt_has_instance_sorted` takes "every reported map is well-scoped" as a hypothesis. Well-scopedness is a scoping property, separate from sorts. Where a `Completes` instance exists, `searchAt_wellScoped` supplies it. For programs with product-sorted variables, Z14 checks it on the run (`nested_maps`). A `SortedTerm` field for W3, or a merged class with `ScopedComplete`, would remove the hypothesis. Recommendation for E1: merge `SortedTerm` and `ScopedComplete` into one per-type interface carrying `Γ`, with the invariant `WellScoped ∧ Compatible Γ` preserved by children, so that W3 for product-level holes is proved once. That W3 is the open obligation of this step. Both are per-construct facts of the kind E1 wants to compose.

**2.6 Tuples reach coverage through the existing classes (Y8).** `Completes (Pair.L α β)` is given for products whose pair level has no holes. Its `has_instance` uses `DecisionMap.model` through the components, and it is sound for `N.L` and `Bool.L` components only because constructor 0 of both is nullary. This is the coincidence REVIEW-24-36 §2 warns of, so the instance is labelled in its module docstring. The three joint-answer theorems use it, and none of them has a product-sorted variable. **Recommendation:** when C1 or E1 needs coverage with product-sorted variables, add an invariant to a successor of `Completes`, namely `Inv : α → DecisionMap → Prop`, preserved by children and assumed by `has_instance`. For sorted types, `Inv t D` is `Compatible Γ D`. `Completes` itself stays as it is while the generator connects to it.

**2.7 Q17: keep the raw map, put sorts in the proofs, and use indexed values for references.** Both representations of sorted ground values were built for this signature (Z10).

| | Indexed `IVal s` | Raw image `{g // hasSort s g}` |
| --- | --- | --- |
| Definition | 6 lines; ill-sorted values cannot be written | `GTerm` plus `hasSort`, 8 lines |
| Decoding | `IVal.decode` needs proofs of closure, successful decoding on the image, and the two round trips: 60 lines | Nothing to decode; membership is a Boolean, checked by the kernel on concrete terms |
| Sharing with the runtime | Must be encoded; one encoding per sort, proved injective on the image | Is the runtime's `GTerm`, so `σ`, `Coherent`, `Sat` and `model` apply unchanged |
| Proofs in this step | Used only for the comparison | Used by `smodel_spec` and the instance theorems, unchanged from steps 2c–3i except for `hasSort` |
| Run time | Typed values carry the index in their type and nothing at run time; encoding is linear | No conversion |

The two are equivalent (`IVal.toR_toI`, `RVal.toI_toR`). **Recommendation for D30:** keep the runtime map and valuations raw, with sort predicates in the proofs, as this step did. Use the indexed family where a type must exclude ill-sorted values locally: a reference type for transport, a source variable, a typed answer shown to a user. The decoding laws above are the price, paid once per signature. Lifted terms of the runtime are already indexed by Lean type (`Pair.L α β`), so the runtime needs no change for products. Q17 can be marked answered for first-order products and left open for sums (2.2).

**2.8 Agreement with the design and the brief.** A design review by Fable (16 December) found the choices sound, asked for the wording of the headline, 2.3 and 2.8 to be made exact, and suggested the sharpenings in 2.2, 2.5 and 5.2, all applied.
- **D28:** the context marks branch sites (`Site.branch`), and an untracked ID admits no entry. That is stricter than "marks choice IDs" and costs nothing: every program choice in the runtime has arities 0.
- **ADOPTION R2, item 3, asked to "carry compatibility through the local theorem and search induction":** done for S3, for runs whose reported maps are well-scoped (2.5). C1 and E do not use `has_instance` and are unchanged.
- **L17 is met in the form ARCHITECTURE §5 asks:** one valuation per answer (`Covers`), with the hidden variable `y` quantified once per answer. Z17 shows that a per-coordinate reading would wrongly identify Z16 and Z17.
- I found no disagreement between the design and the brief.

## 3. Choices made

- **The signature** is `nat | bool | prod a b`. Constructor numbering follows `N.L`, `Bool.L` and `Pair.L`, so `hasSort` agrees with the existing decoders (`N.L.decode_of_hasSort`, `Pair.L.decode_sorted`).
- **Typed terms** (`SortedTerm.Typed`) are a separate predicate from `Good`. Typing is about sorts, `Good` about scopes, and the two compose without either changing.
- **The product queries are reference-level programs** over `KicsLean.Pair.L N.L N.L` (Y7). The supply is ignored and the IDs are fixed (`x = [0]`, `y = [1]`, `z = [3]`, the guard `[2]`). `pairSucc_eq` and its siblings show that each program is the surface's `ensure (x =:= …) (…)` at every fuel.
- **The concrete runs** use `Refining.search 1`. Every query exhausts at its first round with 2 nodes, because `=:=` binds and never narrows (D10).
- **No absence law.** Coverage needs none. The law that values survive refinement belongs to step E1 (agreed with the S2/E1 thread).

## 4. Proof cost

Approximate lines, statements included.

| Part | Lines |
| --- | --- |
| Signature, `hasSort`, witness, checker (Z1, Z2) | 200 |
| `sortOf_canon` and transfers (Z5) | 70 |
| Preservation (Z6, Z7) | 170 |
| Counterexample and controls (Z3, Z4, Z8) | 90 |
| `smodel` and `smodel_spec` (Z9) | 200 |
| `IVal` against the raw image (Z10) | 110 |
| `SortedTerm` with three instances, Z12, Z13 (Z11–Z13) | 430 |
| Z14 runs | 150 |
| Tuples: `ScopedComplete`, the per-node lemmas for pairs, three instances (Z15) | 420 |
| Three queries with coverage (Z16–Z18) | 260 |

The per-node lemmas for pairs (Z15) are near-copies of those for `N.L`, about 80 lines each for `simulate` and `children_wellScoped`. A generator emitting them for each data type would duplicate them per type. **Recommendation for E1:** prove them once over a generic constructor-and-fields presentation of lifted types.

## 5. Recommendations for C1 and E1

1. **C1** can rely on L14 for this signature. A constraint solver's model relation should be stated against `Sorted Γ σ` valuations, and its checker laws should preserve `Compatible`. Projection of `x = succ y` over naturals (ADOPTION C1) is the same shape as Z16.
2. **E1:** merge `SortedTerm` and `ScopedComplete` (2.5), and give `Completes` a successor with a state invariant (2.6). Both should be in place before the generator connects `Prod`. `Typed Γ (P n Supply.root)` is stated per fuel `n`, so the generator will need one `Γ` per program, or a monotone family.
3. **Sums** need constructor-dependent field sorts (2.2), before any type such as `Option` or `Either` is connected.
4. **Connecting `Prod` to the generator** needs a transport from the generated pair type to `Pair.L` (D30). By 2.7, the reference may stay `Pair.L` over `GTerm`-valued meaning, with no universal term type.
