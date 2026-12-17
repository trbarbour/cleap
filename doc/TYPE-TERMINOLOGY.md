# CLeaP type terminology and renaming plan

**Proposed change.** Use *type* for the classification of a logical variable, *type code* for its explicit representation and *universe* for Lean’s `Sort u`. This document specifies a future rename. It leaves the implementation and the decisions in [DESIGN.md](DESIGN.md) unchanged.

**Status (17 December):** applied (TRACE §43). Module paths were kept; historical reports and reviews keep the old names.

## Why this matters

Consider two logical variables, `x : Nat` and `y : Bool`. They have different types. The types themselves inhabit the same Lean universe, `Type` (also written `Sort 1`). Saying that the variables have “different sorts” invites the reader to compare universes.

In many-sorted logic a *sort* specifies the domain over which a variable ranges. Here it corresponds to a CLeaP type. Keep the established terms *many-sorted logic* and *many-sorted unification* when discussing the literature. In a passage that needs the technical term, introduce it as “logical sort (the type of a logical variable)”. Use the following vocabulary elsewhere.

| What we are describing | Example for x | Example for y |
|---|---|---|
| CLeaP type | `Nat` | `Bool` |
| Type code in the reference signature, after renaming | `TypeCode.nat` | `TypeCode.bool` |
| Lean universe of the type | `Sort 1` | `Sort 1` |
| A value | `0` | `false` |
| Ground encoding of that value | `app 0 []` | `app 0 []` |

CLeaP is the language being described. Lean is also the language in which we describe it. In that description, `TypeCode.nat : TypeCode` is data that identifies a type. A ground term such as `app 0 []` encodes a value. The [decoders](../KicsLean/Meaning.lean) use the expected type to interpret it.

## Rename the declarations

The table uses names relative to `KicsLean`. Apply it to definitions, namespace blocks, projections, instance declarations, references and generated references. Links point to the modules before migration.

| Current name | Proposed name | Meaning |
|---|---|---|
| [`Srt`](../KicsLean/Sorts.lean) | `TypeCode` | A code in the reference signature. Keep `.nat`, `.bool` and `.prod` and move the namespace with the inductive. |
| `SortCtx` | `TypingCtx` | A typing context recording data sites and branch sites. Preserve the distinction between an absent site and a branch site. |
| `sortOf` | `typeCodeOf` | Look up an ID’s optional type code. The result is `Option TypeCode`, which explains the more specific name than `typeOf`. |
| `hasSort` | `matchesTypeCode` | Boolean check on a ground encoding against a code. Keep the argument order and the result type `Bool`. |
| [`Sorted`](../KicsLean/SortedModel.lean) | `WellTypedValuation` | Proposition about the assignments made by a valuation in a given context. |
| [`SortedTerm`](../KicsLean/SortedSearch.lean) | `TermTyping` | Class supplying a type code, typing predicates and laws for a family of terms. Keep the predicates `Typed` and `ValTyped`. |
| `SortedTerm.srt` | `TermTyping.typeCode` | Code associated with the term family. |

For example, the renamed valuation predicate should read as follows.

```lean
def WellTypedValuation (Γ : TypingCtx) (σ : Valuation) : Prop :=
  ∀ i c, typeCodeOf Γ i = some c → matchesTypeCode c (σ i) = true
```

Keep `AliasOK`, `CtorOK`, `DecisionOK`, `Compatible`, `Coherent` and `WellScoped`. Each names a distinct condition. Retain `IVal` and `RVal` and update their references to the renamed declarations.

Rename associated lemmas by what they establish. For example, use `typeCodeOf_arg` for `sortOf_arg`, `matchesTypeCode_witness` for `hasSort_witness` and `wellTypedValuation_repairV` for [`sorted_repairV`](../KicsLean/SortedAnswers.lean). Inspect each occurrence of `sorted` before editing. Some refer to terms, others to valuations, and ordinary sorting of collections is unrelated.

## Preserve the two typing obligations

Use this example when reviewing the migration. Give x the natural number code and y the Boolean code. Assign both IDs `app 0 []` and consider a raw map containing the alias x ↦ y.

* **D39 (N2) concerns the valuation.** Both encodings pass their respective type checks. The raw alias test also succeeds because it compares the encodings. The public answer relation still requires coherence and a well-typed valuation in the context fixed by the query. Preserve the separately named raw relation and the hypotheses of the conservation result.
* **D28 concerns the map.** `AliasOK` requires a single type code common to both IDs. No such code exists here, so `Compatible` rejects the map. This example deliberately starts with an invalid map. It makes no claim that a typed program can produce one.

A concise way to state the result in future reviews is “A well-typed valuation can satisfy the raw alias test for two variables of different types. The map must independently preserve types.”

## Migration and acceptance

1. Inventory references on the implementation branch. Check for name collisions, quoted Lean names, generated syntax, audit lists, test expectations and downstream imports. Include the [unification proofs](../KicsLean/SortedUnify.lean) and [tests](../KicsLean/SortedTests.lean). Record any external users that need a migration window.
2. Rename declarations and their consumers together. Keep module paths stable for this change so existing imports continue to resolve. A declaration rename can still break source clients. If compatibility aliases are needed, document their users and removal point, and test namespace-qualified references and projections separately.
3. Carry the vocabulary into [ARCHITECTURE.md](ARCHITECTURE.md), L14, D28, D39 and current developer guidance. Update comments and diagnostics. Preserve historical reports, review quotations and identifiers such as N2. Leave Lean’s `Sort u`, universe levels and unrelated uses of “sort” alone.
4. Check the diff for changes to signatures beyond renaming, especially quantifiers, contexts, Boolean checks and proof hypotheses. Keep constructor numbering, ground encodings, search behaviour and the audit policy unchanged. No runtime type tags or changes to admissible aliases are needed.
5. Run the [CI checks](../.github/workflows/ci.yml), including the build with warnings as errors and `lake test`. Verify the zero/false example above and a positive control with two natural variables sharing the same code and value. Confirm the existing product counterexample still fails compatibility. Search for old names again and account for remaining hits in module paths, historical material and any documented compatibility layer.
