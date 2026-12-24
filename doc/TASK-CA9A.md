# CA9A — When is the conversion forced by the interface?

24 December 2026 UTC · Assigned to Claude Code · [Parallel work and common checks](STREAMS.md#five-parallel-agda-assignments)

**Derive canonical comparisons and test what structured univalence adds.** Establish which observations uniquely determine the map, how a second implementation can use that fact, and where choices remain.

Own `agda/clients/CA9A/`, `agda/test/refused/CA9A/` and any standalone experiment in `agda/ca9a/`. Start from main with landed CA7. Read [the category note](NOTE-CATEGORY-THEORY.md), [Yoneda §4](NOTE-YONEDA.md#4-a-concrete-theorem-to-try-in-cleap), [CA7](reports/REPORT-CA7.md) and [CU0 §4](reports/REPORT-CU0.md). Use existing definitions by import. Work independently of CA8, the other CA9 tasks and CAF1.

## 1. A complete observation for a labelled choice

* Use [Interface.Choice](../agda/src/Interface/Choice.agda). State the observation law for any function from `Side` to `Code`, without assuming an inverse. For every result type and both branch values, selecting after conversion must give the original selection.
* Prove the law equivalent to pointwise agreement with `straightTo`. Instantiate the observation at `Code` with `c0` and `c1`. Prove reconstruction by cases and derive the converse from `straight-keeps`. Relate the result to `Keeps`.
* Derive the same comparison by the two labelled injections of a coproduct of units. State the naturality equation for postcomposing a selector with a result map and prove it for these selectors. Explain why the generic observation determines the selector. Do not assume a parametricity theorem from the type alone.
* Exercise the invertible crossed map. It commutes with mapping results and passes the equal-branch test, yet distinguishable labels refute preservation. Relate this to the two canonical Boolean and bit labels. Show why complement alone leaves the swap admissible.

## 2. A comparison that composes

Give two concrete product implementations, for example a record and a pair stored in reverse order with correctly named projections. Specify pairing for arbitrary contexts, both projection equations and pointwise uniqueness. Derive each comparison by pairing the source projections in the destination. Use uniqueness to prove identity, both round trips, commutation with a change of context, and direct versus composite agreement for three representations.

Check an independently written fast path by its projections. For identical field types, exhibit a swap that fails on unequal fields. Add an ignored Boolean cache and give two different maps with identical projections. State exactly which uniqueness claim was lost. Leave the full treatment of redundancy to CA9B.

## 3. Recursion as a universal property

Use Peano naturals and one canonical binary representation. Reuse the bijective digits of CU0 if convenient. Define zero and successor for each. Establish initiality for the chosen universe of ordinary algebras with a point and an endomap. Give iteration, both equations and pointwise uniqueness. A constructive transfer of initiality through a separately verified encoding is legitimate. Identify that dependency to avoid a circular derivation of the equivalence.

Obtain the unique zero- and successor-preserving comparisons and derive their inverse laws. Compare against a direct encoder and decoder. Use a second operation, such as addition characterised by recursion, to demonstrate reuse. Show what fails with a redundant spelling of zero. Distinguish initiality in sets from higher initiality.

## 4. Compare the proof routes

Keep the explicit maps and primary pointwise results independently checkable in safe compatible Agda. In a separate full Cubical module take at least the labelled choice through the Structure Identity Principle or prove its concrete structured identity comparison directly. State the carrier, structure, allowed morphisms and hypotheses on equality of law fields. Show how to move a dependent client and prove an observation equation against the explicit map.

Distinguish uniqueness of the underlying function, uniqueness of structured equivalences and contractibility of comparison data. Supply any required set or proposition proofs. If the library route fails, isolate the failed obligation and retain the working explicit argument. Do not infer uniqueness of paths from a bijection of carriers.

## Evidence and decision

Follow the [common checks and handoff](STREAMS.md#five-parallel-agda-assignments) in a separate PR. Write `doc/reports/REPORT-CA9A.md` and `doc/trace/CA9A.md`. Link every verdict to a definition, proof, executable result or precise obstruction. Distinguish formal results from examples and proposed generalisations.

For each example list the structure supplied by hand, derived maps, laws discharged by uniqueness and what computes by reflexivity. Measure the extra setup and work for the second client. Recommend a local reusable principle or keep separate proofs. No global inference mechanism or changes to CA7 are assigned.
