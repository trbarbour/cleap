# Cubical Agda after CA1 — independent design review

23 December 2026 · Codex · [Reviewed main at 1aa1637](https://github.com/trbarbour/cleap/tree/1aa1637b827e9a13388365c229e9a0976b0a0eeb) · [Principles](ARCHITECTURE.md) · [Milestones](STREAMS.md)

**Recommendation to Tim — approve CA2 on the safe cubical-compatible core with explicit `bind`.** Keep full Cubical Agda as a client of that core. Give CA2 one primary deliverable, an independent account of what a source program means. Reuse the handwritten runtime as the implementation to challenge. Leave generation of observers and declaration mappings to CA3. This recommendation commissions no work and changes no Lean guarantee.

The most useful result so far is a limit on what a translator can know. Two programs that require different answers can reach reflection as the same definition. The most promising HoTT experiment now lies in a different part of the system, where the proofs already contain information about **which occurrence** of a result was found.

## What the evidence establishes

I inspected the merged sources, generated declarations, expectations, check script and traces, and checked GitHub Actions. I did not rerun Nix locally. The additional examples below are proposed tests.

| Evidence | Conclusion | Limit |
| --- | --- | --- |
| [CA0 trace](trace/CA0.md), [#371 run](https://github.com/trbarbour/cleap/actions/runs/51383136647), [#372 run](https://github.com/trbarbour/cleap/actions/runs/51385224451) | Both suites passed for the workflow change. For Agda plus documentation, classification, scripts, Agda and `all green` passed and the Lean jobs skipped. This supplies CA0's requested live follow-up. | These two runs do not independently reproduce the injected faults or exercise every route. Retain the single classifier and separate integration decision. |
| [CA1 report](reports/REPORT-CA1.md), [trace](trace/CA1.md), [Agda log](https://github.com/trbarbour/cleap/actions/runs/51385224451/job/158765309405) | Agda 2.8.0.2 accepted nine files and refused 17 as expected. Compatible and erased routes compiled and matched expectations. Full Cubical checked and normalised the examples, then gave the expected compiler refusal. | This is a result for the pinned toolchain. The executable comparison excludes the full Cubical modules. It does not run univalent transport in the binary. |
| [Examples](../agda/src/Kics/Examples.agda), [generated declarations](../agda/expected/generated.txt), [tests](../agda/src/Kics/Tests.agda) | All six contract rows have generated examples using the documented spellings. The two ignored arguments test demand at the answer level. | Handwritten observers, name mappings and search remain in the path. No general source correspondence follows. Semantic sharing alone says nothing about allocation or repeated host work. |

Keep erased mode as a comparison while it is cheap. Reconsider the split if a pinned backend executes the actual transported client, or if a required executable witness cannot be obtained in the compatible core. The driver and compiler remain outside the checked proof. Keep the executable checks self-contained under `agda/`. If a second host starts reading a shared fixture, change routing and its tests in the same PR (L20, L26).

## 1. Specify the language that reflection can see

[Sharing](../agda/src/Kics/Sharing.agda) proves the collision for ordinary `let` and demonstrates the wrong bag when copies are accepted. No function of that reflected input can recover both intentions. Adopt `bind` and named application as explicit sharing boundaries. Define fresh evaluations by separate occurrences in the accepted source syntax. State this contract at the user-facing declaration, including the fact that ordinary Agda `let` and beta reduction cannot promise source sharing. Revisit a pre-elaboration front end only if retaining ordinary binding syntax becomes a requirement.

Treat [Lift](../agda/src/Kics/Lift.agda)'s `noCopies` as a diagnostic. In particular, `accept-copies` disables the check for **every clause of a declaration**. Adding an unrelated lost binding later would inherit that permission. Prefer a local fresh-occurrence marker or an explicit source term for ambiguous cases. Until then, show all waived sites in the review output and keep a mixed intentional/accidental copy fixture.

### A possible missed copy worth testing first

Try this with `refuse-copies` and inspect the reflected clause before lifting.

```agda
probe : Nat
probe =
  let x = upTo (bind y ⇐ 0 inn suc y)
  in x + (bind z ⇐ 0 inn (x + z))
```

With source sharing, `upTo 1` is chosen once and the bag is 0, 2. Two independent calls give 0, 1, 1, 2. If both inner lambdas survive, the two copies of the argument bind their own `y` at different ambient depths. In `levels`, the local variable at index zero becomes level 0 in the first copy and 1 under `z`. Then `sameTerm` can miss the repeated `upTo` even though the argument is closed. This prediction concerns the reflected shape and still needs a run. Test the two reflected terms directly as well. Compare locally bound variables relative to each candidate and free variables by their enclosing binding identity. Retain the existing free-variable-under-a-binder test.

Even a perfect comparison cannot recover erased intent. For L15, record the accepted source term and the link to the declaration. State exactly where a user's assertion enters that link.

## 2. Give CA2 a small, independent target

Define typed source expressions and a demand judgement over bindings. A demanded binding must preserve its decisions across uses. An unused binding must contribute neither failure nor branching. Count successful choices actually demanded, excluding administrative evaluation order and unused decisions. Keep the source rules independent of `Tree`, supply paths, reflection and search. The host bodies of `_⁇_` and `failure` in [Source](../agda/src/Kics/Source.agda) are placeholders.

Derive the [six contract rows](TASK-CA1.md) on the source side. Add three discriminating cases.

| Case | Required result | Fault exposed |
| --- | --- | --- |
| `bind x ⇐ failure inn 1` | 1 once | Strict binding |
| `pair coin coin` | All four pairs, once each | Accidental sharing, invisible in either projection |
| `bind x ⇐ (0 ⁇ 0) inn pair x x` | (0,0) twice | Deduplication gives one, freshening each use gives four |

**Refine “disjoint identities” before proving it.** Require distinct identities for independent choices that can be demanded together and stable identity for a reused choice. In [generated `upToᴸ`](../agda/expected/generated.txt), pushing an argument choice passes the same supply `s` to both continuations. They are mutually exclusive under a consistent decision. Global uniqueness across the entire tree would reject this design without protecting an additional observation (L24). State the premise that incoming argument choices are separate from the fresh supply. Prove sibling supply separation in CA2, then prove that translation maintains the premise in CA4. Test a collision between a caller's choice and one allocated in its callee.

**Keep fuel precise.** [Runtime](../agda/src/Kics/Runtime.agda) charges undecided choices along a path. This bounds neither construction of the tree nor total work. For finite trees, structural height counting all choice nodes gives a simple sufficient bound for exhaustion, even when repeat visits are free. Preserve the partial-success test and the empty cut. An empty exhaustive result refutes tree derivations. To refute source solutions one also needs the direction taking every source success to a tree success.

## 3. Preserve the difference between a bag and membership

In [Base](../agda/src/Kics/Base.agda), `v ∈ vs` is a sum over positions. In Runtime, `sound` and exhausted `complete` map between these witnesses and derivations. **Two maps do not establish that they are inverses.** A result containing just one zero for `0 ⁇ 0` could satisfy both signatures. Send the one occurrence to the left derivation and both derivations back to the same occurrence. This is a counterexample to the strength of the interface, not a failure observed in `search`.

Keep `Verdict` for membership and absence. For the bag contract on naturals and pairs, prove that on exhaustion the two maps round-trip, or give an equivalent count proof. Start with the split and injections for list append. Require a test that rejects the collapsed-zero implementation. For partial results, an injection of reported occurrences into derivations rules out invented duplicates. Keep exact traversal order in implementation tests only where useful. The [compiled comparison](../agda/scripts/check.sh) already ignores order.

CA4 needs a second correspondence between source and tree derivations at the promised observation level. A membership theorem suffices for ordinary queries. A bag theorem needs a multiplicity argument after removing administrative distinctions. Neither requires equality of search schedules (L18, L24).

## 4. What deserves a Cubical experiment

[Selection](../agda/src/Univalence/Selection.agda) transports an operation and its laws together. The swap succeeds because the designated tags move too. A client that assigns a fixed external meaning to `#0` needs an independent law fixing that meaning. Closed selection computes, open selection needs the transported law, and the direct implementation reduces on variables. The one-line transport is real evidence of reuse. A net saving across clients remains unmeasured.

For CA5 I would run two comparisons.

1. **Observations.** Use the occurrence correspondence above. Prove an explicit equivalence first. For each value, propositional truncation of its derivations expresses membership. Summing those memberships over values gives distinct answers for set-valued data. Truncating the total space expresses mere existence. Keep executable witnesses outside truncation. The existing `not-equivalent` example should survive at the derivation level and disappear at membership. Set truncation alone leaves two discrete derivations distinct.
2. **Representation change.** Compare a decision environment represented by a function on a finite set of IDs with a complete vector of optional decisions on the same IDs. Fix lookup and update semantics independently. Transport a dependent client such as lookup-after-update with its preservation laws. Compare with a direct proof against the same interface. Include a permuted-index negative control. Raw association lists with shadowed entries admit many encodings of one lookup function. Use a relation there unless a canonical representation or quotient independently earns its cost.

Record the work to establish the equivalence, align transported operations with independently implemented ones, prove client laws and adapt a second client. Compare reduction on open and closed terms, checking time and executable availability. If the client needs only lookup agreement, include that weaker baseline. Univalence earns a place where it removes repeated proof obligations after these costs. The occurrence equivalence itself can be established without univalence.

## Proposed sequence and transfer to Lean

- **CA2** — stop for review once the source examples, supply invariant and finite exhaustion argument can be assessed independently. Keep unknowns and narrowing out of this step.
- **CA3** — reuse the pilot generator. Generate mappings and observers and validate them against the independent contract. Deliberately map `twice` to `oneᴸ` in a caller of the same signature. Type checking can accept that pairing. The correspondence check must reject it.
- **CA4–CA6** — establish the two correspondence boundaries, run the comparisons above, then assess maintenance and execution costs. Keep these as proposals.
- **Lean** — replay the lost-binding example from [#321](https://github.com/trbarbour/cleap/pull/321) alongside an intentional fresh pair before adopting a duplicate-call diagnostic. Compare what each verdict lets clients conclude after a cut. Keep existing foundational and audit rules.

Starting afresh, I would choose explicit binding, an executable core and an independent source theory for this experiment. These choices expose mistakes even if the Cubical layer ultimately saves no proof effort. The strongest reason to continue is that CA1 has made the next correctness questions small enough to test.
