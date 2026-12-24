# CA8 — Can a compiled search client use a proof about the occurrences it returns?

24 December 2026 UTC · Task for Claude Code · [Streams](STREAMS.md) · [CA7 and CU0 review](REVIEW-CA7-CU0.md)

**Tim authorises a bounded experiment on the current pin.** Run generated `upTo` on a numeral and fuel supplied independently at runtime. Establish the meaning of the exact answer list in the compatible core. Then measure what a separate client gains by importing an erased theorem using univalence. Recommend the simplest interface supported by the evidence.

## Ownership and starting point

Claude Code owns the implementation and controls under `agda/`, the report `doc/reports/REPORT-CA8.md` and trace `doc/trace/CA8.md`. Use a separate branch and worktree. Start from current main including [CA7](https://github.com/trbarbour/cleap/pull/425). Record the base, CA7 revision, tested code SHA, exact commands, versions and CI run in the handoff.

Read the [CA7 report](reports/REPORT-CA7.md) §6, [CU0](reports/REPORT-CU0.md), [the review](REVIEW-CA7-CU0.md#4-a-more-discriminating-ca8), [CA4B](reports/REPORT-CA4B.md) and [the architecture principles](ARCHITECTURE.md). This brief revises CA7's proposed test. Keep Agda 2.8.0.2, cubical 0.9 and GHC 9.12.4 under [the existing pin](../agda/toolchain.nix). Keep the Lean build, public contract and shared CI routing unchanged. No new CU1 exercise, general compiler, production adoption or upstream contact is assigned.

## 1. State the contract before choosing the packaging

For each input `n`, construct the closed source expression for `upTo n` and the observed tree of the **generated** operation at that same input and supply. Use one bounded search result for the list, status and evidence. Expose the actual status and list to the driver. Do not replace the requested fuel with a sufficient bound or rerun to exhaustion to obtain a proof.

For each possible value `v`, write S for its source derivations, D for its derivations in that tree and M for its occurrences in the returned list. Membership must distinguish positions of equal values. Use the per-value correspondences of [Link.Statement](../agda/src/Link/Statement.agda) and [Kics.Runtime](../agda/src/Kics/Runtime.agda).

| Evidence | Required statement | When available |
| --- | --- | --- |
| Translation | S ≅ D with inverse laws | Every input with its translation witness, independently of fuel |
| Soundness | M → D and hence M → S | Every run, including a cut |
| Exactness | M ≅ D via `exact` | Given exhaustion of this run |
| Client conclusion | M ≅ S and an enumeration of S indexed by occurrences of `v` | Exhausted branch, by composing exactness with inverse translation |

Use `sound`, `exact` and the `some`/`every` distinction in `run` as guides. Tie the evidence to the actual result by indexing or checked equations. Preserve translation on a cut. Withhold the general exactness field there. A cut alone neither establishes absence nor proves that any particular fibre is incomplete.

**Variable input.** Generalise `upToTwoᵗ` in [Translated](../agda/src/Translated.agda) using its numeral witness and `upToᵗ`. Connect the resulting family to [closed-correct](../agda/src/Link/Correct.agda). An alternative based on `open-correct` must discharge the environment, supply, nonempty demand and observer obligations. Show how the theorem specialises to the very call the client executes. Keep the scope at this family of witnessed programs. The parser, reflection of source intent and correctness of the generator for arbitrary declarations are separate questions.

## 2. Compare three routes on the same operation

1. **Plain client.** Compile the compatible operation and run it without importing the translation proof. Independently check the full explicit argument of §1 in a safe compatible development. Include a core consumer that uses the inverse laws.
2. **Proof apart.** In a full Cubical module import the same definitions, turn the chosen translation into a path by univalence and prove the dependent comparison below. Keep that module out of the executable import graph.
3. **Erased interface.** In `--erased-cubical --erasure` import the runtime operation and erased evidence through one interface, following CA7. Compile a separate client module that discharges a further obligation using the imported theorem. Keep runtime maps explicit. Mark the proof fields erased. Verify what is actually emitted.

**Dependent comparison.** For an exhausted run let `k` count the positions holding `v`. Exhibit an enumeration `Fin k ≅ M` or an equivalent checked indexing by those positions. Compose with exactness to enumerate D. Obtain an enumeration of S both explicitly and by transporting the D enumeration along the path from D to S. For arbitrary inputs, exhaustion evidence, value and position, prove that looking up the transported enumeration returns the source occurrence selected by the explicit composite. State the position convention once. Reconcile any dependent indices by a checked equality.

The erased client must use the imported agreement, for example to recover the original position by applying the explicit inverse to a transported entry. A proof about the cardinality alone would also accept a permutation. Record what uses univalence and what follows already from explicit maps. Compare any work saved with the cost of the observation equation. An erased obligation is evidence at checking time. It supplies no independently replayable runtime certificate.

## 3. Acceptance tests

Use a handwritten oracle independent of the generator and the proof. Feed each executable the same inputs after compilation. Compare status and bags with multiplicity separately. Keep position-sensitive laws relative to the actual returned list. The examples below show the current traversal order without imposing it on the public bag contract.

| Input | Fuel | Expected status | Answers |
| --- | --- | --- | --- |
| `upTo 0` | 0 | exhausted | 0 |
| `upTo 1` | 0 | cut | empty |
| `upTo 1` | 1 | exhausted | 1, 0 |
| `upTo 2` | 0 | cut | empty |
| `upTo 2` | 1 | cut | 2 |
| `upTo 2` | 2 | exhausted | 2, 1, 0 |
| `upTo 5` | 5 | exhausted | 5, 4, 3, 2, 1, 0 |

Also exercise a value absent from an exhausted list and a supplied budget above the needed bound. Include the following discriminating controls.

* **Multiplicity.** Reuse [Coverage](../agda/src/Coverage.agda)’s `twoWayPair` (two occurrences of the pair of zeros), or witness `0 ⁇ 0` directly. With sufficient fuel require two distinct positions and two source occurrences of the same value. Show that swapping those positions preserves the count and breaks the specified correspondence to occurrences. Include a checked failing equation or refutation with a passing original.
* **Missing evidence.** Pair an accepted exhausted consumer with a refusal that tries to obtain general exactness from a cut or without an exhaustion witness. Keep a successful soundness use on the nonempty cut. Remove or misattach the imported agreement and show that the dependent client fails at its own obligation while the plain operation still runs.
* **Recursive collision.** In an isolated copy change the generator's supply handling so two successive choices in generated `upTo 2` share an identity. Show the collision in the generated term or trace. The outer right decision forces the inner right. At fuel 2 predict exhaustion with 2 and 0, losing 1. Require the plain mutant to compile and exhibit that loss. Keep the source fixed, exhibit a source derivation of 1 and refute its membership in the mutant’s list and isolate the failed translation witness. Check the intended diagnostic with an accepted twin. An earlier unrelated registry failure is insufficient.
* **Existing mutation.** Retain the sibling-argument fault in `liftArgs`, replay check, [SharedSupply](../agda/test/refused/SharedSupply.agda) and `Reuse` controls. On a unary call the changed recursive call in `liftArgs` sees an empty argument list. That fault cannot stand in for the recursive collision.

## 4. Foundational safeguards

The compatible argument is the primary mathematical evidence. The Cubical comparison tests an interface under known limitations. Keep their verdicts separate even when all tests pass.

* Check the core theorem independently from a clean copy without the full or erased proof modules available. Record the resolved transitive imports, module and library options, and any use of erasure. Enforce that the core needs only the existing safe compatible fragment, with no dependence on Cubical primitives, Cubical proof imports or new erasure assumptions. Demonstrate that a forbidden indirect dependency is caught. Keep the independent source-meaning check.
* Use `--safe` and warnings as errors throughout the verified development. No postulates, holes, assumed univalence, unchecked termination, added rewrite axioms or replacement implementations. Confine external I/O to the driver. Record separately what is trusted about parsing, Agda, MAlonzo, GHC and the test harness. Keep CA7's primitive-name check as a supplementary control. Text search alone cannot check dependency closure.
* In the trace distinguish [#9032](https://github.com/agda/agda/issues/9032) and [#9031](https://github.com/agda/agda/issues/9031) on logical consistency, [#6990](https://github.com/agda/agda/issues/6990) on erasure and execution, and the [#8974](https://github.com/agda/agda/issues/8974) regression. For each record affected evidence, version, mode, source and whether reproduced or only reported. Do not infer soundness from a passing example or assume a defect was used in a particular proof.
* Before any future strengthening of assurance or pin recommendation, test the upstream reproducers in isolation on each candidate compiler/library pair, check why corrected cases are refused and compare actual execution for #6990. Rerun the full positive and negative suites. Keep reproducer code outside the trusted development. Never require acceptance of a contradiction for green CI. This future assessment need not delay CA8.
* If a route gives an incorrect runtime answer or the core cannot be isolated, preserve a minimal reproducer, identify the failed guarantee and withhold the affected claim. Continue the independent comparisons where possible. An expensive or unavailable erased interface is a useful finding.

## 5. Evidence and decision

Extend [agda/scripts/check.sh](../agda/scripts/check.sh) for reproducible pinned checks from a clean checkout. Keep all test inputs under `agda/`, mode-specific clients apart from bulk flag substitution and all prior positive, refusal, mutation and output checks intact. Require failure for the intended reason. Do not hide a regression by changing an expected result.

For each route record clean checking, code generation and linking time where separable, peak memory, emitted module names and Haskell bytes, executable size and runtime on identical workloads. Distinguish proof checking from executable build cost. Report machine, flags, cache conditions, repeat counts and variation. Label unavailable figures. Inspect whether proof-only imports pull in compatible generator or meaning modules, even when the full module emits no code.

Return a route-by-route verdict with the theorem names, import graph, commands, fixtures, failures and remaining trust assumptions. Recommend the erased interface only if a concrete client obligation justifies its additional cost. Otherwise retain the separate proof route and explain what clients lose. State what this changes for CA9. Bring any pin, foundation, production or upstream decision back to Tim.
