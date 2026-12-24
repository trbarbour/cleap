# Cubical Agda review after CA7 and CU0

24 December 2026 UTC · Independent review following [#423](https://github.com/trbarbour/cleap/pull/423) · [Yoneda and observable behaviour](NOTE-YONEDA.md)

**Proceed to CA8 as an experiment on the current pin. Keep the primary correctness argument in the compatible core.** CA7 establishes a useful interface even with today's compiler. The reported inconsistencies preclude relying on the Cubical layer alone for production assurance. Treat CU1's main question as answered by CA7 and CU0 together. Defer a generator, evaluator and general backend. Leave Lean and the public contract unchanged.

I reviewed [#425](https://github.com/trbarbour/cleap/pull/425) at [13124f16](https://github.com/trbarbour/cleap/tree/13124f167cc97ac5a6ad134d20bf3634300865f0/agda), including its [report](https://github.com/trbarbour/cleap/blob/13124f167cc97ac5a6ad134d20bf3634300865f0/doc/reports/REPORT-CA7.md) and [trace](https://github.com/trbarbour/cleap/blob/13124f167cc97ac5a6ad134d20bf3634300865f0/doc/trace/CA7.md). The added and removed lines were unchanged at the refresh to `d2675145`. I also reviewed [CU0](reports/REPORT-CU0.md), its [trace](trace/CU0.md) and [#429's representation guidance](NOTE-REPRESENTATION.md). This is a source and evidence review. I inspected the [successful Agda job at 13124f16](https://github.com/trbarbour/cleap/actions/runs/51507505903/job/159180754053), the compiler sources cited below and upstream issue reports. I did not rerun Nix, the manual 2.9 comparison or the inconsistency probes.

## 1. How much of the result can we trust?

Separate three questions when reporting this work.

| Question | Evidence | Decision |
| --- | --- | --- |
| Can the client call the map and use an erased theorem? | Type checking, negative controls, generated Haskell checks and actual I/O on the pin | Yes for this interface |
| Does the selected map preserve the branch? | Independent eliminators, `straight-keeps` and `crossed-breaks` in the compatible core | Yes for straight. Crossed is an intentional counterexample. |
| Does acceptance under Cubical `--safe` establish general logical consistency or correctness of erasure? | Reported empty-type inhabitants and a distinct erasure issue | No. Treat the extra theorem as experimental evidence. |

[Agda #9032](https://github.com/agda/agda/issues/9032) concerns instability under substitution. CU0 reports reproducing the empty inhabitant in full and erased modes on the pin and also in the newer no-Glue mode. [#9031](https://github.com/agda/agda/issues/9031) concerns mixed universe levels in Glue and was read, not reproduced here. At review the proposed fixes [#9034](https://github.com/agda/agda/pull/9034) and [#9033](https://github.com/agda/agda/pull/9033) were open. [#6990](https://github.com/agda/agda/issues/6990) raises a separate execution problem involving erasure. Track it independently of the two logical defects.

The grep for primitive names in `src` and `clients` is useful hygiene. It cannot exclude reliance through dependencies, aliases or reduction rules. Nor does finding a contradiction elsewhere identify an error in these particular branch proofs. Keep the core theorem independently checkable with no Cubical imports or new erasure assumptions. Check the actual dependency closure, including options, for the core used by CA8. Keep a plain executable control.

Before promoting an assurance claim, test the upstream reproducers in isolation against each candidate compiler and library pair. Record which modes accept them and why corrected versions refuse them. Include an execution comparison for #6990 and a regression check for [#8974](https://github.com/agda/agda/issues/8974). Rerun the original positive and negative suites. A fix for one example cannot certify a compiler. Do not enshrine acceptance of a contradiction as a required green test. No upgrade to 2.9 solely for no-Glue is justified by the evidence.

## 2. What CA7 actually delivered

The [implementation](https://github.com/trbarbour/cleap/tree/13124f167cc97ac5a6ad134d20bf3634300865f0/agda/src/Univalence) shares the executable maps with the proof. `Verified c` carries forward and backward maps and erased agreements with the path of **that** correspondence. Both straight and crossed inhabit it. The generic proofs use `uaβ` and its inverse counterpart. The specialised variable equalities by reflexivity are welcome, but the general theorem is the portable interface.

In [WithEvidence](https://github.com/trbarbour/cleap/blob/13124f167cc97ac5a6ad134d20bf3634300865f0/agda/clients/WithEvidence.agda), only the straight arm constructs `Converted ss`. Its `moves` proof uses imported transport agreement. Its `picks` proof uses the separate core law. The crossed arm maps the explicit conversion directly. The six input rows deliberately include correct predictions of wrong-branch behaviour. They do not assert that every runtime route preserves the branch. Nor does the driver exercise both inverse functions at runtime.

This is good experimental design. For a public API, name the distinction between agreement with a chosen transport and preservation of a specified observation. Offer a stronger interface requiring the latter wherever clients rely on it. The [generic branch test](NOTE-YONEDA.md#4-a-concrete-theorem-to-try-in-cleap) gives a cheap, core-only uniqueness proof.

The job confirmed both running clients, both full-entry refusals, the earlier generator mutation, 60 accepted files and 55 expected refusals. The Haskell checks sample the codes field, the straight map and absence of selected proof modules. They do not audit every generated declaration or the final binary. This demonstrates a separate client module built with its imports. Distribution as an independently versioned package remains untested.

Two qualifications to the report matter for CA8.

* Placing a proof in a full module can suppress emission of that module while leaving its compatible dependencies reachable. Measure the generated module list. The plain-client import anecdote in §6 needs the precise flags and import graph, since the stated compatible mode rejects a direct full import.
* The demonstrated maps live in the core. The experiment excludes runtime use of a full-module definition through this route. It does not require every possible executable helper to live in compatible mode. The erased client itself defines executable code.

## 3. CU0 and the compiler decision

Accept the recommendation to use explicit maps and verify native operations. The binary successor comparison is good evidence that repeatedly converting a growing value can dominate the work. Single process timings establish neither a portable ratio nor a lower bound on an optimising compiler. Compare a native operation by proving that converting after the source operation agrees with applying the native operation after conversion.

Tighten three claims in future summaries.

1. **Location of loss.** In [ToTreeless](https://github.com/agda/agda/blob/cccf42fa88eae25ccbe2623f489021d2075f6f73/src/full/Agda/Compiler/ToTreeless.hs#L525-L544), `Pi` becomes `TUnit`, `Sort` becomes `TSort`, and a definition application takes a different branch. Those two cases alone cannot locate the first loss of an arbitrary Glue family. The [pinned primitive implementation](https://github.com/agda/agda/blob/cccf42fa88eae25ccbe2623f489021d2075f6f73/src/full/Agda/Compiler/MAlonzo/Primitives.hs#L290-L292) plainly returns the payload for transport. That suffices to explain why merely bypassing the guard is inadequate. A future backend study should trace the actual lowered application.
2. **Evidence of failure.** `Wrong.agda` adds postulates. It illustrates the danger of giving a computational law to a path whose operational content has been discarded. Keep this separate from the safe-mode logical reproducers and #6990. The paper's conditional result for a smaller calculus is no warranty for MAlonzo.
3. **Necessary implementation.** Some representation of the action of a computationally relevant path must survive or be specialised away. A runtime representation of all types is only one possibility. Equally, an opaque postulate with no computational content cannot be executed just by building a more general backend. Distinguish an abstract parameter with a supplied implementation from an axiom.

**Close the overlap with CU1 by recording evidence.** CA7 already selects maps from input, checks branch laws, proves both open agreements and compiles the client. CU0 additionally exercises a forward/back round trip. If a durable CI check of the inverse is wanted, add a code-to-side input and verify the returned label independently on both encodings. A paired error can pass a round trip. Do not burden CA8 with another encoding exercise.

Commission CU2 or generation only when concrete clients repeat distinct obligations. Three shapes is a prompt to measure maintenance cost, not a theorem about break-even. Include conversion of the dependent second field along the first-field equality. Keep the upstream note unsent. If Tim chooses to engage, first ask for the supported erasure assumptions and the intended status of #6990, with the exact toolchain and reproducer. Defer a backend offer until there is a motivating executable client.

## 4. A more discriminating CA8

Use the proposed generated `upTo` with a runtime numeral and an independently variable fuel. Keep the same tree, observer and input in three routes. Compare the plain client, a separate full proof and a compiled erased-interface client.

**Split the proposed certificate in two.** For each value let S be the source derivations, D the observed target derivations and M the occurrences in the actual answer list. Use occurrence membership with positions, so duplicate values remain distinguishable.

| Evidence | Statement | When available |
| --- | --- | --- |
| Translation | S ≅ D | For a valid translation witness, independently of fuel |
| Search soundness | M → D | Every run |
| Search exactness | M ≅ D | Given exhaustion |
| Client conclusion | M ≅ S by composing exactness with the inverse translation | Exhausted run |

[Link.Correct](../agda/src/Link/Correct.agda) and [Kics.Runtime](../agda/src/Kics/Runtime.agda) already give the ingredients. On a cut, retain translation and soundness. Withhold the unconditional completeness guarantee from the cut interface. A cut is no proof that a particular fibre is incomplete. Check that trying to obtain the general exactness field without exhaustion fails. An erased proof is available during checking. A consumer needing an independently replayable certificate after execution needs a different data product.

**Connect variable input to the theorem.** [Translated](../agda/src/Translated.agda) supplies `upToᵗ` and a closed example `upToTwoᵗ`. Generalise the latter using the numeral witness for arbitrary input and apply `closed-correct` to the resulting closed expression family. Alternatively discharge the environment, clear and foreign region, demand and observation obligations of `open-correct`. The open demand theorem is not itself the closed observer statement. Never infer the family from several numeral tests.

**Use a real dependent client.** Derive an explicit enumeration of S from the exhausted list positions and compare it with transporting the same enumeration via univalence. Require an equation on what the enumerator returns at a position. Merely transporting the numerical cardinality can leave the enumeration permuted. Check the core result independently and report whether the erased version saves any work once the observation equation is included.

**Make the mutation observable.** The current [fault injection](../agda/scripts/check.sh) reuses the supply across sibling arguments in `liftArgs`. For a unary call the changed recursive call sees the empty argument list. It cannot demonstrate recursive supply reuse in `upTo`. Retain [SharedSupply](../agda/test/refused/SharedSupply.agda) as a separate control. For CA8 deliberately give two successive recursive choices the same identity. With sufficient fuel, `upTo 2` should then return 2 and 0 and lose 1. The outer right decision forces the inner right. Verify that the altered program still builds without evidence, and isolate the first failed translation obligation. An unrelated registry failure tells us nothing about this certificate.

Run zero, one and larger inputs, including `upTo 2` at fuel 0, 1 and 2. Predict empty cut, cut with 2, and exhausted with 2, 1, 0 for the current search. Compare bags and status independently. Add one duplicate-value example since every correct `upTo` value occurs only once. Measure clean checking, emitted modules and bytes, linking, peak memory and runtime separately. If importing the proof brings in most of the generator, keep the separate proof route unless the client uses an obligation worth that cost.

This is a recommendation for Tim's next assignment. It does not authorise upstream communication, change the production host or claim an end-to-end verified binary.
