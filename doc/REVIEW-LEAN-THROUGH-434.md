# Lean review through #434 — what a generated query proves

24 December 2026 · [Main at 954e17a](https://github.com/trbarbour/cleap/tree/954e17abd855c01bba88d6700aab17ab27d4e2e0) · [Previous review](REVIEW-LEAN-THROUGH-430.md) · [REP1 brief](TASK-REP1.md) and [report](reports/REPORT-REP1.md)

**Accept REP1 for its stated fragment. Proceed with P1 as a proof-producing check against an explicitly supplied term.** P3 can remain a separate implementation, but decide now how the checker will describe the origin of the term and its labels. For P2, first test whether the relation being used survives projection. A small example below shows why a rule for whole pairs cannot justify an arbitrary consumer of a pair.

Keep Lean 4.36.0, L13, D29, instance priorities and the counted-capsule gate unchanged. The result advances [L21 and Q22](DESIGN.md) for two actual generated queries. It gives no general guarantee that an arbitrary Lean declaration has been read faithfully.

## 1. What landed and how I checked it

[PR #434](https://github.com/trbarbour/cleap/pull/434) is the new Lean implementation since #432. I read the three bridge modules and their clients against C6, the search definitions and the REP1 acceptance tests. Both the [PR run](https://github.com/trbarbour/cleap/actions/runs/51518445219) and the [merged run](https://github.com/trbarbour/cleap/actions/runs/51520006180) passed build, audit, imports, scripts and all three self-test groups. The Agda job was skipped. I had no local Lean executable. I separately enumerated the small Boolean cases below. The proposed regressions are reasoning from the definitions, pending Lean tests.

| Obligation | Assessment |
| --- | --- |
| T1, canonical conversion | [TraceReader](../Cleap/Bridge/TraceReader.lean) gives the lift for every input type, pointwise uniqueness and coherence. [The two sections and the equal-result choice](../Cleap/Tests/TraceReader.lean) show why retaining only the value fails. |
| T2, both generated clients | [GeneratedTrace](../Cleap/Tests/GeneratedTrace.lean) proves the exact answers and maps for every level. The shared pair has two diagonal results. The independent pair has all four. Each available value occurs once. |
| T3, wrong places | The exchanged program has a real answer for the mixed pair, yet the first event reads place 2 where 1 is expected. It follows a different supplied term. This is a useful positive control for the rejection. |
| T4, demand and instances | Repeated use leaves a single decision. The two projection controls check one demanded field at level 2. The competing normalizer defeats the premise at the empty map. The projection controls are examples, still short of P2. |
| T5, forgetting | [BagObserve](../Cleap/Bridge/BagObserve.lean) proves existence exactly for observers constant on membership classes, and pointwise uniqueness. [The tests](../Cleap/Tests/BagObserve.lean) use the actual quotients. |

### Why the proof works

In [TraceGenerated](../Cleap/Bridge/TraceGenerated.lean), `StepsWith` quantifies over maps reached on the generated side. This apparent asymmetry is safe. `InStep.children` gives equal ordered lists of children, including the assumption case. Induction gives equality of the entire lists of maps at each depth. Thus the backwards proof can recover reachability on the generated side before using the probe relation. No successful reference answer can disappear unnoticed.

`Derives` asks for the generated program's own `HasDerivation` and output reading. The comparison keeps the decision map. `generatedReading` reads alternatives from that map and uses C6 to rebuild. The inverse laws then earn their keep twice. `any_route` recovers the entire map for a route known to preserve alternatives **between these fixed fibres**. `derivationAt_level` identifies the answers built from one valid trace at different levels by comparing the raising map with the canonical one. This latter result does not identify the cost of finding the answer.

The generic data need care. `Outputs.read_lit` gives a round trip on written values. A consistent permutation of the writer and reader can satisfy that law. The concrete `out_sem` connects the writer to the owner's semantics, and `Follows.finished` restricts successful results to its image. Together they justify the intended output reading. Keep both requirements when adding types. There is no need to postulate a global `GroundRead` instance.

For forgetting, `no_way_back` takes an inhabitant of the element type and rules out recovering **each original bag** after forgetting. It leaves open picking some bag with the requested members. The empty element type has no singleton counterexample. Keep the direction and the inhabitant in any public restatement. The two applications support keeping local, explicit maps. They offer no evidence yet for a global registry.

## 2. P1 and P3 — how much can the checker certify?

**Start P1 with the two existing clients, then add a choice of pairs and two calls to named code.** Construct a proof about the actual emitted declaration at the root supply. Have the kernel check the conclusion with the specified term, level, output data and normalizer. Derive counts and places from the generic theorems. Keep unsupported shapes distinguishable from a counterexample to the proposed correspondence.

The existing proofs establish `InStep` at every map. That stronger property is especially convenient for a constructor proof. With a choice of pairs, check both branches under the same identity, arities and alternative order, including the invalid-pick case. Use a choice between the two diagonal pairs as a correlation test. The mixed pair must remain absent. For a shared binding reuse the same computation at the same supply. For `gBoth` against `twice`, one named choice runs at two call paths. Compare that example with `gTwo`, which also gives four values but has two syntactic sites. A proof cache keyed only by the body of the named choice would lose this distinction. Include `gNested` and `gParam` before advertising support for the entire match-free example set.

**P3 can wait for automation. Its trust boundary cannot.** Consider a cheaper mutant than exchanging generated identities. Leave `gTwo.L` untouched and change only the term supplied to the checker.

```lean
-- In the context of Cleap.Tests.TraceCount
def relabelled : Tm [] Bits := .pair (coin 2) (coin 1)
```

In [TraceTranslation](../Cleap/Bridge/TraceTranslation.lean), `Tm.sites` counts choices and `tr` ignores the label in `.choice _`. Consequently the targets for this term and `p5` reduce to the same expression. The very same generated program should satisfy `Follows` for both. But `Tm.place` uses the label, as does [the source evaluator](../Cleap/Source/Trace.lean). With alternatives false then true the two source logs begin at different places. Even distinctness of the labels would accept both assignments.

Pin these two positive proofs and the negative comparison with independently fixed `twoSites`. This is different from `exchanged_refused`, where the generated program changes and the expected term stays fixed. A checker should report which supplied term it proved, including its places. Only a separate check against the written binding structure can warrant the stronger claim. Preserve one label for repeated invocations of a single named choice and distinguish those invocations by their decision identities. Never derive both the expected site assignment and the observed one from the same emitted program.

## 3. P2 — a projection distinguishes equal whole-pair observations

A lemma for the particular generated matcher and its level is necessary. A premise saying that its input agrees when fully probed can still be too weak. Let `coin` choose false or true, and give the sole choice the same identity and label on both sides.

| Expression | Full pair, in order | Second projection, counting occurrences |
| --- | --- | --- |
| A = `(coin, false)` | (false, false), (true, false) | false once, no decision |
| B = `(false, false) <\|> (true, false)` | (false, false), (true, false) | false twice, one decision per answer |

At the empty map both whole-pair probes ask for the same choice. After either selection both return the same completed pair. This covers every reachable map. In A the second projection immediately selects the constant. In B it must resolve the outer constructor choice. See [`Probe.seq2` and the pair probe](../KicsLean/Search.lean), [`sndO`](../Cleap/Std/ProdProj.lean) and the reference `sndG`. I also enumerated all eight assignments of two Boolean first-field alternatives and one common second field. The one-versus-two distinction persists even when the alternatives agree.

**Use this as the admission test for a projection rule.** First show whole-probe agreement and the different projected counts in the small model. Then check generated versions at a named level. A generic rule taking only whole-probe agreement to projected agreement would be false. For the first implementation, follow the syntax of the scrutinee and prove the selected field directly. If multiple consumers need it, define a relation that also records how the outer constructor is exposed and how each field responds to demand. Keep an unread failing or cut field, an outer choice and a shared projected field as controls. For `if`, keep the unselected branch undemanded. Test zero and successor fuel separately. A result at level 2 cannot justify an all-level claim.

## 4. Budgets, audit and integration

The PR summary mentions the node budget. The generic `count_generated` assumes `OpenSteps`, no node-budget cut and a successful `howMany` computation. `generated_ground` means that every returned answer can be read even with a small budget. It says nothing about missing answers. The two clients separately prove that ten nodes suffice with all flags clear at every level. These are results for `searchAt`. Retain the separate premises for a decided capsule.

The tiny breadth-first trees give sharper regression boundaries. I enumerated the queues using one node for each probe. The shared tree has one root and two leaves. The independent tree adds two intermediate nodes and has four leaves.

| Client | Last insufficient budget | First sufficient budget |
| --- | --- | --- |
| `gShared` | 2 nodes, 1 answer and a cut | 3 nodes, 2 answers |
| `gTwo` | 6 nodes, 3 answers and a cut | 7 nodes, 4 answers |

If a client needs budget transfer, prove it once for `StepsWith` and this scheduler. Induct on the budget in `bfs` with equal front and back queues of reachable maps, equal node counters and flags, and related answer accumulators with identical decision maps in order. The empty-queue case at zero budget matters. This would compare two runs at a common budget without promising equal execution time or transferring budgets across demand orders.

[The I23 extension](reports/REPORT-I23.md) and [the queue repair](integration/merge-log.md) reviewed as pending in #432 have landed in #428 and #430. The audit now refuses undeclared dependencies. The queue recognises a numbered hold, which still ends on closure. The proposal for reuse across documentation-only differences remains separate. Keep CB3 in place pending the measurement and decision described in the [previous review](REVIEW-LEAN-THROUGH-430.md).

**Order for the next round.** Take the label-only and projection controls first. Implement the narrow P1 checker with explicit inputs and ordinary registration, rollback and axiom checks. Try one projection under P2 before designing a general interface. Keep P3 independent and require its evidence before presenting the result as a guarantee about the written source. Defer recursion and any broader count contract.
