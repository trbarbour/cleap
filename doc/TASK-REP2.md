# REP2 — Check a generated query against a supplied trace term

24 December 2026 · Claude Code, Lean · Ready in parallel · [Common instructions and base](STREAMS.md#lean-work-after-rep1) · [Integration checks](CHECKS.md)

## Deliverable

Build an opt-in Lean command that constructs a kernel-checked proof of `Follows` for an actual emitted query, an explicitly supplied closed C6 term and a stated level. It should explain where proof construction stops. See [the REP1 review §2](REVIEW-LEAN-THROUGH-434.md), [REP1 §8](reports/REPORT-REP1.md) and [the original clients](../Cleap/Tests/GeneratedTrace.lean). This advances Q22 for particular queries. The writer remains responsible for the supplied term and its site labels.

Own new `Cleap/Bridge/REP2*.lean` and `Cleap/Tests/REP2*.lean`. Put any command implementation in its own module at the permitted import layer. Import [TraceGenerated](../Cleap/Bridge/TraceGenerated.lean) unchanged. Keep the tests that import C6 examples out of library modules. REP3 works independently on projection. Do not add match support here.

## Work in order

1. **Specify the result before automating it.** In a client, write the intended theorem type by hand for `gShared.L` against `p4` and `gTwo.L` against `p5`. Quantify over the level, fix `Supply.root`, bind the actual normalizer and name the output reader. Check agreement of written values with the owner's semantics under every valuation, using `out_sem` or the corresponding compositional lemma. A round trip internal to a reader permits a consistent swap of meanings.
2. **Make the labels visible.** Supply `.pair (coin 2) (coin 1)` instead of `p5`, leaving the lift alone. Prove that both comparisons can succeed. The translation ignores the label when allocating an ID, whereas `placeOf` uses it. Compare each log with the independently fixed `twoSites` for the mixed answer. Keep this check separate from the theorem about probes. Display the supplied term or its declaration and distinguish supplied labels from independently checked ones.
3. **Build proofs by shape.** Inspect the actual lift and the supplied [translation](../Cleap/Bridge/TraceTranslation.lean). Reuse the literal, bit-choice and pair lemmas at arbitrary decision maps. Prove the missing choice-between-pairs lemma against the real owner, including the identity, alternative order, failed pick and invalid alternative. Respect the distinction between a shared value and code applied afresh to a supply. If caching proof fragments, include the environment, supply, level and instance data that can affect them.
4. **Expose one narrow command.** Resolve the query and term independently. Check the final theorem against the intended type, with no residual metavariables. Let a client use that declaration for `generated_places`, `generated_ground`, `count_generated` and `length_generated` with their actual premises. Keep proof-search failure distinct from evidence that the proposition is false. Return the first unsupported construct or mismatch, with both sides at that location. No fallback to testing outputs.
5. **Measure the result.** Compare handwritten and generated proofs on the same declarations. Record proof size, elaboration and kernel checking cost, supported syntax and any reduction limits. Test a small sequence of increasingly nested choices. Report any repeated expansion of shared bodies.

## Acceptance tests

| Test | Required evidence |
| --- | --- |
| T1 | Generated proofs for the two baseline pairs at every level. Derive diagonal versus mixed counts. Test budgets 2 and 3 for the shared tree and 6 and 7 for the independent tree, including the cut flags. |
| T2 | `gBoth` against `twice` has two invocations at one site. Compare with `gTwo` at two sites and `gShared` with one decision. Include `gNested` and `gParam` for numbering and capture. |
| T3 | A choice between (false,false) and (true,true) excludes both mixed results. For REP3's example B, a choice between (false,false) and (true,false), certify the full pair only. |
| T4 | The relabelled term passes the probe comparison but fails the independent site test. Conversely the exchanged lift fails against fixed `p5`. Retain the compensating eight-result mutant and an unused shared choice. |
| T5 | Reject a competing blind normalizer, a crossed bit interpretation under the semantic check, a wrong sharing pattern and an unsupported match. A correct retry after injected failure produces exactly one registered result. |

If a shape fails, land the largest proved subset with an explicit refusal and a minimal reproducer. Report separately the missing law for that shape and what a future independent reader of written syntax would have to establish. Do not infer source provenance, capsule eligibility or a theorem about the generator as a whole.
