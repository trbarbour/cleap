# Lean design review through PR 373

23 December 2026 · [Reviewed tree f07fa1d](https://github.com/trbarbour/cleap/tree/f07fa1de523b482553fc680344b99e712c83eca6) · Lean work since #351, including the merged [#373](https://github.com/trbarbour/cleap/pull/373) and the [#380 brief](https://github.com/trbarbour/cleap/pull/380) at 4136ba6. The [streams](STREAMS.md) have separate remits. This review covers the implications of foundations work for Lean production and leaves the Cubical Agda study to its own review.

**Keep production on 4.36.0 with the existing L13 and D29. Proceed with the isolated natural-number experiment.** The best result in I17C is that a much smaller constructive interface may suffice for almost all the affected declarations. The most important remaining risk is certifying a theorem about a different definition. Make the replacement itself independently identifiable before scaling the experiment. Continue the language and module work in parallel.

I reviewed the reports, selected implementation paths, the committed replay evidence and the checker. I ran a synthetic Python test of the merged judge described below. Build, Lean kernel, performance and full reconstruction results quoted here are the project's recorded results. I did not rerun the toolchains. This review changes no policy and authorises no external communication.

## 1. What #373 establishes

[REPORT-I17C](reports/REPORT-I17C.md) answers three distinct questions. Keep all three answers in any summary.

| Question | Evidence | Limit |
| --- | --- | --- |
| Where should we intervene? | On the 4.37.1 candidate, 16,581 of 16,640 declarations whose Choice dependence runs only through general recursion lose that path when analysis cuts the body of `Nat.strongRecOn`. | This predicts the effect of a substitution. A new body can introduce dependencies and break conversion. |
| Can the restricted kernel justify useful arithmetic? | On 4.38.0-rc2, `WellFounded.Nat.fix` with the identity measure supports the dependent operator. The implementation uses no axiom and the reported equation uses `Quot.sound`. The arithmetic examples check. | This gives an alternative definition and a propositional equation. Clients may depend on definitional reduction. |
| How far does replay reach? | The [sample](../scripts/replay-evidence/sample.tsv) has eight roots on two routes. Six proofs benefit and two already clean generated programs serve as controls. | Six older-kernel proof runs have an outstanding checker objection. The RC build reached both libraries and stopped in the test build at `Audit.Types` over five new fields. |

I counted 59 `left` rows in the [4.37.1 inventory](../scripts/replay-evidence/choice-4.37.1.tsv) and 29 in the [RC inventory](../scripts/replay-evidence/choice-4.38.0-rc2.tsv). The latter covers 1,327 of 1,356 by the same analysis over two libraries. The populations are 103,612 and 20,461 constants respectively. No trend follows from subtracting them. The 99.6% figure describes a particular recursion-dependent group. In particular, the first inventory starts with 20,066 Choice dependencies. Track the other 3,426 separately against their baseline. Neither their permissibility nor their novelty follows from the cut.

### P1 through P3

1. **Lead upstream with the natural-number definition, if authorised.** Supply the smallest dependent example, equation, assumptions, a reduction-sensitive client and a before/after cost. Ask whether the existing bounded implementation can support this public API under the restriction. Avoid asking upstream to restore general proof-dependent reduction. Read the two related discussions identified in §7 first. Keep the replay demonstration separate and label the checker disagreement.
2. **Hold the pin.** A compiler replacement can explain why execution works while the logical dependency remains. A constructive proof checked against an earlier eliminator answers yet another question. Neither settles the production audit on the candidate toolchain. Reassess a released version on its own evidence.
3. **Run the full experiment in #380, with two arms.** First freeze the original exports and substitute exactly one body, replaying the affected closure in dependency order. Then rebuild the same sources against a clean experimental core containing the change. Record the exact source, core, kernel and tool digests and isolate build stores. The first arm tests existing proof terms. The second allows elaboration to select different instances, proofs and generated auxiliaries. A successful rebuild after a failed replay is valuable porting evidence. Keep the failure in the report.

For each root record presence, old and new type and dependencies, changes to definitions in the statement, stock and experimental axioms, applicable budget, kernel outcome and any external disagreement. Derive roots independently from the built modules, reconcile with the old inventory both ways, and include unaffected controls. Report counts by failure reason with a path to each first cause. A missing module, unclassified name or failed export must prevent a coverage claim. Use structural Lean names throughout. In supplied-scope mode the graph probe uses printed keys.

Start the residual work with `KicsLean.inScopeB_sound` and `Cleap.Bridge.Graph.Fixed.rename_iff`. Trace their generated auxiliaries to the source and try structural recursion or an explicit decreasing natural measure. Group the JSON readers, tests and printers separately. The six `direct` rows in the first file include helpers and equations. They do not represent six independent production algorithms. Recompute the remainder after the rebuild.

## 2. What the judge actually checks

### A reproducible boundary of the same-kernel check

In [judge_same_kernel](../scripts/constructive-replay/judge.py), the expected body for the old name comes from `target.decls[new]`. Declarations found only in the target pass through the correspondence loop. They remain subject to kernel and axiom checks. [verify.py](../scripts/constructive-replay/verify.py) normally creates the input from the reviewed Lean source. This is reasonable for a demonstration. An independent judge receiving those files still has to trust the producer for the identity of the replacement.

I fed the function minimal synthetic export records with matching test pins, no axioms and swap `(old, new)`. Let A be `∀ p : Prop, p` and B be `∀ p : Prop, p → p`. Stock defines `old : Prop := A`. In every file the theorem is `root : old → old := fun h => h`. Only the two target definition bodies vary.

| Target old | Target new | Observed result |
| --- | --- | --- |
| A | A | Accepted, read over old |
| B | A | Refused, another body |
| B | B | Accepted, read over old |

This tests the Python correspondence check alone. It neither bypasses Lean nor shows a false theorem. The identity proof works under either interpretation. The judge correctly flags the affected statement. The last row shows why a verdict about agreement between two submitted bodies cannot by itself certify use of the specific reviewed body.

**Add an independent reference input.** Build the approved [SameKernel](../scripts/constructive-replay/lean/SameKernel.lean) separately from pinned sources, compare the replacement and all target-only dependencies against that reference, align universe parameters, and reject unexplained additions. Check that the designated swap happened where expected. Retain all three rows above with A pinned independently, and add a mutation in a target-only helper with the immediate body unchanged. Require both coordinated mutations to fail. Include the equation explicitly in the checked exports. The driver requests the new name and root, which need not pull in a later theorem about the name.

**Also prove the interface determines the result.** For two operators satisfying the equation, fix a motive and step. Induct on the natural argument, rewrite both sides once, then use congruence and function extensionality on the smaller arguments and their bound proofs. Do this with a constructive induction principle independent of the operator under review. Audit the generic uniqueness law separately from instantiating it with stock recursion, whose dependencies may include Choice. This gives pointwise agreement, even for dependent motives. It cannot promise conversion in an indexed client. Keep tests for both rewriting and reduction.

The [equality note](NOTE-EQUALITY.md) applies directly. Proof irrelevance identifies proofs of a fixed proposition. It cannot establish that the proposition survived a change of definitions, or that two proofs meet the same axiom budget. Keep provenance in the audit even when the kernel treats the proofs as interchangeable.

### The older-kernel route

The translation also handles quotient representation and changes to recursors, including pairs. In `judge`, the widened and narrowed sets are inferred from arity differences. For a moved, narrowed recursor the branch checks definition kind, parameters and type without comparing its body to the reference. Make the permitted names and changes explicit per version pair. Check the projection implementation or its defining laws independently, with a mutation of a same-typed body wherever possible. Explain every discarded computation rule. Keep such statements marked as interpreted until correspondence is established.

Keep the `nanoda` objection visible. Use the existing untranslated `MaybeProp` reproducer to establish which export and kernel rules each checker implements before relying on agreement. The [fixture results](../scripts/constructive-replay/expected.tsv) distinguish `countdown_succ`, whose statement reaches a changed definition, from `exists_length`, where the proof uses it. Preserve that distinction. Even an unchanged RC statement in this sense needs a separate comparison with 4.36.0.

### How strong is the general obstruction?

`SameKernel.search` is more informative than the arithmetic examples about general recursion. From a mere existence proof it derives accessibility in Prop, then obtains a witness in data. **It uses the type of the supplied operator alone.** Its equation is unused. Split out this weaker assumption in the example. Weakening the computation law alone leaves the witness problem intact.

A precise next conjecture concerns total extension. Suppose the erased witness selector extended to a total continuous natural-valued function on *all* Boolean streams. At the all-false stream its output would be fixed by finitely many positions. Put a single true bit outside those positions and away from that output. The output stays unchanged and is wrong on a valid input. The missing step is showing that every candidate in the restricted theory admits such an extension. A search can terminate on every inhabited input and diverge on the empty one. Erasure alone supplies no extension theorem. Keep general non-definability open. For production prefer explicit data bounds where available and preserve an inconclusive outcome on exhausted search.

## 3. Production trust and the upgrade

[I17](reports/REPORT-I17.md) records the successful 4.36.0 port. Its 27,573 generated items retained their evidence and all 1,469 lifted definitions in that census are axiom-free. The more significant result is making silent loss visible. An auxiliary can hide a body, an unloaded extension can look empty and a missing theorem value can look like a leaf. A pass over a smaller universe can look faster and cleaner while proving less. Apply the same discipline to replay and to module migration.

* **I17 P1.** Keep L13 expressed in terms of what the client receives and what axioms the declaration reaches. Prefer audited library operations when they meet the budget. Isolate structural lookup, equality and printing behind small laws where they do not. A blanket rule requiring local copies would make today's implementation accident permanent. In particular a Boolean comparator needs its own correctness theorem before use as equality.
* **P2.** Document the precise compiler-generated tag reader case beside the validator and D29. Preserve the exact shape, owner and constructor-position checks and the six forgery controls. Limit recognition to the reviewed toolchain representation. A suffix or an unsafe declaration in the same module gives no general permission under L9.
* **P3.** Adopt the central readers and a lint for direct access outside them. Test nested auxiliaries, opaque or absent bodies and missing extensions. The lint catches accidents. A reader must also distinguish an unavailable body from a body with no dependencies.
* **P4.** Make removal of `backward.match.sparseCases` a recurring upgrade probe. Compare actual axiom paths after toggling it and keep a small structural alternative for a representative match. If the option disappears, repair the leaking operations before porting. Preserve behavioural pins over incidental message text and compiler-dependent hashes. Retain exact identities where the identity itself is the check.
* **P5.** Try `leanchecker` on a clean export, initially outside the required checks. Measure coverage and cost. Another process can catch environment and replay failures while sharing the same kernel logic. Label its independence accordingly.

For [I17B](reports/REPORT-I17B.md) I endorse [the independent review](REVIEW-I17B.md) with the following production implications.

* **P1 and P2.** Hold. An in-compilation observation outside the recursion interface can guide an experiment. It must never grant an exception used by a downstream validator before the corresponding proof is checked. The new single-root judge improves stock reporting and presence checks. It cannot tell that nobody asked about a lost root. Require the five negative controls from the independent review across the whole pipeline.
* **P3.** Separate computation from proof fields in principle. Require checked coverage of the entire class identified in review (2,431 definitions), including the 828 T5 findings where applicable. Reject a newly Choice-dependent computation even if reconstruction succeeds. Check dependent types for interpretation and keep stricter local budgets. Splitting just `instBranchTerm` and `instDemandBound` leaves the mixed class interfaces intact. Change those classes only if clients benefit independently.
* **P4.** Try the structural private-name repair from the review for both tools. Classify tools by authority. A printer can misreport evidence, a trusted reader can change the obligation that gets proved. Give the latter explicit conformance tests and dependency reporting. These two findings give little reason for a universal new tool budget.

## 4. Language and proof generation

### V25, A10 and P24

[V25](reports/REPORT-V25.md) removes a mutable source of permission. The explicit policy, fixed checker origin, registered theorem, exact obligation for the current unit and axiom check are substantial improvements. **The remaining trusted decision is the statement of the obligation.** A perfectly good proof about the wrong call sites can still license the wrong transformation.

For the list rule, keep one dispatcher with separate obligations per supported class. Have validation return a checked result carrying the unit identity, term, table, ordered sites and proof reference together. Revalidate in the emitting environment. Avoid decomposing a theorem type a second time to recover the objects already used to build it. Keep ordinary comparisons independent of exceptions. Test a valid theorem transferred to a unit with the same printed name and a changed site, a site permutation, a shadowed binder and a changed environment. Each must either reconstruct the exact obligation afresh or refuse.

[A10](trace/A10.md) improves the source explanation of rebuilt lists and nested matches. Preserve its conservative treatment of multiple recursive fields. Diagnostic recognition must confer no extra permission. [P24](reports/REPORT-P24.md) closes the repeated guarded read in `sharedAtom` without changing the other evidence. Keep the conservative “may post” test. Pair that regression with two independently created but textually identical guarded calls. A proof of sharing should depend on binder identity. A failed proof attempt should leave no assignments for the next one.

### G15 and the next graph rules

[G15](reports/REPORT-G15.md) now connects a matched free pair and plain numeric atoms to proved graphs. The 37 of 40 figure measures the G12 classification. It gives no frequency estimate for user programs.

1. **P4 first.** Reuse the numeric operand reader for constants beside a field. Cover both operand orders, successors and a false constant guard. Keep field origin explicit.
2. **P1 next.** Represent guards in source order. Compose the existing one-guard proof with the continuation. Ordinary conjunction can describe the final relation once the demand behaviour is justified. Test a failing first guard followed by a divergent or failing demand, a repeated shared operand and a contradictory second guard. No eager traversal may force an unreachable computation.
3. **P2 in two steps.** Resolve aliases to the original binder and field, with shadowing tests. Separately justify matching after a guard at the point where the pair is demanded. Name resolution alone cannot justify moving a match across a guard.
4. **P3 later.** Require two independent origins and a test distinguishing two equal-valued pairs from two names for one shared pair. The rule must preserve the possibility of independent choices.

### M9 and the meaning of an open result

[M9](reports/REPORT-M9.md) gets the most important asymmetry right. One checked witness suffices for success. A refutation needs complete coverage. The flat certificate works because the checker reconstructs pending cases and requires exact consumption. Retain mutations for omission, surplus and order. The price is that unsuccessful bounded search no longer excludes the existence of a certificate in general. Carry the conditions of `settled_exact` through every caller, especially negation. Test that an open subgoal can never become a successful negative answer by exhausting the budget.

* **P2 first.** From a checked local lower bound `a ≥ 1`, derive `c + 1 ≤ d` from `c + a ≤ d`. With `d + b ≤ c` and natural `b`, this closes the cycle. The sibling case uses the bound on `b` instead. Recompute the edge from the original guard and a previously established bound in this branch. Forbid circular justification and reuse across siblings. Keep the original guard for witness checking. The implication goes one way.
* **P1 yes for witnesses.** Spend a bounded budget across the range, including both ends and interior points, and interleave siblings. A fixed prefix can repeatedly miss the only witness at the far end. On failure leave any uncovered case open. Test a witness just outside the prefix and an unsatisfiable truncated search that must stay inconclusive.
* **P3 after measuring P2.** Try splitting off one variable and then splitting the residual two-variable demand. For three unit coefficients a deficit of ten already gives 66 minimal allocations. A hierarchy permits pruning, yet leaves this worst case intact. Require checked coverage at each node, a global work limit and mutations dropping a child. The 2,264 first refusals in generated systems warrant the experiment. Measure the effect on actual programs before extending the certificate format.

## 5. Modules and integration

[I16](trace/I16.md) preserves strict readers for both Lake formats. Keep rejecting unknown versions. [I18](reports/REPORT-I18.md) is the strongest positive result for dependency management. Four interval modules expose one body between them. The client can use `checkClose_iff` without unfolding the arithmetic representation. Make that the pattern for further work.

Take `Printing` and `Core` next, then inventory the uses of `Search` before changing its header. The text scan finds 43 of 50 definitions unfolded above it. Separate facts, intentional reduction and incidental tactic unfolding. Replace the first group with laws and test whether the last group really needs transparency. If computation still dominates, leave that portion legacy and look for a smaller stable interface on the path to `Equality`. Verify the boundary by editing a private proof, a private implementation and a public law separately. Record which clients actually rebuild and whether any audit reader loses a body.

**[I19](reports/REPORT-I19.md) P1.** Leave `A7Tests` intact. Profile the repeated generated evidence across clients and the final 74–81 seconds of audit work. Preserve the lost-module check. Before dividing the audit, compare its combined ordered roots, exclusions and failures with the original and measure duplicated traversal.

**P2.** Trial the memo comparison in the build job on matched cold, root-edit and test-edit runs. Preserve CM1, self-tests and the precise ordered samples (27,494 roots, 550 and 275 sampled in this measurement). Delete the stand-in only after demonstrating equivalent failures and no material increase in time to the last required check. The local 154 to 110 second improvement measures the change already made.

The [integration log §3.13](integration/merge-log.md) explains why faster builds can still feel slow. I18 waited in a burst of six ready changes and took 55 minutes from readiness to landing. Waiting for the front reached 40 minutes, while the median after the last gate was 0.7 minutes. Keep measuring queue time separately from compilation. The estimated 5.4 minutes saved for 64 runner minutes of early builds is modest. Retain bounded trials for bursts, avoid speculative refreshes across the whole queue, and compare tail latency as well as runner cost.

## Recommended sequence

Run the independent replacement controls before the full replay and rebuild. Publish the residual ledger even if the experiment fails. In parallel, proceed with the V25 evidence interface, G15 constants, M9 local edges and the small module boundary. Reopen the toolchain decision only with reconciled coverage, explicit correspondence for changed statements, clean computational paths and the normal production checks on the proposed release.
