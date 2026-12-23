# Lean design review after #383

23 December 2026 · [Main at f0c64be](https://github.com/trbarbour/cleap/tree/f0c64be1c0ddd993e296a7e4b32ce36293d882af) · [PR #397](https://github.com/trbarbour/cleap/pull/397) at [8bb5303](https://github.com/trbarbour/cleap/tree/8bb53032238ae5fcfe50ec4853faa09d2a232e9b)

**I recommend merging #397 through the normal integration queue. Keep Lean 4.36.0, L13 and D29.** The natural-number experiment now has convincing evidence at project scale. Its remaining difficulties concern the exact scope of a future upgrade and the meaning of the statements it preserves. The most valuable next language theorem would connect the choices a source computation actually demands to the distinct paths that C5 counts.

This review covers the Lean reports, the I21 trace, the independent I17D review and the pending production diff. I inspected the source and recorded evidence, checked GitHub CI for #397 and independently enumerated the small family in §4. I did not rerun Lean, the patched toolchains or the external solvers. The proposed regression cases below are recommendations. The Cubical Agda implementation has its own review.

## 1. What to merge and what to keep experimental

### PR #397 and I17D P1

The two proofs now follow the structure of their mathematical arguments. In `inScopeB_sound` the induction hypothesis applies to the parent ID after the Boolean conjunction yields its scope evidence. In `Fixed.rename_iff` the outer induction consumes a public selection and the inner induction consumes the private binders before it. Introducing the term and environments **after** selecting the induction cases keeps the hypotheses general enough for the lifted environments. Both directions use the same binder correspondence. The impossible cases still close by inversion.

The observable change to check is the printer. In `valText.go v k`, a positive accumulator is reached from the public entry only beneath natural successors. A natural zero prints the accumulator, bottom distinguishes zero from a positive offset, and each component of a pair starts at zero. This explains why the ignored accumulator in the Boolean and pair clauses is harmless. The added `R4Tests` cover the critical partial and nested values. Keep the helper internal to this use. A future public helper should express the invariant in its interface.

The changed head had green CI when inspected. [The independent review](REVIEW-I17D.md) also reports a full 4.36.0 build and audit of the rewrites. The PR changes neither the search nor its specification. I see no reason to block it on the experimental judge. The forecast reduction of 24 Choice dependencies is for the newer experimental tree. The production build cannot demonstrate it. Recheck the three dependency paths when porting, including the case where an auxiliary has been renamed.

### [I17D](reports/REPORT-I17D.md) P2–P4

| Evidence | Interpretation |
| --- | --- |
| Frozen 4.37.1 proofs at CLeaP 1b95a1cf, 103,717 declarations, 20,074 reaching Choice before substitution and 3,490 after | The predicted 16,581 are confirmed, plus three from the wider inventory. This is much stronger than the dependency cut in I17C. |
| Rebuilt experimental library and project, 3,466 reaching Choice | The residual **new** Choice dependencies go from 59 to 35 with the three rewrites. Those 35 comprise 31 tool or test declarations and four deliberately exercising the audit. The total 3,466 includes pre-existing dependencies. |
| Independent 4.38.0-rc2 frozen run, 704 of 724 modules, 103,210 declarations, 59 new Choice dependencies after substitution | Strong evidence in the restricted kernel. The other 20 include five unbuilt fixtures. The audit needs `Audit.Types`, and `V23Tests` has a message mismatch. A complete rebuilt RC result remains outstanding. |

**P2.** Hold the pin. The decisive support for this particular substitution is the independent finding that, after cutting theorem proofs, the project's definitions and statements do not reach the replaced operator on that snapshot. The equation and the dependent uniqueness theorem supply an additional argument for clients that use the operator. Neither promises the same definitional equality. The closed countdown computes again, while the variable successor equation still needs a rewrite. Keep both tests.

**P3.** If authorised, update the upstream draft around that one line, the equation, the uniqueness proof, both reduction tests and the two experimental arms. Give the version and workload beside each cost claim. The older cross-kernel translation is unnecessary for this argument. Separate the general question. Obtaining unbounded witness search from the operator's type alone is a significant obstruction, even with no computation law. It remains an implication, with no non-definability result. No upstream contact is part of this review.

**P4.** Prefer small structural operations that meet the existing budgets. Specify exactly what clients observe before replacing a sort or JSON tag reader. Test duplicate keys, empty and malformed objects, ties, stability where relevant and the order of diagnostics. Preserve the deliberately offending fixture. Retain the separate private-name repair for the two `propext` increases. On the RC, 51 more increases go through `Nat.succ_ne_zero`. Try a local constructor-disjointness proof at the common use before changing any pin. Restore registration checks for generated `congr_eq_1` declarations, restore message controls and explain the changed reason for `V10Tests.mutDigit`.

### Before the judge may decide an upgrade

The coordinated substitution concern from #383 now has specific controls, including a changed helper. I agree with [#399](REVIEW-I17D.md) about the remaining three gaps. I would strengthen the proposed fix for the second.

1. **Q1 and Q3.** Derive expected project modules from the build targets independently of the candidate's imported environment. Refuse reserved project roots, compare the baseline and candidate inventories in both directions and require explicit reasons for differences. Include `AuditFixtures` in the documented command. An omitted module on both sides escapes a symmetric comparison. Test that case too.
2. **Q2.** A committed list of changed names catches additions. It also accepts a second, quite different change under an already approved name. Record both versions of the declaration, the affected public claims and the justification for each approved transition. Group by common cause. A change to an implementation helper may need only a law already used by all clients. A change to a semantic predicate needs an equivalence or a new, explicitly reviewed specification. Keep the full upgrade population of 609 changed definitions and 16,163 dependent statements distinct from the narrower list of 183 in the independent review.
3. **Test changes to data types as well.** In [Inventory.lean](../scripts/nat-recursion/NatRecursion/Inventory.lean), `rowOf` stores a type and optional body fingerprint. An inductive has no such body. In [Judge.lean](../scripts/nat-recursion/NatRecursion/Judge.lean), `readOver` walks constructors but ignores a reached declaration absent from the baseline. Try adding a second constructor to a one-constructor `Token` while retaining `theorem idToken (x : Token) : x = x := rfl`. The quantified domain expands. The old type and first constructor can retain their fingerprints and the extra constructor has no old row. Require the theorem to be marked for domain review even if other checks notice a changed recursor. Compare constructor families, order, indices and recursor rules as a unit. The existing same-version `sameConstant` check already compares some of this information. This is a proposed test for cross-version attribution, not a claim that the entire pipeline accepted a forged build.

Use fingerprints to find differences cheaply. For claims of exact correspondence compare the actual normalised declaration records. A theorem can still be true after its domain changes. The question for the port is what guarantee was carried forward.

## 2. Counting, call sites and the source contract

### [C5](reports/REPORT-C5.md)

**P1. Update D24 and Q22 now.** Suggested wording for the target claim follows.

> For a decided ground counted capsule of a refining program, under the probe laws and counting gate, the count of each value is the length of a duplicate-free enumeration of its target derivations at the deciding fuel and at every larger fuel. Two distinct reported paths disagree on an alternative of a choice. The correspondence of these derivations to demanded source choices remains open.

Use [the public theorems](../KicsLean/CapsuleCount.lean) together. `capsuleCounted_count_derivations` compares against any enumeration. `capsuleCounted_derivationsOf` supplies one, ruling out a vacuous specification. In a single round the node budget can suffice even when evaluation cuts at the given fuel. Enumeration of that finite tree does not imply a decided capsule. A cut search still has sound, distinct reported paths. Constraints, open variables and ordering gain no new count guarantee.

**P2. Put `OpenSteps` in the lifted type owner's contract for counting.** Derive it by transport for the exact `Normalize` instance clients use. Keep it separate from `LawfulProbe`, which supports refinement across rounds. Make the owner supply one coherent instance, with a generated-type client and the forgetful probe as controls. Avoid imposing the counting capability on types used only for other observations.

**Next theorem.** Pick a closed finite fragment with choice, non-strict let and pairs. Represent a source trace as data recording demanded dynamic events and alternative positions. Keep validity proofs separate. A static site can execute more than once. A shared binding can be read twice while executing once. Compare traces up to fresh renaming while preserving event identity and alternative position. Prove that forgetting the trace gives the ordinary observation, then establish maps in both directions between valid traces and target answers for each value, inverse up to the chosen equivalences. This avoids counting proof objects or incidental evaluation order.

Add a particularly revealing pair of mutants. Collapse two independent choices into one ID in one subexpression and duplicate a shared choice in another. Use constant alternatives and demand both components. A correct pair of subcomputations with multiplicities four and two can become two and four. Both give the same final value eight times. Even agreement of the whole output bag misses the two wrong translations. Test each component's event correspondence and the composed program.

### [V26](reports/REPORT-V26.md)

`CheckedUnit` is the right interface for the next list rule. The validation of ordered sites and the emitting environment closes real gaps. The most important negative result is the trusted reader that retains a site while claiming its call never runs. Kernel acceptance of an extensional theorem can coexist with the wrong number of executions, as the shadowing and duplicated matcher examples illustrate.

Before generalising the exception, give each class a lemma connecting the asserted execution information to the actual step semantics. Test a retained site classified as dead and an arm executed twice with the same result. If the rule computes on a re-read term, require agreement of its quotation with the checked term and use the checked table and sites. Keep refusing unsupported classes. A private constructor protects construction of the record. It cannot establish that the trusted obligation expresses the intended property.

## 3. Source recognition and guard order

### [A11](reports/REPORT-A11.md)

Sharing `resolveCalls` between the planner and extractor is a good repair. It removes an accidental disagreement about aliases. It also makes a mistaken rewrite common to both readers. Keep comparisons against explicitly written source programs and their behaviour, independently of the shared helper.

**Accept the proposed lambda case narrowly.** Recognise a direct application of a visible lambda to a local variable or a proven chain of variable aliases. Resolve the structural argument with capture-avoiding binder handling. Verify the elaborated shape of the pipeline notation, since the current application case looks for a constant head and the lambda case deliberately pushes an unknown binder. Do not generalise this to unfolding arbitrary applications, even an apparent identity function. Test shadowing, intervening binders, a second non-structural use, nested aliases and refusal of a computed argument containing choice. Require the same graph, keys and run multiplicities as the explicit variable version.

### [G16](reports/REPORT-G16.md)

Keep the ordered layers. The exchanged-atom mutant is especially useful. `meaning_swap` preserves the graph while the key equation rejects the swap. A relational specification can forget order that matters to demand and sharing. Keep one semantic rule for any length. Treat the older single-guard proof as a compatibility path and test overlap with the general rule. Decide separately whether clients actually require a particular proof construction.

* **P3 first, projections.** Reuse field origins and demand only the selected field. Test a shared pair whose unselected component fails, then a swap demanding both fields and two projections of the same field. A rewrite into two fresh pair computations can preserve a simple example while breaking correlation.
* **P2 next, a private unknown behind a guard.** Introduce it at its lexical position in the continuation with freshness and scope evidence. Test failure before allocation, shadowing and escape through the result. Moving an existential across a conjunction in the final graph cannot justify early demand or a change of supply.
* **P1 separately, unification.** Give `=:=` a layer relating incoming and outgoing states. Prove what the continuation reads after success, including aliasing, failure and the treatment of suspended constraints where supported. Start with the three refused P11 aliases. A Boolean equality test cannot describe a binding operation.

## 4. [M10](reports/REPORT-M10.md) and the next solver step

I agree with trying witnesses before constructing a three-variable refutation tree. Keep the current order of the two searches. It preserves existing witnesses and makes the extra trial's authority precise. `trial_found` checks success against the original guards and `searchWith_refuted` leaves refutation to the certified search. Budget exhaustion must remain open, including under negation.

**P1. Test sparse raises against a small total-increment search.** Of 3,534 systems left at the three-or-more refusal, 3,383 have solutions in the report. That estimates the opportunity. It says little about which trial finds them. The strongest clue is the 1,876 of 2,188 satisfiable cases in set A with total at most five.

I enumerated a small adversarial family independently. For each ordered vector of caps in `{0,1,2,3}ⁿ`, require `0 ≤ xᵢ ≤ capᵢ` and `sum x ≥ d` for every integer deficit from one through the sum of caps. Every instance is feasible. A witness supported on at most two coordinates exists exactly when the two largest caps sum to at least the deficit.

| Variables | Feasible instances | One coordinate suffices | At most two suffice | Require at least three |
| --- | ---: | ---: | ---: | ---: |
| 3 | 288 | 156 | 252 | 36 |
| 4 | 1,536 | 670 | 1,156 | 380 |

These are counts of possible witness shapes, not measurements of the Lean solver. A trial that revisits a point may accumulate more nonzero coordinates. Use `a+b+c ≥ 3` with each capped at one as a control. For four variables there are only 126 nonnegative vectors of total at most five, including zero. Compare increasing-total enumeration, sparse raises and an interleaving on the same unresolved cases. Charge actual point checks and queue turns separately. A turn can generate substantial further work. Report additional witnesses, cost and regressions on real programs.

**P2. Implement exact common-factor reduction early.** For integer linear form L and positive common divisor g of the variable coefficients, `g L ≥ c` iff `L ≥ ceil(c/g)`. Orient the guard first. For an upper bound use floor. Test negative constants, exact multiples, zero coefficients and the all-constant guard, where division is inappropriate. Prove equivalence before feeding the normalised guard to the edge generator. Keep the original guard for explanation and witness checking. Preserve existing certificate indices by appending derived edges or version the format.

**P3. Permit checked rounds by amending D7 explicitly.** Each initial bound must hold for every solution in the branch. Prove the same invariant for a simultaneous round reading only the previous vector. Iterate a bounded number of times and derive edges from the resulting vector in the checker. This gives an acyclic proof even when the constraint graph is cyclic. No certificate supplies a bound. Test a sibling's bound, a self-supporting increase and the `later` example. Measure the marginal improvement after P2. The reported 299 climbing cases include the 200 already handled by division.

## 5. Modules, audit and integration

**[I20](reports/REPORT-I20.md). Adopt the revised dependency order.** Moving `Program` below `Search` and giving its real clients explicit imports is the highest-value change. Check the actual import closure for a second path. Then convert `Lifted`, `Meaning` and `Equality`. A deliberately transparent specification predicate can be a sound interface. Document which reductions clients may rely on. Keep implementation helpers private and expose laws for proof-only uses.

The kernel experiment improves materially on counting occurrences in text. The 43 definitions break down into 36 needed for facts, five without clients and two fields under the report's classification. Kernel-running examples in seven library files matter to the build even when classified as tests. Move them into explicit clients before hiding the bodies they evaluate. Withholding one body at a time cannot establish that all can disappear together. Recheck the combined interface by elaborating real clients from scratch. Defer the roughly fifty `Search` laws until a client needs the boundary. `Printing` and `Core` have useful interfaces already, with no measured saving yet through legacy clients.

**[I21](trace/I21.md).** The trace covers the central readers, tag-reader conditions, sparse-match probe and weekly second kernel. The [brief](TASK-I21.md) also asks for a matched scheduling trial and a final report. I found no final I21 report on the reviewed tree. Keep that decision open. In particular, retain the one-minute threshold, three matched workloads and equivalent injected failures before deleting the stand-in.

The reader change is important for module migration. An unavailable body must never mean an empty dependency set. Treat constructors as terminal only where the traversal explicitly permits that. Keep tests through a public module import. The text lint cannot detect every way of reading a constant. For the weekly check, publish counts of required roots, accepted declarations, declined groups and their transitive dependents. Preserve the independent export comparison. Agreement on an empty or wrong export proves little. `con-ron` coverage is partial and `leanchecker` shares the Lean kernel.

**[Integration log §3.14](integration/merge-log.md).** Nine of ten landed within 45 minutes of readiness. The I20 outlier took 74 minutes with a planned wait, two conflicts and the longest build. The four longest Lean builds rebuilt 470–680 modules. Queue wait was zero at the median. Prioritise cutting real import paths and avoiding shared documentation conflicts. Reuse an early build by tree identity after a queue restart. The duplicate build of #392 is a concrete test. Measure a private proof edit, a public interface edit and a `Search` edit separately, recording the modules reached and time to the last required check.

## Recommended order

1. Land #397 under the ordinary checks. Update D24 and Q22 with the exact target guarantee and make `OpenSteps` an owner responsibility for counting.
2. Cut the accidental `Search` dependency. In parallel, try G16 projections, M10 common-factor reduction and the bounded witness comparison.
3. Use the V26 execution obligation and the two compensating counting mutants to guide the first source-to-target multiplicity proof.
4. Close the inventory and meaning gaps before using the recursion judge for a release decision. Repeat both arms against the actual proposed port. Keep the foundations experiment out of the production build.
