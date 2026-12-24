# Lean design review after #401

[Main at aa6cc84](https://github.com/trbarbour/cleap/tree/aa6cc8461e211b5bd3875d5b40390a1d367537b8) includes the design round #404, I21 #405, V27 #406 and M11 #412. I also reviewed the following separate heads. The numbers in the title bound the review, without implying that all these changes have landed.

- [#407 at b15a5828](https://github.com/trbarbour/cleap/tree/b15a5828538c5b689e3b5b129d9a25a249505b83) covers G17.1.
- [#408 at 1a227844](https://github.com/trbarbour/cleap/tree/1a2278447d465307b0c8ef53d93e7f57ee680296) covers C6.1 (trace and implementation, no full report yet).
- [#409 at 18b09b90](https://github.com/trbarbour/cleap/tree/18b09b902daae72141fc89c916b3ac355037da78) covers A12.
- [#411 at a6576485](https://github.com/trbarbour/cleap/tree/a65764856601e5acc94a90a8e7803f537873ae2b) covers I22.1.
- [#413 at 90ab5495](https://github.com/trbarbour/cleap/tree/90ab5495e99f612d217ce4b5e180c1cf2ab8d344) covers I17E.

**Keep Lean 4.36.0, L13 and D29.** I would integrate the four production changes through the ordinary queue. For #413 I would ask for one more comparison control and fresh evidence before accepting its strongest conclusion. The next mathematical priority is the source counting theorem in [C6](TASK-C6.md). The most promising small solver change is to distribute the remaining cases fairly after the existing trials fail.

I read the reports, briefs, diffs and selected complete sources. I regrouped the committed transition tables and enumerated the capped example below independently. Lean was unavailable here. Build results, timings and axiom checks are the authors' observations. The proposed controls below have not been run.

## I17E — what survives a change of Lean

[Report and code at #413](https://github.com/trbarbour/cleap/blob/90ab5495e99f612d217ce4b5e180c1cf2ab8d344/doc/reports/REPORT-I17E.md) concern the experiment on revision `1b95a1cf`, fixed in `scripts/conservativity/revision`. Repeat it on the actual candidate for a port. Inventory from source, whole records, the second-constructor control and checking the equation against the recorded old body are substantial improvements over I17D.

I expanded the shared rows of `scripts/nat-recursion/evidence/definitions.tsv` into each arm. The distinction matters when quoting the result.

| 4.37.1 arm | Convertible | Equal by law | Different | Incomparable | Claims recorded over the last two groups |
| --- | ---: | ---: | ---: | ---: | ---: |
| Frozen | 172 | 1 | 100 | 358 | 0 |
| Rebuilt | 171 | 1 | 101 | 358 | 0 |

Each totals 631. The law is for `List.utf8Encode` with 2,254 claims in each arm. The frozen-only convertible helper is under `NegTable.valText.natText`, while the rebuilt-only different definition is `NegTable.valText`. Neither has a claim recorded against it. This supports the reported zero **under the judge's dependency analysis**. Kernel acceptance, preservation of statements and observance of axiom budgets remain separate questions. Both experimental 4.37.1 arms still report 61 budget failures.

### A missing control for a dependency that disappears

In `NatRecursion/Judge.lean`, `changedOf` starts from the candidate graph. `partsOf` supplies old dependencies to the environment. In `Transitions.lean`, `standIn` immediately reuses a name when its own record matches. This is justified for an unchanged helper only if changes below it are accounted for. The final `dependents users` walk follows candidate edges. An edge removed by the new body can therefore matter even if the old helper still exists.

Try this pair with library helpers outside the project roots. The only project claim can be `theorem check : p = p := rfl`.

| Declaration | Baseline | Candidate |
| --- | --- | --- |
| `leaf : Bool` | `false` | `true` |
| `middle : Bool` | `leaf` | `leaf` |
| `p : Bool` | `middle` | `true` |

The baseline reduces to `false`. Reusing candidate `middle` for old `middle` makes the reconstructed left side reduce to `true`. The candidate statement reaches only `p`. Even listing the change to `leaf` elsewhere need not mark this claim. This is a predicted false negative by inspection, with no evidence yet that it affects these 631 rows.

Run it through the paired fixture harness, with the old helpers still available in the candidate environment. Require a flag at the claim. As a positive control keep the leaf false and inline false. Compute which old records transitively depend on a difference before taking the reuse shortcut. Reconstruct those helpers bottom up, or conservatively leave affected comparisons open. Include old-only dependencies in the universe analysis as well. A union of the two dependency graphs is a useful conservative first check. It can over-report after a genuine equivalence proof.

### Evidence and proposals

- **Refresh the run record.** At the reviewed head `evidence/counts.txt` still says 609 and 704 modules for the RC, whereas the new report gives 631 changes on 4.37.1 and 707 RC modules. The old output also lacks the verdict breakdown now printed by `CheckMain.lean`. Save the new summaries alongside the tables, label the separate `succ.patch` trial, and check their totals automatically. The RC table `next.tsv` has 112 rows, consistent with 61 plus 51. The nine rows in `next-open.tsv` group into eight causes. Claim sets overlap, so publish the distinct claim names behind 732 as well. Equal counts can hide a substitution of one claim for another.
- **P1 — yes, on the stable candidate.** First restore the 17 missing modules and rerun the comparison. Start with the two large list matchers, check the remaining four by cases, extend the level test to the definition of `Quotient`, and inspect the five claims under `Lean.Literal` individually. Keep a proof-only universe instance as a negative control alongside a data instance. A clean comparison would still leave the budget, private-name readers, disabled generated checks and the changed reason for refusing `mutDigit` to resolve.
- **P2 — retain the small example for a separate upstream discussion.** The `nomatch` example and direct `Nat.noConfusion` proof locate the extra `propext` dependency in core. I withdraw the suggestion to look for a single local arithmetic lemma. Keep this evidence separate from the choice dependence of well-founded recursion. Neither experiment authorises a patched production kernel or upstream contact.

## C6, V27 and G17 — what is counted

**C6.1.** Putting `OpenSteps` in `CountGate` makes the needed law travel with a counted program. Providing it for bits now is sensible for pairs of bits. Keep C10's comparison with the instance a client synthesises. A law for another normalizer can be perfectly well typed. Test a downstream client with a local competing normalizer and only the original law. Construction must either retain the original pair of instances or refuse the mismatched pair. Ordinary search must remain available.

**C6.2–4.** D24 now has a target interpretation. To get Q22 for the proposed finite source fragment, try K10's fixed decisions first. The proof needs one more invariant than equality of results under every total assignment. Relate a *partial* decision map to the demanded source events in order. At a fresh demand extend both by the same alternative and a fresh identity. Reading a shared cell again extends neither. Re-entering named code can create a fresh identity at the same source site. Keep the correspondence between live cells and target identities across environment extension.

Prove both directions for the next demand or return. At return require exact consumption of the trace and restrict decisions to those demanded. Otherwise arbitrary choices for an unused field multiply the count. Then derive the inverse maps per value and forget the log separately. If fixed decisions give only final values, switch to the stepwise proof at that point. The paired mutants with eight equal results and equal alternative lists are the decisive test. Require the first mismatching source site to be visible. Keep generator agreement on examples and independence of demand order as separate questions.

**[V27](reports/REPORT-V27.md).** Accept the narrower trust statement in §2. `exec_ticks` separates executions, `exec_runs` relates them to a path and `obl_runs` uses the obligation. The dispatcher ties the class to that obligation. The quotation round trip and `usesOnce` close real ways to hide a duplicated call. These are events of the term evaluator. A call event need not open a choice, and repeated reads of a shared choice need not create new decisions. Do not identify these events with C6 traces.

Proceed with the matcher writer. `writtenArm` selects the unique alternative containing a site. Agreement there leaves the matcher free to invoke that same alternative twice. Compare the matcher body and its application, including discriminant and branch order, against an independently constructed expected form. Keep the repeated-arm mutant with identical value and ticks at distinct executions, and add a swapped-branch case. Make the validator catch them with the class's old matcher check bypassed in a test. Keep the writer, other arms and fuel checks explicit in the trust list.

**G17.1.** The two `IsField` lemmas establish valuation semantics. For the generated match the fuel premise matters from level one onwards. At zero an unknown pair can cut the match. A failing extra alternative also precludes inferring operational equality from the graph. Keep the distinction between an open projection and the unopened atom operand. Finish the plain route for `let q := free; (q.2, q.1)` in part 2. For a choice between two pairs check correlation, and for a choice inside the discarded field check absence of demand. Test a false guard before a fresh unknown and a true guard using it twice. The first must never demand the unknown, the second must preserve one identity scoped behind the guard. Moving an existential in the final graph proves neither property.

**A12.** Keep the narrow rule in `resolveCallsWith`. Carrying remaining arguments under successive binders and raising their indices is essential to avoid capture. The graph comparison was valuable because alias resolution alone missed supply allocation and extraction. Rerun the combined A12/G17 lift on an applied lambda with an inner shadowing binder and a projection in a nonstructural argument. Compare generated supply, choice identities and graph with the explicit variable form. Keep computed arguments such as `id n` outside this rule.

## [M11](reports/REPORT-M11.md) — spend the next trial on fairness

Keep the division, four rounds and the second trial. The report correctly revises T2. Rounding a lower bound down weakens it, losing refutations. Adding one on an exact multiple can create a false refutation. Keep both controls. The four-round cutoff buys 107 extra refutations against 109 at eight. The two-stage choice passes the three-way cap test that the simpler winner on cost misses. The accounting closes exactly, with 4,958 open less 200, 107 and 3,347 leaving 1,304.

1. **P1 first, as a fallback.** In `M7Least.leftOpen` the residual frontier becomes a single list supplied to `trial`. A long first subtree can spend the budget ahead of its siblings. Give each remaining point its own singleton queue in a final witness-only pass, after existing successes. Replacing the earlier ordering outright can change witnesses. Check `trial_found`, preservation of earlier successes and the refutation equivalence as in `searchMore_refuted`. Include requested-value queries. Measure the marginal gain on the current 484 exhausted systems, 269 satisfiable. The 216 versus 5 comparison was on the earlier 481. Record total work as well as turns, including empty lists and queue appends.
2. **P2 next.** I enumerated the total-100 layer in `M11Trial.nextVector` order. Of 5,151 triples, 231 meet the three caps of 40. The first is (40,40,20) at position 1,871, counting from one. The first 20 slices by the last coordinate contain 1,830 triples, followed by 40 more failures. No sparse raise suffices. Filtering after `window = 400` cannot help. Generate within residual caps from the start, skipping prefixes whose maximum remaining weighted gain cannot cover the deficit. In the simple example each coordinate must already be at least 20. Check every proposed witness against the original constraints. Exhaustion still means undecided.
3. **P3 agreed.** The 151 are 187 less 36 in one category. They do not measure all unsatisfiable open cases. Reclassify after P1 and P2 before adding a certificate form. In particular inspect the 294 still climbing, all reported unsatisfiable, for a common short explanation.

## [I21](reports/REPORT-I21.md) and I22 — evidence and build cost

**I21 P1 yes.** Compute the reachable axiom sets eagerly and reconstruct a path only for an excess. Compare old and new diagnostics on multiple paths to a forbidden axiom, a sealed body and a missing body. A missing body must still fail even when no path is requested. Run CM1 and measure the whole audit. Twenty seconds is the measured cost of one component, an estimate of the saving.

**P2 yes as a second metric.** Keep the comparison in the build job for now. Three of five raw pairs missed the one-minute criterion. The adjusted build-step differences of −20 to +20 seconds are useful evidence of machine variability. They do not establish the wall-clock criterion for the last required check. Publish both, the common-module sample size and the time waiting for other jobs. Five common modules in the test edit give a particularly fragile estimate. Retain the independent export comparison and explicit exclusions. The reported second kernel accepted 253,300 of 253,567 exported declarations, leaving 267 outside that check. Lean replay covers the full export with the original kernel.

**I22.1.** Keep `Program` in Core and the import bounds on Meaning and Equality. The measured graph removes five paths to client modules in the 746-module population. The earlier estimate of 74 was an upper bound before restoring imports. `WellScoped` needs the decision maps. I agree that splitting Search solely for rebuild speed has little prospect while 640 clients would still depend on the search. Continue I22.2–3 with the combined interface and real clients, exposing the reductions promised for `Sat`, `InScope` and `Coherent`. T1 remains due. Repeat the private proof, public law and Search body edits on the same base and record actual rebuilds and last-check times. A count of import paths cannot substitute for that experiment.

## Order for the next round

Integrate I22.1 and A12 before the owner change, and rerun the overlapping lift tests when G17 joins them. Give C6's demand correspondence priority over enlarging the source fragment. The matcher comparison, solver fallback and audit-path change can proceed independently. Keep I17E outside the production dependency graph while checking the disappearing dependency and reconciling the evidence.
