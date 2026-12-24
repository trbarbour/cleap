# Lean review while the #478 work is in CI

24 December 2026 · [Main at inspection](https://github.com/trbarbour/cleap/tree/b3d205366e05fb6bdd29e8cdbfbea76871676dc2) · [Original briefs](TASK-LEAN-AFTER-476.md) · [Independent work available now](TASK-LEAN-PARALLEL-478.md)

**Give the remaining capacity to independent proofs and measurements on landed code. Keep the existing PRs with their owners.** The most urgent decision is the G3 validation gap. I recommend both V31 repairs and explicit matcher instances in a dedicated hardening change after verification. For the solver, separate the proof of an exclusion from a statement about the search. Defer any live mixed integration trial.

## Evidence and status

This is a snapshot. Each report link names the exact revision reviewed, including work that might later change or be withdrawn. Merged means present on the inspected main. An open result remains provisional even if its own CI is green. Recheck the final diff and combined CI before adoption.

| Report | PR | Reviewed head | At inspection |
| --- | --- | --- | --- |
| [REP10](https://github.com/trbarbour/cleap/blob/493d42d0e752c4240deed5c65f36c2e3bd4b2f18/doc/reports/REPORT-REP10.md) | [#482](https://github.com/trbarbour/cleap/pull/482) | `493d42d0e7` | Merged |
| [M18](https://github.com/trbarbour/cleap/blob/a6eb663f5215ee12d7582f8f0a775cfaa5035590/doc/reports/REPORT-M18.md) | [#483](https://github.com/trbarbour/cleap/pull/483) | `a6eb663f52` | Merged |
| [I27](https://github.com/trbarbour/cleap/blob/7cd4f44d43283db272cfe881e60c9a994ad7dfef/doc/reports/REPORT-I27.md) | [#484](https://github.com/trbarbour/cleap/pull/484) | `7cd4f44d43` | Open |
| [V31](https://github.com/trbarbour/cleap/blob/67bbdf0e7301ffeb30bb4d13eea7cb118b052f14/doc/reports/REPORT-V31.md) | [#487](https://github.com/trbarbour/cleap/pull/487) | `67bbdf0e73` | Open |
| [M17](https://github.com/trbarbour/cleap/blob/0f27c89f13871bac89c7f7995adb6eb0253be03a/doc/reports/REPORT-M17.md) | [#489](https://github.com/trbarbour/cleap/pull/489) | `0f27c89f13` | Open |
| [REP8](https://github.com/trbarbour/cleap/blob/9c6cfc1c9091309992d783162de3f6a4e7bf85f3/doc/reports/REPORT-REP8.md) | [#490](https://github.com/trbarbour/cleap/pull/490) | `9c6cfc1c90` | Open |
| [REP9](https://github.com/trbarbour/cleap/blob/41142d7b381a4b0722b14e4573f641eefc593954/doc/reports/REPORT-REP9.md) | [#492](https://github.com/trbarbour/cleap/pull/492) | `41142d7b38` | Open |
| [REP11](https://github.com/trbarbour/cleap/blob/305e51572eed5a6bf53d3a7af95b083ee16c6258/doc/reports/REPORT-REP11.md) | [#494](https://github.com/trbarbour/cleap/pull/494) | `305e51572e` | Open |
| [M19](https://github.com/trbarbour/cleap/blob/1610171a09cbbd0f64ff14448d1b3fd776b41e13/doc/reports/REPORT-M19.md) | [#497](https://github.com/trbarbour/cleap/pull/497) | `1610171a09` | Open |
| [I26](https://github.com/trbarbour/cleap/blob/f446a2a729242cf8999f60b4aa97200b34347f48/doc/reports/REPORT-I26.md) | [#499](https://github.com/trbarbour/cleap/pull/499) | `f446a2a729` | Open |

I25 remains assigned. I found no public I25 PR in the snapshot through #500. This says nothing about work in a local worktree. Check with its owner before scheduling related work. Preserve the separate CA assignments including CAF3 and CAF4. This review covers the Lean and integration side.

I read reports, inspected selected implementation paths, fixtures and CI records, and independently checked the recorded M17 arithmetic below. I did not rebuild Lean, rerun the complete searches or reproduce timings. Keep [Lean 4.36.0](../lean-toolchain), L13, D29, the audit, and the current public interface. None of the recommendations here changes production. The [architecture](ARCHITECTURE.md) requires the specification to be fixed independently of the proposed evidence. Two new results show why.

## 1. V31 found an actual gap in the filter exception

**The current matcher check can agree with a bad writer.** My [previous review](REVIEW-LEAN-THROUGH-474.md) correctly retained the checks after V30. V31 adds a third case that those checks together miss. In [V21Read.checkMatcher](../Cleap/Bridge/V21Read.lean), the applications of `IsCaseBoolG` and `IsCaseBoolL` let Lean supply the list instance in the caller's scope. The candidate, writer and independent-looking matcher comparison can all receive the same later instance. V31 reports acceptance of a matcher that runs an alternative twice when the level retains its intended instance. No repository unit was reported affected.

There are two other failures to distinguish. A caller's declarations can deny an unchanged good unit its exception. Separately, an altered reading of the obligation can associate a good unit with a theorem about another unit. This last case violates evidence provenance even when both units behave correctly. These are validator defects. There is no evidence here of the kernel proving a false proposition.

**Recommend P1 and P2 together.** Fix the intended list instance explicitly for both matcher equations, check the entire direct obligation at the actual constants, and use templates elaborated in the defining module. Keep all existing checks. The `matcherPasses` control specifically tests the G comparison. Repeat for L and the real dispatch path. Require all four existing units, the three new failures, V30 boxes, aliases, stale imports, missing evidence and the two-call control. Pin the conservative refusal of the alternate spelling of successor and distinguish that compatibility cost from a bad run. Recheck the unchanged good unit under each late declaration. Pinning an instance alone leaves the misdirected obligation open. Fixed templates alone still allow the old class check to reject a good unit.

Accept the direction of V31 §5 for the comment above `G3Policy` and [Q25](DESIGN.md). Until corrected, read both with this qualification. The writers, their elaboration environment, the obligation, type and instance checks, readers and conversion remain trusted. `every_unit` concerns seventeen modelled arms under explicit instance and conversion premises. It does not establish scope independence of all metaprograms. Keep the class closed to new cases. Give one owner any eventual trusted change after Tim's decision, with a fresh comparison against landed code.

## 2. M17, M18 and M19 answer different questions

### Which results can we find?

M17's provisional three stages preserve the original successful reply, retry eligible guard failures, then try the requested equation on remaining eligible values. The standard checker's failed pair search can be reused via `pairs_failed`. An open reply from a supplied checker or one with hints does not carry that proof.

| Corpus | Originally open with both rules | Guard sum | Value sum | Remaining |
| --- | ---: | ---: | ---: | ---: |
| A–C, 100,000 value requests | 1,043 | 143 | 842 | 58 |
| A–C, 50,000 any-result requests | 311 | 194 | — | 117 |
| E, 10,000 any-result requests | 562 | 329 | — | 233 |

**Independent check.** I read [the frozen outcomes](https://github.com/trbarbour/cleap/blob/0f27c89f13871bac89c7f7995adb6eb0253be03a/scripts/m17/outcomes.tsv) by system and request. All 1,916 keys were distinct. Removing the 143 guard hits from the value group left precisely the [900 M15 keys](../scripts/m15/residual.tsv). I used the previous review's draw and vector check for A–C and extended it to E with seed 17, 10,000 draws, 3–5 unknowns, 4–7 guards, coefficients −2 through 2 and constants −3 through 3. For each of 666 guard vectors and 842 value vectors I checked length, nonnegative integer weights, nonnegative combined coefficients and a strictly positive constant. For values I appended both inequalities for the requested first unknown. All 1,508 passed. Dropping the equation weights invalidated every value sum. This checks the arithmetic of the saved successes. It cannot certify how a table selected them, the absence of another certificate or a solver's diagnosis of a miss.

Keep separate stage limits of 500 rows, 500 cumulative combinations and retained magnitude 10⁹ as trial settings. A stage-two stop must leave stage three available. The A–C request A:2812 at 0 still justifies guards first. Of 233 E misses, 93 stopped. The reported 76 additional E sums beyond the limit motivate measuring pivot order before increasing resource limits. The external diagnoses of witnesses or fractional-only cases are research leads. Do not promote them to negative theorems. Defer M17 P1 until the next two contracts are integrated. Accept P2. Narrow P3 to successful exclusions.

### Which claims about a miss or a listing survive?

[M18Reply](../Cleap/Bridge/M18Reply.lean) resolves the concern I raised about `retry.listExact`. The flag is lost on an exact miss, but the displayed status reads no listing there. `retry_status` explains why this is invisible on the old language. This is a useful correction to the risk assessment.

The actual hazard is extending the certificate language. **22 of 23** old exact misses with both rules enabled now have value sums. Earlier exactness was relative to earlier rules. Keep the old first certificate, recompute listings on request, and call a listing complete only when every enabled root appears or its absence is established. For an absent value root require the old settled condition together with evidence such as `noSums` for the new rule. A resource limit is a diagnostic note. It supplies no such evidence.

Accept M18's recommendations, including `join` for appropriate supplied checkers, subject to checking the actual command's listing and gap text. The M17 pilot preserves the old listing and cannot yet make the enlarged claim. Require the line and value certificate paths, exactness proofs, inventory, text round trips, enabled/disabled roots, hints and old successes in both orders in a single later integration. A requested-value certificate never authorises an any-result refusal.

### What should the kernel confirm?

Prefer M19's separate `#logic_neg_confirm` experiment before changing defaults. A checked enabled witness can establish `ExcludedBy` or `AbsentBy`. A valid lower-priority certificate such as E:1362 illustrates why this cannot establish the first certificate, a complete listing or the reply of `#logic_neg_show`. Retain replay for that command. `#logic_neg_table` has no comparable search to remove. Require an explicit evidence name, scope, enabled rule and a message disclaiming any priority claim. A supplied invalid witness must fail directly. Keep value sums explicitly experimental until their relationship to the registered rule language is decided.

The reported 32 ms certificate check against 55,110 ms whole search on A:1813 is compelling for successful proofs. It excludes other command work and tells us little about misses. At the reviewed head, [CI](https://github.com/trbarbour/cleap/actions/runs/51623274883) failed self-tests b and c. The generated E3CompanyV5/V7 files disagreed with their generator. The value-reader check flagged `Asked.value?`, an optional request payload in M19Confirm. During review, [the updated head](https://github.com/trbarbour/cleap/commit/9bbc80b14488b704209d0dbd76cb13889aba7629) added both generated files and renamed the payload to `point?`. Verify its fresh CI. No audit exception or competing patch is needed.

## 3. Representation changes and observable behaviour

### REP8 and REP11 · where a source claim begins and ends

REP8's single written match connects a recovered term to a real matcher and its arm. Keep the comparison of the declared binding structure, the named matcher at the use site, and the all-level proof separate. Two first-field functions may be interchangeable by reduction. A proof using one twice can therefore pass while the occurrence record is wrong. For a later two-match extension, use the occurrence index to propose a function, verify its literal use in the body, and record declaration and path. Start with different fields, then insist on the two-identical-arms mutant. A numbering convention observed in examples is insufficient.

The choice-free call followed by a choice exposes a real comparison boundary. C6 counts a call where the lift may consume no supply. Prefer an explicit order-preserving correspondence on live sites for a pilot. Keep the literal-ID theorem intact. Require stable reuse under sharing and fuel refinement, separation of fresh calls, and an independent mapping to source places. Never repair the first disagreeing trace by choosing a new renaming for each answer.

REP11 gives a conditional transfer for the original four tests. Each comparison requires its own `Follows` and origin premises. A lift can follow differently labelled terms, so origin evidence cannot come from the comparison itself. Under plain reached probes and the finiteness premise, `complete_iff_sees` uses membership of viewed answers **with decisions** from two complete rounds. It is not a theorem about bare output sets. Agreement gives equal-budget behaviour under the stated hypotheses. Conversely two identical truncated rounds can diverge one node later. Check completion for each observer independently.

Support separate experiments for a Boolean conditional and an arm returning swapped fields. Keep the latter with the eventual matcher owner. For now a separate conditional lemma can proceed from landed REP2/3. Do not merge the commands until source, occurrence and rollback coverage match.

### REP9 · the extra observation is precise

REP5's four tests remain right for its grammar. REP9 proposes a fifth for a pair of bits when the client can demand the constructor and discard the fields. The diagonal example distinguishes that capability. The reverse-order client still matters. The key advance is handling a client that continues after exposure, including its own intervening choices. Repeated demands may allow reconstruction of an observation from a shorter one. This does not license moving demand past the client's events.

If the reviewed proofs land, accept `five_iff` for the extended language, shared and code-bound uses. For nested products, 65 remaining tests out of 325 for a bit paired with a pair is a reduction, with no minimality claim. An inner constructor may affect ordering with a sibling. Require a reconstruction proof before deleting it. Substitution at an arbitrary lexical position remains open. REP9 and REP11 cannot simply be composed. A fifth generated comparison, origins and a semantic bridge to the extended evaluator are still needed.

### REP10 · which equivalence a search needs

[REP10Exact](../Cleap/Bridge/REP10Exact.lean) gives the strongest reason so far to keep representation relations specific to the client. Two contradictory logs can mask opposite Boolean bindings from a joint-model test. A later guard still exposes the difference. For well-scoped maps and duplicate-free log keys, `sameBranch_iff` characterises agreement of probe kinds over all good closed number terms by coherent map models and equality of atoms by log key. This is a necessity result for that observer family.

Accept [the round theorem](../Cleap/Bridge/REP10Branch.lean) with its fixed names, common term and typing context, related queue, budget and accumulator. Preserve multiplicity, order, flags and node counts. Solver classification of a finished log is separate. Column or representative order can affect a bounded search. Extend only after testing that boundary. Renaming private roots must act on the waiting term and log as well as the map. Freshness must cover future client allocations on both sides. There is no basis for replacing the production store yet.

## 4. Proof generation and integration

**I26.** Prefer the proof on the generated function's values, with the reader retained for diagnostics. Require coverage beyond the finite bound as well as below it. A wrong small bound must fail to establish the theorem. Keep the list version as a differential check. The reported census agrees on 741 flat and 210 other queries. On `right 32` the values trial takes 0.06 s for the proof against 4.9 s previously. The earlier 13 s for `full 6` was a failed attempt. The fallback via goodness can still supply typing. Separate exhaustion from a genuine product root in messages, test both with and without goodness, and check any newly emitted names and pins. Defer joined call tables. Study `NatOnly` independently using [the current emitter](../Cleap/Meta/PairGen.lean). Leave shared evidence construction to I25 and keep registration policy fixed.

**I27.** I withdraw my recommendation to move on to a live mixed trial. The offline replay estimates a median wait of 54 to 48 minutes with three cautious pairs and no earlier finish. Today's exclusions allow none. A simulated optimistic bound is not a throughput prediction. A single candidate can bind both heads and suites, but a final base recheck still leaves a window for another writer. Detection after landing is weaker than prevention. Keep one integrator, no cross-tree verdict reuse, no new merge authority. Reconsider only after measuring sustained opportunities for eligible pairs. Reducing repeated list conflicts and unnecessary pushes is a better immediate experiment.

## 5. How to keep work moving

The [companion briefs](TASK-LEAN-PARALLEL-478.md) separate work that can start on the inspected baseline from integration that needs reviewed results. Start with isolated worktrees and local evidence. Avoid a second owner for I25, M19 repairs or G3 changes. Release ready PRs to the existing queue as capacity allows. Do not require all current CI to finish before starting the next investigation.

Reserve the following for a later review of the landed versions.

- Reconcile V31's comparison and direct obligation with the actual class, and obtain Tim's decision on the trusted checks.
- Combine M17's candidate ordering, M18's root-by-root exactness and M19's proof statements. Exercise hints, listings, old certificates, new exact misses and failed evidence in one real command.
- Compare the REP8 origin chain, REP9's extended language and REP11's observer hypotheses on the same example. Check the direction of every implication.
- Compare I25 and I26 on the same base before estimating their combined speedup. Record compilation, review, queue and CI time separately.
