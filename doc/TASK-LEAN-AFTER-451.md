# Claude Code · nine parallel Lean assignments after #451

24 December 2026 · [Review and rationale](REVIEW-LEAN-THROUGH-451.md) · [Ownership and delivery](STREAMS.md#lean-work-after-rep1) · [Checks](CHECKS.md)

All nine can start on current main. One owner, branch, worktree, PR, report and trace per heading. Use the reviewed tree in the review as a reproducible reference. Record actual base and local changes. If capacity is limited, start REP6, M15, M14 and V30 first. Let the others start whenever a slot opens. No branch imports another new branch. Share fixtures by description and keep local copies under task names. The coordinator reviews duplication after landing.

Own only new `Cleap/Bridge/S*.lean`, `Cleap/Tests/S*.lean`, optional `scripts/s/` and the delivery files in STREAMS, substituting the step and its lower-case name. Exceptions are explicit below. Use local test commands and downstream wrappers. Keep shared production modules, public defaults, generator, validator, solver rules, proof registration, audit policy and CI unchanged. A blocked implementation should deliver the smallest reproducible obstruction and useful proved subset. No weakening a test to obtain agreement.

## REP4

Execute [the full store brief](TASK-REP4.md). Compare its client theorem with [CA9B](reports/REPORT-CA9B.md). State which laws actually enter the simulation, and identify precisely where finite enumeration first enters. Exercise an adaptive read after two writes to the same key, including a pre-existing shadow. Give a raw-history observer that separates related states. Show which result survives reversing the enumeration. Hand back a recommendation on when normal forms pay for themselves.

## REP5

Execute [the full context brief](TASK-REP5.md) with the REP3 amendment there. Own contextual equivalence and the finite basis. Keep this independent of REP6's command. Separate observer syntax, representability in C6, and the semantic theorem. Report the smallest grammar for which you have both directions and the first extension for which you lack one. Include a table of which regressions are distinguished at which observation strength.

## REP6

**Prove one generated pair match against a supplied term.** Start with [REP2Alike](../Cleap/Bridge/REP2Alike.lean), [REP2Follows](../Cleap/Bridge/REP2Follows.lean) and [REP3Demand](../Cleap/Bridge/REP3Demand.lean). Own a sibling experimental command. Keep the old command available unchanged.

1. Induct on `AlikePair R S` to derive `Known`, `KnownRef` and exposure with component relations at every map. Include failure, cut and every choice branch. Derive the observed-fields version and demonstrate `Exposes.consumer` on both projections. Identify any assumptions on normalization explicitly.
2. Admit a closed Boolean pair scrutinee and a single total destructuring arm returning a bound field. For each actual generated matcher prove the five `Reads` equations at zero and successor with its real captures and supply. Use the matching reference projection and its `ReadsRef` proof. Derive a registered all-level `Follows` theorem for the actual query. Do not assume the matcher is the owner's projection by reduction. Preserve the fast path for plain terms.
3. Recreate REP3's inside/outside examples for both fields. Obtain the one- versus three-node second-field rounds and the cuts one node below for matches. State and prove the budget result via reached steps where applicable. Test a swapped consumer on distinguishable fields, a changed decision site and a whole-pair-only comparison. Preserve the hole at zero as a failing control. Distinguish actual refutation, unsupported syntax and exhausted comparison.
4. Test rollback between helper and final declaration, clean retry and audit coverage. Report helper counts and time separately. Defer arbitrary conditionals, unknown pairs, nested matching and recursion. A constructor-only consumer may be a separate semantic test if no matching C6 expression exists.

## REP7

**Recover the claimed source independently.** Build a small test-only reader of written closed Boolean, pair, binary choice and shared-let syntax before simplification. Declare the accepted syntax and refusal rules. No hooks into production elaboration. Compare [Q16](../Cleap/Tests/Q16.lean) and [REP2Labels](../Cleap/Tests/REP2Labels.lean).

1. Assign positions by a specified traversal of the written syntax. Distinguish source position, dynamic invocation and decision ID. Give a typed C6 candidate and a separate origin record. Specify which input is trusted. Freeze hand-written expected places before comparison. A second traversal of the candidate cannot be the oracle.
2. Check the candidate against the real lift using existing REP2 facilities. Separately verify correspondence with the frozen origins including the first demanded event. Prove a structural preservation lemma on the small syntax and exhibit the relabelled `p5` that passes the first comparison and fails the second.
3. Cover one shared choice read twice, two fresh calls, unused choice, shadowed binder, alpha-renaming and a duplicated label for two runs of code. Retain the `viaRedex`, `viaLet`, `twoCalls` distinction as a regression or a named boundary beyond the reader. Reject ambiguous unsupported syntax without guessing from normalized output. Explain what remains unverified between text, declared body and emitted lift.

## M14

**Bound elimination and preserve old successes.** Build an experimental checked finder beside [AbsPropose](../Cleap/Bridge/AbsPropose.lean). Reuse [AbsPairs](../Cleap/Bridge/AbsPairs.lean) and [M13's corpus](../scripts/m13/Measure.lean).

1. Run the complete original pair check first. On `none` alone run bounded Fourier–Motzkin elimination and check candidates with `refutesN`. Prove exact preservation of the old successful vector, soundness of every new reply and the support-two guarantee for every number of unknowns (at most two nonzero multipliers). Compare with list append extensionally and measure whether fallback was actually entered.
2. Bound work before allocation. Specify handling of input rows, both signs of equations, nonnegativity rows, retained rows, products, cumulative combinations and coefficient and multiplier growth. Return an explicit resource diagnosis alongside an unanswered fallback. Never truncate a proof or cap the old pair path. Test zero budget, either side of a threshold, a checked pair hit with a disabled fallback, an invalid vector and E:338 in a resource-limited process.
3. Replay A–C and E with fixed seeds. Include the 101 pair-only E cases and explain deviations from the 194 incremental A–C wins. Tabulate exact table replies and certificates as well as individual finder results. Compare insertion within the rule with retrying only after an unanswered old table. Preserve old successes in the recommended variant. Report peak memory, tail time, kernel replay cost and a budget recommendation. No default switch.

## M15

**Exclude a requested value with one root sum.** Use [M13Sum](../Cleap/Bridge/M13Sum.lean) and [the client](../Cleap/Bridge/M13Client.lean) in a separate experimental module. Use pairs and supplied checked vectors or M13's limited offline data. No dependency on M14.

1. Recompute `valueSystem ρ e v` from the actual request. Check dimensions, row interpretation, signs and one vector at the zero lower bound. Use `valueSystem_sol` and `sumOk_sound` or specialise `valueSumTree_excl` to one node. State `Total v` and derive only `¬ Derives ρ e v`. Explain the behaviour on an unread equation. Keep the production certificate language fixed.
2. Preserve the old table's answers and reasons, trying the experiment only on open requests with the rule enabled. Reproduce `pinned` for 1 and give its witness for 0. Retry its certificate on 0, a changed guard and a changed environment. Check a wrong length, forbidden sign and an unsupported request. Require rejection when the vector no longer certifies the rebuilt system. A vector that checks for both needs no origin assumption.
3. Reconcile the 100,000 requests by system and requested value. Compare pairs with limited elimination on the same 900 residuals and independently replay positive certificates. Separate the 840 single sums, two cases, eleven witnesses and 47 unresolved. Record proof size, kernel time and the smallest change to the table interface that would be needed. Keep requested-value exclusions out of guard-only caches.

## M16

**Measure rounding before splitting.** Isolate M13 F3 with an experimental root-only checker using the existing raised bound, independent of both new finders.

1. Show every natural solution dominates the computed bound from zero using `boundAt_le`. Check one sum at that bound and prove root exclusion. State why imposing the bound is justified for natural solutions even when a fractional witness exists. Use a concrete witness if claiming a gap over rational arithmetic.
2. For A:5577 and the 18 E cases compare identical proposer, budget, rows and check at zero and after raising. Distinguish a missed proposal from impossibility of a zero-bound certificate. Compare certificates against the existing case search and count overlap with P1. Include a satisfiable system, `halves`, and a deliberately excessive bound that would exclude a real solution. Recompute bounds inside the check.
3. Report marginal wins, bound construction and replay costs, and whether any real client warrants a root rule. Keep splits and requested-value rules out. Do not add these recoveries to M14's totals without matching system IDs.

## V30

**Test the type and coverage premises of the filter exception.** Use [V29Tests](../Cleap/Bridge/V29Tests.lean) as the starting control. Own only a test harness and proofs. Keep production refusals intact.

1. Enumerate the admitted units on the recorded tree. Repeat the six level and two fuel equation comparisons for each unit with its actual types, including convertible aliases. Record the scrutinee index, target function, constructor coverage and comparison relation. Check exactly which old predicates are implied by the structural comparison and which require a typing premise.
2. In a local harness separate type screening, obligation elaboration, writer, comparison and kernel proof. Vary predicate type, instance, parameter order, fuel target and matcher identity individually. Try a missing function, duplicate arm, stale evidence, an omitted site, a wildcard and harmless binder renaming. Preserve failures to elaborate as a distinct outcome. Include a well-typed changed unit that a values-only argument cannot distinguish.
3. Either derive the inclusion for a precise class with explicit type assumptions or give the smallest missing premise and a regression. Mark universal proofs, finite tests and trusted metaprograms separately. Return a revised trust table. No second class, source-language extension or removal of diagnostics.

## I24

**Locate the cost of proof registration.** Own `scripts/i24/` and isolated fixtures. Start with [REP2's benchmark](../scripts/rep2/measure.lean). No production change to `addGenTheorem`.

1. Reproduce right-nested, full-tree and repeated-binding families at REP2's sizes with a safe timeout. Record hardware, pin, warm and cold conditions, medians and ranges. Separate generation, construction of the comparison, meta checking, registration and kernel checking. Explain any overlapping times. Record expression size with and without sharing.
2. Compare an instrumented local baseline with a prototype preserving sharing. Use a second generator as a control. Test a wrong theorem type, free local or metavariable, hidden dependency, duplicate name, injected failure and retry. Check generated records and axiom profiles. Keep every real declaration on the audited path.
3. Return a cost attribution and recommendation with before/after measurements, residual risk and the checks that would need equivalent enforcement. If an apparent speedup merely moves work or loses a diagnostic, say so. Any shared-path change needs separate review.
