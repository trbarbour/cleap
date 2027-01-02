# CA38 and CAF25

[Review](REVIEW-AGDA-CA37.md) · [Handover](HANDOVER-AGDA.md)

## Dispatch

**Seventeen independent starts** on [main through #1699](https://github.com/trbarbour/cleap/tree/ee6f58ca95016c5ff6ebb078d4919f7ee78657e3). Prioritise D, E, F, G, K, A, I and CAF25. B, C, H, J, L, M, N, O and P can run alongside. [Q–T](#after-landing) wait for named landings. Check branches and local assignments including CA23L before dispatch. Read this brief separately from the implementation base. Claude chooses concurrency. No stacked PRs.

**Keep the [CAU1](TASK-AGDA-CAU1.md) thread.** Take Tim’s first obstacle first. Otherwise test a short first session with only the [guide](GETTING-STARTED-AGDA.md), on a clean NixOS checkout. Check how to recognise success, stop after the first answer and return on another day. Provide a short route to the existing blocks, including where to keep the working copy, what needs network access, when to restore the program and how to find the recovery exercise. Avoid duplicating commands or changing the working pins. Record exact coverage, friction and cold versus warm times. Own only the guide and CAU1 report.

All numbered work stays private. Use the [report links](REVIEW-AGDA-CA37.md) and landed sources.

- One worktree and build directory per study. For CA38A use only `agda/clients/CA38A/`, `agda/test/refused/CA38A/`, `agda/ca38a/`, `agda/caf3/inventory/CA38A.tsv`, `doc/reports/REPORT-CA38A.md` and `doc/trace/CA38A.md`. Substitute each code throughout. CAF25 owns only `agda/caf25/`, its report and trace. Use disposable copies for mutations.
- No pending study or sibling supplies code, expected answers, performance baselines or proof premises. Leave earlier studies, shared APIs, generator, format, policy, workflows, pin and coordinator files untouched. Use the [single queue](../CLAUDE.md#pull-request-integration) and [integration rules](CHECKS.md). Stagger full checks and reserve exclusive timing slots across streams.

## Acceptance

Connect proofs to the actual landed definitions. State coverage, initial decisions, fuel, order, multiplicity and status where relevant. Include a smallest negative control and a passing neighbour. If a conjecture fails, check the counterexample and prove the useful restriction. Record the base, file roles, commands, results, unresolved assumptions and CI-only checks.

Follow the [two audit classes](ARCHITECTURE.md#agda-audit-classes-and-strictness). Use safe Cubical-compatible checking with fatal warnings. No postulates, holes, unchecked recursion, primitive declarations, builtin bindings or provisional imports in audited code. Keep Strict in approved support. Import required builtins explicitly, including uses in dropped definitions. Inspect inventory proposals and actual import closures. Check refusal discovery and expected diagnostics. Run focused checks, `agda/caf2/run.sh roots` on new core roots relative to agda, the trace check and `CLEAP_AGDA_BASE=ee6f58ca95016c5ff6ebb078d4919f7ee78657e3 agda/scripts/check.sh` on clean tracked sources. For later starts substitute the selected landed SHA.

For executable studies compare actual output with an independent model, inspect generated calls and count inner work with matched demand. Measure separately under normal optimisation, interleaving seven rounds after warm-up where practical. Measure peak live data separately with frequent full collections, including a sample near the end. Report startup, request counts, median and range, allocation, live-data method, raw samples and timeouts. Distinguish formal bounds from compiled behaviour.

Keep costly closed proofs in separate leaf modules included in the core audit and the study’s roots. Verify that the intended check still runs by breaking a copy. No change to production defaults, shared formats, pins, trust rules or external communications.

## CA38A

**Does the helper rule travel?** Freeze CA37Q’s z ≥ 16 rule. Publish generators and seeds before timing. Include z = 15, 16, 17, dense answers, forced targets, larger x²z, contradictions, unsupported requests, small fuel and variable solver budgets. Compare ordinary, target-only, full and the rule with identical demand. Train at most one cheap target-aware rule on separate data. Report total, tail, worst loss, timeouts and selection alone on untouched cases. Verify the selected route’s reply and keep strategy explicit.

## CA38B

**A second guard.** Extend CA37B privately to two excluded pairs for the same bundle. State the exact class. Preserve all CA37Q successes by trying them first. Derive names for a residual condition, give a constructive refusal for the bounded class, and prove row order and cut against the selected ordinary route. Find a minimal genuine two-guard success or prove collapse on a stated domain. Include duplicate guards, inconsistent requests and two presentations of one meaning. Measure failed selection too.

## CA38C

**How many earlier answers are needed?** Generalise CA37C’s analysis of removing one value on x, y, z. Determine whether two answers suffice whenever any compatible set of depth answers works. Use a finite decision for small bounds to seek a separating case, then prove a general bound or a precise restriction. Treat empty branches and earlier exclusions explicitly. Establish whether the result concerns full rows or every fuel. No guard fallback hidden in a positive result.

## CA38D

**Cap by the visible universe.** Connect the distinct listed rows to the finite space of j bits and prove the cap for projected blocks with hidden names, including width zero. Compute min(current upper, 2^j) without constructing an unnecessarily large power. Apply before direct handoff and at later turns in a private CA37R caller. Test family 311 at 32–47, both chains, duplicates and a huge width with tiny upper bound. Show why a list of repeated search results cannot use this cap. Count closures and solves saved by stage across all 3,000 families.

## CA38E

**Sum witnesses about one occurrence.** Prove the [pivot bound](REVIEW-AGDA-CA37.md#two-bounds-to-try-first) from CA37E’s multiplicity correction. Use exact counts or sound lower bounds for distinct five-subsets. Compare maximum single, best pivot and actual correction. Give the six-singleton refusal for unrestricted addition. Reproduce the full-information table independently. Include zero through four blocks, repeated images and five-subsets in different orders. Expose a theorem for a partial stream of evidence.

## CA38F

**Certify the existing anchor scan.** Give a corrected account of CA37F §2 and Anchor’s opening comment in the new report. Prove the lower-bound direction, including a strict example. Check completeness of choosing the largest available shares for a fixed anchor under exact counts and state the guarantee under missing entries. Emit a bounded private stream of distinct ordered keys representing unordered five-subsets, retaining the greatest excess per key. Compare first hit and maximum with CA37F. Log group count, reads and allocation. Leave old files intact.

## CA38G

**Prove direct work is unique.** Label CA37G’s work by original occurrence subsets independently of packed block identity. Prove that a paid subset cannot recur within the direct walk, including across suspended inner unions and split budgets. Include failed joins, coverage and repeated equal blocks. Establish whether turns with divided credit always pay at most one combined turn. Separate that result from `go` equality. Include the three-block early closure. Do not assume a prior ledger’s work is free.

## CA38H

**Reuse certified empty joins.** Give the direct counter a read-only view of proved empty pairs and triples. Show how a known zero prunes a superset while preserving bounds, taking no solve credit and decreasing a termination measure. A missing entry or positive count cannot stand for a joint block. Test permutations, conflicting imports, a ledger with few zeros and a dense empty ledger. Compare saved solves, cost per lookup, memory and remaining width against CA37G on identical inputs.

## CA38I

**A restart between pages.** Extend CA37T’s theorem from complete commands to an arbitrary prefix of complete displayed pages of one multi-page command. Derive the corresponding shorter history and cumulative transition number. Test every boundary, a zero-row page, an interrupted first page and an old but valid same-search text. Reject the claim that a mistyped number is safe. State surviving evidence explicitly. Keep Tim’s fixed row display rule.

## CA38J

**Read back what was displayed.** For a fixed layout implement a private parser of complete page lines including transition number and status. Prove round-trip and rejection of malformed complete lines for the actual printed grammar or isolate the precise unproved string boundary. Handle a final partial line without discarding earlier valid ones. Exercise truncation at every character, a repeated line, changed layout and another search of the same shape. Identify what syntactic validation cannot establish.

## CA38K

**What should run first?** Measure landed CA37G directly, short ordinary prefixes followed by direct regional work, ordinary alone and CA37R. Use the full original 3,000, the 1,114 separately and a new unfiltered sample including low overlap, containment, repeated images, large hidden chains and many separate regions. Account for singles, repeated work, all budgets and setup. Compare equal total credit and time to exact answer. Keep timeouts as censored results. Pin policy before fresh evaluation. Report whether a named option is justified. Do not assume any other CA38 improvement.

## CA38L

**Carry the global verdict alongside queues.** Combine CA37S and CA36H privately. Prove agreement with a fresh global and regional reading at the same ledger, including an empty bridge and a changed next request. Preserve published intersections and state the fairness premise for rotation. Compare frequent, rare and end-only observations, tracking live data and time spent maintaining the global verdict.

## CA38M

**Bound the gap between possible endings.** From CA37M’s finite model derive the largest possible gap to a later end for a fixed initial limit, or a family showing why no such bound holds. State the role of prefix length. Seek a tight witness and verify against exhaustive small trees. Distinguish an impossible prefix, only an immediate end, and both an immediate and a delayed end. Keep the no-initial-decisions premise.

## CA38N

**Measure decoding before optimising.** Profile CA37N’s whole reader by stage, with matched forcing. Pick the largest decoder cost and replace it privately. Prove the same decoded result and diagnostic priority, including noncanonical tables, malformed headers, oversized numbers and late misses. Compare end-to-end time and allocation across sizes, repeated references and invalid inputs. Keep version 3 private.

## CA38O

**Bound the input before conversion.** Add an explicit input length and digit budget to a private CA37O front end. Check the bound before constructing each numeral, including the limits themselves. Preserve accepted input semantics and specify precedence for malformed digits, size refusal, arithmetic refusal and undecided. Test a very long leading-zero token and an unused huge literal. Account for work before the first policy step and identify producer costs outside the model.

## CA38P

**Separate the public proof requirements.** Inventory the private declarations reached by CA37A, B and Q via reflection. In a private client try to prove the same route and reply facts using only public statements. If blocked, state the smallest additional lemmas and test them in disposable copies against a private rename and changed implementation preserving behaviour. Record what still depends on source names, compile costs and audit closure. No shared exports or generator edits.

## CAF25

**Cost and reliability of progress reporting.** Compare actual jobs with CAF24’s projection at 3,900 files or 1,600 seconds on a study or share. Record machine wait apart from execution. In disposable copies prototype minute progress reports for routes, clients and generator. Include last completed work and active stage. Compare output and exit status on success, refusal, a silent long child, cancellation, oversized diagnostics and a child failure. Check that no timer survives exit or masks a failed check. Give one minimal recommendation and rollback. No live workflow edits or automatic retries.

## After landing

Use fresh main containing the named results. Inspect the proved interfaces and counterexamples first. If a premise failed, restrict the follow-up or report the obstruction. Keep the same private ownership and acceptance rules.

- **CA38Q after A and B.** Evaluate whether the helper rule extends to two guards. Preserve earlier routes and test a fresh workload, including unsupported searches. Separate selection cost from saved work.
- **CA38R after D, G and K.** Compare the best measured direct handoff with and without the universe cap under the same total credit. Preserve the bound and unique direct payments. Show cross-phase recomputation separately. Report the smallest justified option to Tim.
- **CA38S after E and F.** Integrate the bounded evidence stream with the pivot theorem and CA37R’s lower limit. Prove the same key cannot contribute twice, even after resumption. Test the 1,114, family 311 and fresh dense cases. Compare net work with first-hit stopping and direct counting.
- **CA38T after I and J.** Recover the last complete page from the actual transcript in a single-owner study and invoke the restart theorem. Verify displayed rows across interrupted commands. Demonstrate which same-search and layout premises must still be supplied. No shared persistence changes.
