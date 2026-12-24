# Parallel Agda assignments during the #502 queue

24 December 2026 · [Design review](REVIEW-AGDA-DURING-502.md) · [Dispatch](STREAMS.md#agda-work-from-the-landed-ca11-baseline)

## Start now

All ten are independent. Check for an existing owner before assigning. Use a separate local worktree and branch per task at [landed #500](https://github.com/trbarbour/cleap/tree/fc3044219e04c35b14e88c5f5226a5a1c39301d9) (`fc3044219e04c35b14e88c5f5226a5a1c39301d9`). Read these instructions here. Record that base and keep it fixed even if another PR lands. Use only its dependencies and your own work. A pending report may suggest a question. Reconstruct every example, expected result and proof independently. Do not consume any other branch, patch, script, expected table or generated output. Leave CI fixes, responses and handoffs with their current owners.

Develop locally. Keep a single submission queue across hosts. Only the coordinator selects a completed task for refresh under the integration procedure, rechecking changed imports, controls, audit and CI on the selected tree. Preserve a pinned reference if a default changes. Keep shared changes for a separate decision. Stop a duplicate assignment if the same experiment is already claimed. No upstream contact, CU work or changes to Lean.

## Common acceptance

* For CA13A own only `agda/clients/CA13A/`, `agda/test/refused/CA13A/`, `agda/ca13a/`, `doc/reports/REPORT-CA13A.md` and `doc/trace/CA13A.md`. Substitute your code throughout. Use the corresponding module prefix and private registries. Keep all safe modules under clients, including safe executable support. Reserve the lowercase directory for isolated drivers, scripts and records. CAF5 owns only `agda/caf5/` and its own report and trace. No shared edits, symlinks, common indexes, pins, workflow or inventory changes. Try mutations and proposed migrations only on disposable copies.
* Follow [the two audit classes](ARCHITECTURE.md#agda-audit-classes-and-strictness). Start checked modules with `{-# OPTIONS --safe --cubical-compatible #-}`. Keep warnings fatal. No holes, postulates, unsafe escapes, replacement implementations or new full or erased theorem clients. Keep core free of support imports. Confine any approved Strict use to identified measurement support. Foreign I/O stays outside both classes.
* Run [the clean pilot](../agda/scripts/check.sh) on tracked files, checking discovery and all seven parts at this base. Run [CAF2](../agda/caf2/run.sh) with `roots` for each new core root relative to agda. Run isolated drivers separately. Pair each refusal with a passing twin and include `-- expect:` and a meaningful `-- because:` where applicable. Record paths, classes, modules, effective options, reachable builtins and exclusion reasons. Record baseline failures separately. The coordinator reconciles inventory on integration. If already activated at refresh, follow the reviewed policy for your own entries only.
* Submit one PR per task when selected. Include a replay command, minimal checked witness, precise theorem and scope, distinguishing negative control, limitations and a decision. Separate proofs, model assumptions, tests and measurements. If a claim fails, deliver the smallest checked counterexample, strongest supported replacement and remaining obligation. Do not repair the shared implementation in this round.
* Reserve exclusive measurement periods per physical host across both streams. Validate observations before timing. Use matched inputs and demand, same build settings, fresh processes, at least seven interleaved rounds, raw records, medians, allocation, maximum residency and GC data for runtime comparisons. Record toolchain, host, forcing and noise. Defer timings if necessary and mark them outstanding. Keep proof work moving.

## CA13A

**Can a terminal status reduce retention when consuming every answer?** Build a private finite stream with one yielded occurrence and a tail, or a terminal Status. Define append so that even a cut on the left admits all right answers and contributes to the final status. Use the landed Runtime and CA10C as controls. Freeze an explicit strict reference locally and prove it agrees with the baseline.

Prove that decoding the stream agrees with the ordered list and status of search for every finite tree, initial decisions and fuel. Show that a consuming fold returns the same summary and status without building a decoded list. Check a cut followed by success, repeated keys, duplicates, empty success lists and early termination. Make the cost of asking for status first explicit.

Measure first answer, streaming checksum then status, and status first on growing full branching trees and long chains. Use equal demand on all variants. Inspect the residual closures or allocation profile if retention persists. Recommend a consumer API only if the results justify it. Leave the join and all existing comparators untouched.

## CA13B

**Does compression survive pausing and release?** Use landed CA11C Compressed and Agreement and CA11F Machine. Build a local machine with compressed decisions per pending item. Relate frontiers pointwise, including the subtree, fuel and agreement of lookup for every key. Preserve accumulated status and buffered answers.

Prove simulation for a transition, arbitrary quota, successive slices, collect and drain. Require equal phases, pending counts, released order with multiplicity and final status. Include zero and one quota, a cut before a pause, repeated reads, a split inside a long common prefix and opposing sibling decisions. Demonstrate how an incorrect shared update leaks into a sibling.

Compare with the list machine on a triangular workload and sparse long paths, with frequent releases and one final collection. Report retained work as well as time. Keep the landed lookup algorithm intact. Decide whether compression earns its cost for this consumer independently of any split optimisation.

## CA13C

**What exactly has a client received after many releases?** Using CA11F and the landed occurrence semantics, give a client trace of arbitrarily interleaved resume and collect operations. Thread a ghost history of released occurrences outside the executable state. Derive identities from derivations or paths, since distinct occurrences can return equal values. State which labels are reconstructed and prove their erasure.

Prove that concatenated releases followed by the current buffer and the ordered denotation of outstanding work give the original bounded answer sequence. Account separately for the status contributed by processed and outstanding work. Derive an exactly-once result for a final drain and collection. State the progress assumption for repeated quotas. A forever-zero schedule need never finish.

Check two consecutive collects, a release at a cut with pending work, equal values across a pause, and a completed run with an empty buffer. Give a control where replaying an old state duplicates delivery. Explain the linear-use condition required of the client. Do not claim crash recovery, uniqueness of values or completeness at higher fuel.

## CA13D

**Find the affordable solution interval without walking the whole list.** Work from CA11H's tied query and its closed description. For bounded naturals x ≤ b, y ≤ c and x + qy = t, order solutions by increasing y. Derive the feasible endpoints and the price from the two draws. Prove or refute the monotonicity argument in the [review](REVIEW-AGDA-DURING-502.md) for q ≥ 2. Avoid relying on truncated subtraction without a bound.

Give a closed or logarithmic threshold procedure returning empty or first, last and count at any fuel. Prove soundness, completeness, and inclusion of every tie. State the arithmetic cost model. Connect q = 2 to the actual CA11H ordered tied result at all bounds and fuels, including its separate status rule. Keep the general q model explicitly separate from generated code.

Compare against independent bounded enumeration. Test impossible targets, zero bounds, both endpoints, an interior cutoff, ties at q = 2, and q = 1 with b = 1, c = 2, t = 2 and fuel two. Explain why an exact affordable count alone cannot establish exhaustion. No dependency on a new solver.

## CA13E

**Can allocating recursion carry its own freshness evidence?** Start from `rec⁺` in Link.Places and the handwritten upTo and shared cases in Translated. Define a small private description of a structural recursive call and an allocating step. Infer the recursive prefix and step region from placement operations. Produce checked inclusion below the parent and apartness from the recursive region at every supply. Explain how path composition orders bits.

Apply the resulting evidence to the real rule with independently fixed endpoints. State which unfolding and translation obligations are supplied by hand. Exercise both a local allocation and a whole sibling region. Test a nonempty parent, reversed prefix, step at the recursive root, shifted argument and incorrect callee. A refusal must identify the failed obligation. Distinguish legal use of the same bound value twice from allocating twice at one place.

Keep the producer local and first order. Do not depend on any new quiet recursion, argument spine, declaration checker or registry change. Recommend the smallest reusable component and identify what would still block automatic certification.

## CA13F

**Can we detect the same binder mistake in both translations?** Independently write the intended source meaning of CA11H Workload's change and redrawn under the three parameters and two nested binders. Specify where each variable comes from, both uses of y, the returned fields and the difference between reusing x and drawing afresh in the guard. Do not call expandBinds, either generator, or an expectation derived from their output to construct this specification.

Compare actual elaborated or reified terms against independently fixed syntax at the earliest accessible boundary. Also compare observed results against independent small examples at asymmetric bounds and several fuels. Include a demand-sensitive control for an unused failing binding. Keep syntax equality and observational agreement distinct.

On disposable copies perturb a common binder expansion, swap same-typed variables and replace sharing by a fresh draw. Report which existing checks still pass, which independent test detects each error and the first separating observation. If a mutation is rejected earlier, record the diagnostic and supply one well-typed mutation. Deliver private regression cases and replay instructions, leaving the generators untouched.

## CA13G

**How much of a lazy list does one observation demand?** Build a private bounded list fragment over the landed Tree model with separate choice or failure in the spine, head and tail. Specify constructor observation, first element and bounded prefix independently. Keep constructor failure distinguishable from a present constructor with a failing field.

Give an independent derivation semantics and prove correspondence with the tree interpreter for the chosen observations on the finite fragment. State explicitly how final decisions, multiplicity and cut are compared. Test nil, a failed spine, a present cell with a failed tail, an ignored failed head, and observing a selected cell twice with a shared versus fresh key. Exhibit a context that distinguishes eager traversal and one in which it agrees.

Do not add general datatypes, extend the generator or assume a pending elimination rule. Identify the first additional observation that the existing interface cannot express and the cost of supporting it, or demonstrate sufficiency for the stated scope.

## CA13H

**Can finite unknowns retain correlations without premature enumeration?** Give a tiny private language of Boolean variables, binding, equality and disequality. Define satisfaction directly on total valuations over a finite context. Compare a delayed store against an independent enumerator of those valuations. Restrict the store to an explicitly stated decidable fragment.

Prove that each successful update denotes intersection with its constraint and that a reported contradiction has no models. Establish whether all contradictions in the fragment are detected. Show query agreement after projection. Separate unresolved variables from failure and an imposed search cutoff. Keep set semantics distinct from ordered runtime occurrences. Give a small Tree observation validating that distinction.

Test aliases in both directions, a contradiction through an alias chain, redundant constraints, and two stores with identical single-variable marginals and different joint answers. State what evidence would be needed to count derivations rather than models. Leave the runtime, narrowing relation and scheduler alone.

## CA13I

**Which decisions may a search cache forget?** Compute a finite overestimate of the keys inspected by a fixed landed Runtime tree, including both sides of choices. Use lookup agreement on those keys. Prove that for fixed tree and fuel it implies the same ordered answers, multiplicities and status. Treat reading a decided key at zero fuel and extending both states consistently at an open key. Avoid assuming syntactic equality of stores.

Demonstrate a private finite cache on a family with repeated subtrees, using explicit node identities with justified denotations or a fixed tree. Check hits and misses against uncached evaluation. Include different insertion orders, irrelevant decisions, repeated keys and a changed relevant bit. Show why dropping fuel is unsafe and why a continuation reading an omitted key invalidates reuse of a full final state. State the stronger contract needed to replay decisions.

Report key construction cost and hit count on favourable and unfavourable examples. Recommend a use only for the observation actually proved. No global memo table or new store backend.

## CAF5

**Rehearse audit activation on a copy.** Read CAF3, its collector and policy at #500. Reproduce the baseline inventory and placement diagnostics with the pinned tools, recording exact commands, paths and exit codes. Separate stale entries from unclassifiable files. In a temporary checkout try moving the safe CA11F Program into its clients namespace, updating the module, driver, paths and probes. Preserve its support classification. Check both the compiled measurement and the audit. Do not relax the accepted paths to make the experiment pass.

Exercise a support import by core, legitimate support use of Strict, a missing entry, a reclassification or deletion without a reason, and an unchanged valid entry. On a synthetic multi-commit history compare the first-parent check with the actual change range when an early commit removes an entry and the last is unrelated. Include missing history and describe a fail-closed recovery. Distinguish a local reproduction from a real workflow run.

Deliver replay scripts and a proposed migration sequence with expected diagnostics and rollback. No live moves, audit edits, job activation or external correspondence. The coordinator must rederive the inventory against the actual integration tree. If a migration owner already exists, supply the independent tests to that owner.
