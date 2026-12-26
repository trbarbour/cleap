# Lean assignments after #754

[Review](REVIEW-LEAN-AFTER-754.md) · [Dispatch](STREAMS.md#lean-after-754) · [Handover](HANDOVER-LEAN.md)

## Dispatch

**Twelve independent starts** from [#766](https://github.com/trbarbour/cleap/tree/ebae456899639f7dd39a180768dd92b1036548c9). Prioritise M74, M75, M76, REP53, REP54 and REP55. M77–80 and REP56–57 can run beside them. Six conditional studies follow. None depends on another new assignment. Preserve M68, M70, M72, M73 and all existing implementation, CI and repair owners. Check local assignments before dispatch.

## Delivery

One owner per ID S. Use a separate worktree, writable store, build outputs, branch and PR. Own new `Cleap/Bridge/S*.lean`, `Cleap/Tests/S*.lean`, `scripts/s/` (lowercase ID), `doc/reports/REPORT-S.md`, `doc/trace/S.md` and per-module audit entries and pins. Coordinate registration. Store trial patches as data and apply only to disposable copies. Leave production, shared scripts, CI, generated lists, user syntax, policy and existing studies untouched.

Follow [Lean delivery](STREAMS.md#delivery-for-each-lean-assignment) and [checks](CHECKS.md). Keep Lean 4.36.0, L13, D29, existing stricter limits and at most propext and Quot.sound for correctness. Pin dependencies. No holes, choice, native proof shortcuts or new exceptions. Give an importing client, a positive and adverse control, exact hypotheses, the first obstruction and a reproducible command. A checked counterexample or isolated missing lemma is useful. Distinguish finite experiments from proofs.

Freeze hypotheses, baseline, held-out cases, limits and decision thresholds before timing. Reserve exclusive timing slots. Report cold and warm costs separately where relevant, paired gains and losses, tail latency, allocations where available, refusals and stops. Charge failed probes and retries. Use original requests for checking. Compare observable results including order or witness identity only where promised. No sibling branch supplies a premise, baseline or data. The six-field table below is untrusted input supplied by this review.

## Independent search and checking studies

### M74

**Binary numbers across an actual command boundary.** On M50 and M19, build a private importing client for supplied points. Compare the old path, binary checker only and binary public inputs through lookup and replay. Prove the same source proposition and first refusal on the supported grammar. Record elaboration, construction, checking and printing separately for small examples, 3,000, 30,000 and a very large binary literal. Bound the old arm safely. Include an unused large public input, swapped coordinates and a wrong final guard. Identify the smallest interface change, if any.

### M75

**Pay once for M51's first stage.** Use landed M51 alone. Inspect the compiled path from first result to continuation. Count first-stage invocations with an instrumented twin and check emitted code or a second independent observation. Compare passing one evaluated result explicitly with the original. Prove equality of replies and effort records. Exercise immediate success, both halves, fallback and stop. Separate an actual second run from repeated projections of a value. Keep M58 and M63 out of the baseline.

### M76

**Lift M57 from one pivot to a bounded sequence.** Thread an explicit bit allowance and pivot fuel through a private simplex loop. Prove agreement on completion and a bound on each covered intermediate, starting tables included. Identify any operation outside the bound. Reject an oversized starting table even when zero pivots run. Include cancellation after a large product, a restart, limit equality and one bit less. Compare 64 and 128 bits. A size stop proves no exclusion.

### M77

**What can an exact cut increase?** For M23 division with positive exact coefficient divisor, prove or refute nonincrease of the maximum magnitude bit length across the row, including the rounded constant. Give the convention at zero. Separately analyse the intermediate arithmetic of the implemented ceiling formula. Exercise negative and positive odd constants, divisors larger than the numerator, zero rows and inexact coefficients. State exactly when a second width check can be omitted. No M66 dependency.

### M78

**Compare rows independently of positive scale.** Use M52 and M42. Define a comparison on proportional coefficient vectors with constants interpreted over integer points. Prove its deletion preserves models and that positive rescaling preserves the decision. Handle zero normals, opposite directions and integer-equivalent offsets. Check whether row order, duplicates and cap checks still change completion. Measure comparison overhead and retained rows on fixed M35 orders. No new order search or failure cache.

### M79

**Does the M49 prefix repeat work?** On M49 and M62 trace overlap between the prefix and later point checks. Distinguish a tested point from a pruned box. Try one exact exclusion of previously checked points in a private driver, prove that skipped evaluations cannot hide a first successful point under the stated order, and account for index construction. Test repeated points, a boundary solution and a budget cut just before it. Compare equal work allowances and equal wall time separately. No new classifier.

### M80

**Retiring a fact without losing its proof.** On M54 and M51 test retirement justified by several archived rows. Give a well-founded reference discipline and replay the expanded certificate on the original guards. Reject circular justifications, retirement of a premise before its evidence is saved, and stale indexes after compaction. Compare active size, archive size, expansion and replay with pairwise dominance. Include a diamond with shared ancestors. Saving active slots alone is insufficient.

## Independent representation studies

### REP53

**Check 1,099 tests for six shared fields.** Use landed REP46 and the [supplied data](NOTE-REP53.md). Independently parse and verify the 326 words in Lean. Reuse the smaller tables. Prove the client theorem for six leaves in arbitrary nesting and least size under the sufficient criterion. Check the review's abdec obstruction for the copied five-letter tables. Corrupt one letter, omit one full tail and exchange a word for a duplicate. Split finite checks into small lemmas under normal limits. Report kernel cost and any encoding assumptions.

### REP54

**Five-field necessity without assuming the answer.** From REP38, REP45 and REP46 build semantic witnesses forcing deletion groups among all 872 orders. Start with a word of length two with two other letters outside the word and distinguished field. Try letting either extra letter force all private coins. Check all positions including extra demands before the result. Then try length three with one extra letter. Prove a lower bound from disjoint forced groups even if some shapes remain open. Check the singleton and full-tail cases separately. No REP47 import or reliance on its search.

### REP55

**Count after actually demanding a bit.** Combine REP39 and REP44 on an unlabelled closed bit source. Compute the bound for the transformed source, prove settledness and the count for both values and arbitrary first label. State which meaning is preserved when the original answer was unread. Exhibit an example where raw answer multiplicity changes and check whether the old node bound still suffices. Include zero fuel, an alias and a wrong world. Avoid assuming the generator follows the transform.

### REP56

**A source bound in the presence of calls.** Use REP40 with REP36 and REP35. For a finite nonrecursive fragment compute a node bound before dynamic labels are allocated. Prove absence of budget cut at positive fuel under explicit call-depth assumptions or isolate the exact obstruction. Contrast a shared argument with two calls to a coin body, a dead body and nested calls. Check the first label after the call. Do not claim counts from absence of a cut alone.

### REP57

**An observable normal form for REP48.** Reify each free class by its least active position and order the open inputs explicitly. Prove or refute that two satisfiable constraint lists on the same typed inputs have identical normal forms exactly when their solution relations agree. Treat contradiction separately. Test reordered equalities, inactive fields, duplicate literals and permutations of positions. If least positions change under renaming, prove equivariance after renormalisation and exhibit failure of literal commutation. No runtime path dependency.

## Conditional starts

Wait for each named PR to land, possibly in a batch. Compare its final theorem types and controls with the [inspected heads](REVIEW-LEAN-AFTER-754.md#evidence-and-status). Record one fresh main SHA containing all inputs for that task. Revise the question if a premise failed.

### M81

**After M65 (#794).** Characterise the weakest equality of replies that implies identical rendered output and every advertised claim. Attempt a factorisation of the renderer through the core projection. Exercise all left-out-rule mutations, two valid reasons, changed cuts and swapped witnesses. Benchmark the smallest proved projection against exact and current readers under the original per-request gate. Include all 19 difficult cases and give failures their own counts. No interpreter fallback.

### M82

**After M67 (#804).** Measure the actual shorter case search on a disposable full build. Use the equality theorem to check the change at every caller, including negative diagnostics. Compare matched command runs, especially wide:80 and immediate successes. Separate trial construction, kernel reduction and end-to-end latency. Keep failure certificates disabled. Report whether the estimated savings survive and identify any proof relying on definitional equality.

### M83

**After M63 and M66 (#797, #774).** Add preflight checks to both sum sites of the landed combined finder. Compare a common and a separate final allowance under fixed per-half divisor caps. Prove agreement for completed replay, classify oversized arithmetic separately and count repeated work. Include displaced facts, an oversized final sum and a large multiplier before normalisation. Use M57 only at its proved scope. List remaining unbounded stages. No dependency on M75–77.

### REP58

**After REP47 (#771).** Join REP47 necessity to REP46 sufficiency for four leaves. Prove the exact equivalence on the same order universe and the minimum 57, with explicit translations of the two predicates. Test orders outside the universe, repeated orders and a missing singleton. Determine whether the 20 forced individual orders are all the individually forced ones by constructing alternative deciding families or identifying an additional forced order.

### REP59

**After REP50 and REP51 (#778, #786).** Transfer count intervals to a finite nested world at one fuel. Prove enclosure and nesting with explicit decoding and linkage. Construct a cut whose waiting path has zero completions or prove it impossible under the actual invariants. Separate positive waiting mass from a nonempty queue. Exercise an empty type, an alias and the six-value example. Compute an interval from a private traversal without changing the public reply.

### REP60

**After REP49 and REP52 (#791, #796).** Check the [two-toss example](REVIEW-LEAN-AFTER-754.md#counting-and-environments) by kernel reduction with explicit strict demands. Test whether adding x alone to rerun and (y,x) suffices across different one-bit environments. Try transporting the common-environment proof along agreement of x before any evaluation. Otherwise exhibit a separating pair and identify the missing observation. Classify inclusion-minimal families among the five named probes if feasible. Keep cardinality and inclusion minimality separate.
