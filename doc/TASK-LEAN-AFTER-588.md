# Lean work after #588

25 December 2026 · [Review](REVIEW-LEAN-AFTER-588.md) · [Dispatch](STREAMS.md#lean-after-588) · [Fixed main](https://github.com/trbarbour/cleap/tree/e246aad5c507151036597e348246ab60e8d795b5)

## Dispatch and acceptance

Use `e246aad5c507151036597e348246ab60e8d795b5` for all eight tasks after reading this brief. Start M33, M34 and REP28 first. The other five can start independently whenever capacity allows. Check local ownership. There are no sibling imports or pending prerequisites. Keep #617, #623, #624, pilot evaluation and any I38 rollout with their owners.

* One owner, worktree, branch, build output and writable store per task. For S reserve new `Cleap/Bridge/S*.lean`, `Cleap/Tests/S*.lean`, optional `scripts/s/` using lower case, `doc/reports/REPORT-S.md` and `doc/trace/S.md`. Share no new helpers during the round. In particular M33 compares **landed** finders only, M34 owns splitting, M35 projection order, M36 non-unit bounds and M37 reuse. REP28 owns counting, REP29 environment tests and REP30 source identity.
* Work locally. Coordinate exclusive timing slots across hosts. Let existing CI repairs and the selected integration build go first. Stagger submissions and recheck scope and duplication before release. Prepare additive registration, imports and generated records separately for integration. No production patch, shared CI edit, solver default, new public command, live queue experiment or policy change.
* Follow [delivery checks](STREAMS.md#delivery-for-each-lean-assignment), Lean 4.36.0, L13, D29 and any stricter local limits. No proof hole, new axiom, choice dependency, native proof shortcut or audit exception. Pin headline theorem profiles. For measurements record effective project options, exact commits, commands, hardware, sample definitions and raw data. Use project-aware Lean invocations.
* Give the mathematical statement, an executable example, an adverse control and the first boundary where the claim fails. Distinguish kernel proofs from testing, timing and conjecture. A checked counterexample or precise obstruction is a good result. Report blocked checks explicitly.

## M33

**Which finder should a client try first?** Compare landed M27 and M30 against the current command, plus both sequential fallback orders. Import the existing interfaces without patching them. Preserve each reply's actual licence. M27 can settle the absence of a multiplier without settling the query. M30's point requires checking on the term.

1. Freeze the corpus and limits before timing. Include real checked-in client queries that fit the grammar, refusals outside it, fresh narrow and wide systems, coupled equalities, satisfiable neighbours and guard permutations. Use E for regression only. Do not manufacture user traffic. State if representative cases are missing.
2. Compare equal front-end inputs and document different budgets in units of work. Count successes by evidence type, stops by reason, overlaps and losses by key. Check all exclusions on original terms and produce checked points where supported. Report both orders on requests where the first finder stops.
3. Time compiled search, kernel replay, generated proof bytes, peak memory and total command latency separately where measurable. Include a cold invocation, repeated trials with alternating order, medians and tails. Recommend a decision rule or keeping the present command. Do not time siblings' prototypes.

## M34

**Can one integer split certify an otherwise open request?** Extend M23 in an isolated checker with a node for a genuine unknown y and natural k. Attach y ≤ k to the left child and y ≥ k+1 to the right. Reconstruct both child systems from the same parent. Require two checked exclusions and prove their union covers the parent by constructive comparison. One checked witness may return a point. An unresolved side cannot establish exclusion.

Start with M30's proved stalled example. If necessary find a different small example where a single split helps and retain the first as a limitation. Test a missing boundary value, swapped derivations, out-of-range index, mismatched request and exhausted budget. Account for nodes and total certificate size before any optional deeper search. Keep the result distinct from finite M25 enumeration.

## M35

**Compose exact unit-coefficient projections.** Implement a private driver over M29. Express positions relative to the current rows, preserving an explicit map to the original variable order. Prove an inductive equivalence between membership in the final projection and an extension on the original rows. Reconstruct witnesses in reverse order. Check coefficient admissibility after every elimination.

Give two legal orders with equal visible relations and compare witness choices. Exhibit an order that produces coefficient two and must refuse, a repeated position and a hidden coordinate absent from every row. Measure row growth on the previous 45 difficult requests and fresh examples. Bound work without interpreting refusal as emptiness. No call to M36.

## M36

**Eliminate one coordinate with coefficients 0, ±2.** Work independently of M35. Translate lower bounds by ceiling and upper bounds by floor, include zero as a lower bound and construct the least simultaneous witness. State the result in a small residue-aware predicate if ordinary rows alone are insufficient. Prove both directions and recover the original term on a named grammar or identify the missing bridge.

Show that x ≤ 2t ≤ y rejects x = y = 1. Test negative constants with remainder, no upper bounds, empty lower lists and conflicting rows. Account for the cost of representing parity. Refuse unsupported coefficients. Generalising to a common positive divisor is optional.

## M37

**Prove one useful remainder without materialising the whole period.** Work from M28's `lastRow_iff` and M32. Fix a checked rule graph, positive P and r < P. For v = r + P·t prove exactly when that graph establishes exclusion on this class. Show how a client checks a specific v, and return no claim outside the class. Distinguish sufficiency of a period from minimality.

Compare one remainder, a full set theorem and repeated direct replay for A:13958 and the family x + m·u = m + 1. Include a nondividing candidate period, wrong remainder, changed premise and a class containing actual solutions. Report proof size and kernel break-even by number of requests without assuming uniform traffic. No runtime cache.

## REP28

**How much of REP24 survives one finite guard?** Begin with a finite world of tagged binary choices, one decidable guard and a fixed level. Define satisfying total assignments independently of search. Intersect each occurrence's compatible completions with the guard. Prove disjointness and an exact weighted count for complete successful observations in the chosen fragment. Include a real runtime link or state precisely which guard operation is missing.

Test equality of two unread bits, a repeated read, an unused third bit, equal-valued alternatives, a false guard and a cut. For a cut retain the waiting contribution or weaken the result to a proved bound. Compare the counted objects with CA15B in prose only. Do not infer full numeric model counts, deduplication across rounds or unproved generator freshness.

## REP29

**What tests suffice for three shared environment fields?** Fix one nesting of three bits, a fixed closed environment, one shared bit result and REP27's client language. Start with the full demand sequences. Try retaining only a canonical ordering before the result and at most two still-unread fields after it. Derive or refute the reduction from the landed demand laws.

Keep REP27's `three_fields` as a negative control for a one-field suffix. Include a case that first enters the environment while computing the result and one that ignores it. Compare event order, remaining alternatives and waits. Report sufficient and irredundant families separately. Do not assume the eight-test proof generalises or extend to repeated calls in this task.

## REP30

**Can one written pair be tied to all five observations?** Prototype a test-only producer or inspector over one named, closed pair and REP26's existing interface. Specify which declaration names, syntax, generated bodies and place mappings are checked. Distinguish an origin record created at generation from what can be reconstructed after elaboration. Reuse REP15's name checks where applicable.

Accept an honest example. Try `borrowedFive`, `wildFive`, a changed place, a renamed declaration, a missing field query and a stale imported body. Show that behaviourally admissible substitution need not count as provenance. If source identity has already been erased, supply the smallest missing piece of metadata and a counterexample. Do not claim Lean definitional equality recovers source text. No production command or extension of trusted evidence.
