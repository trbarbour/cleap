# REP1 — Which conversion preserves a demanded choice?

Lean task for Claude Code · [Base 6648170](https://github.com/trbarbour/cleap/tree/6648170ba8bb6f35758e54a5dd07a00d50c3039a) · [Review](REVIEW-LEAN-THROUGH-430.md) · [Design L21, D24, D33, Q22](DESIGN.md) · [Canonical maps](NOTE-REPRESENTATION.md#canonical-maps-in-lean)

## Question and scope

Prove a small universal property that a client can actually use. Can the count of a **generated** shared pair be explained by the same ordered source traces as its C6 model? Repeat for two independent choices. Then show exactly which observation survives when multiplicity is forgotten.

Use Lean 4.36.0 and existing dependencies. Keep L13, D29, instance priorities, production APIs, the generator and the counting gate unchanged. Do not add a category library, a global conversion registry, new axioms, recursion or unknowns. No dependency on CA or CU. Keep executable maps explicit and compare them pointwise. Report where an equality is definitional, proved, or only an agreement of observations.

Read [C6 §§1–3 and 9](reports/REPORT-C6.md), [TraceTranslation](../Cleap/Bridge/TraceTranslation.lean), [TraceCount](../Cleap/Bridge/TraceCount.lean) and [the generator comparisons](../Cleap/Tests/TraceCount.lean) first. The latter identify emitted lifts with `program gen`. The theorem uses `program kics`. In particular, the pair constructors belong to `Prod.L` and `Pair.L` respectively. The parameter `Runtime` packages operations. It carries no proof relating the two probes.

## REP1.1 — The universal property of the fixed reader

For each closed C6 term, level and value let T be the subtype of lists satisfying `Valid`, D the subtype of answers satisfying `DerivationOf` for `target`, and r the existing `toTrace : D → T`. Keep these parameters fixed throughout each comparison.

1. For any type X and map u from X to T, construct a lift from X to D by composing u with `toDerivation`. Prove that reading the lift gives u, and that every f with that equation agrees pointwise with the lift. Use both inverse laws. The special case X = T and u = identity gives a unique section. Do not try to deduce uniqueness from a right inverse alone.
2. For two readers into the same T with these inverse laws, build the comparison by reading from one side and rebuilding on the other. Derive uniqueness among trace-preserving maps, identity, both round trips and direct versus composite agreement for three readers. Prove composition by showing the composite preserves the fixed observation and invoking uniqueness. One small local lemma over functions suffices. Use it in the C6 client.
3. Exhibit the necessary hypothesis. A reader from two distinct labelled occurrences to a singleton has two sections. Swapping the occurrences preserves their cardinality. Prove the two sections disagree at the unique input and that the swap fails to preserve the fixed labels. Keep the occurrences as data.

## REP1.2 — A client on each side of the runtime boundary

Start with `gShared.L` and `p4`, then `gTwo.L` and `p5`. Reuse the examples as named lemmas in the test layer or restate the equalities there. Inspect the elaborated types, normalizers and result readers before choosing the relation. Check [the product probe laws](../Cleap/Std/ProdStep.lean), [the bit owner](../Cleap/Std/Bool.lean) and [C5](../KicsLean/CountDerivations.lean). Keep test imports out of library modules.

- Fix an independent source term, its sites, the level and root supply. Relate actual successful generated answers for each Boolean pair to reference answers. Use the real `Normalize` and `HasDerivation` on the generated side. Use `DerivationOf` if its reading instances are available. Otherwise define and justify a local relation to the two concrete output bits. Never define generated validity by saying that a reference trace exists.
- Prefer a proof that matching probes request the same identity and alternatives under reachable partial decisions, or return related completed values. A direct proof by cases on the reachable decisions is adequate here. Prove both directions, including that no extra successful answer is lost. Within one target, `HasDerivation.value_eq` gives equality of successful answers from equality of their decision maps. Use it only after establishing agreement of maps. Give an explicit correspondence of identities if they differ. Do not assume every lifted pair is an ordinary product.
- Read the generated decisions in execution order. Derive the trace from this map independently of the reference builder. Derive a comparison with D and use REP1.1 to show that any other route preserving the reader agrees with it. Show the actual decision list preserves source places and alternatives against the independently fixed sites. Use `events_places` and account for the reversed storage order. Inferring a place solely from the alternatives would make the exchanged-site test vacuous.
- Derive the per-value multiplicities for the generated clients from the correspondence. For the shared pair each diagonal value occurs once and each mixed value zero times. For independent coins all four occur once. Relate these to actual search answers with `searchAt_enumerates` under its hypothesis and establish ground completion for the examples. Preserve the stronger exhaustion and ground premises for any capsule claim. Include one concrete successful budget check for each example. Running a census alone is insufficient.
- Prefer arbitrary levels for these two match-free examples. State exactly the levels proved. Keep the three match examples at their demonstrated levels unless separately proved. A hand-supplied source term leaves the fidelity of reification open.

If a probe or representation blocks the comparison, isolate the first missing law in a minimal well-typed example. Give the strongest proved conditional result and name the missing premise. Do not install a convenient instance or weaken the observation to obtain a pass. Report the client as incomplete and proceed with the independent quotient part.

## REP1.3 — A quotient determines which observers survive

Use [`Bag.toMemSet`](../KicsLean/CapsuleCount.lean) and [`MemSet`](../KicsLean/Capsule.lean) directly. For an observer h on bags with values in a type Y, prove that it factors through forgetting exactly when equal membership implies equal h. Construct the factor on a list representative by applying h to `Bag.ofList` and prove it respects membership equality. Prove uniqueness pointwise by quotient induction. No selection of representatives is required.

Use membership or emptiness as a positive client. Compare the direct list-to-set route with the route through bags. Use the singleton and its duplicate to rule out a factor for length on bags, defining length by permutation invariance if necessary. Do not expose the private `CountedBag` constructor. This is a one-way observation theorem. A section that chooses some enumeration would not recover the original multiplicities.

## Acceptance and reporting

| Test | Required evidence |
| --- | --- |
| T1 | Arbitrary X factorisation, uniqueness, round trips and composition, instantiated on the C6 reader. A non-injective reader with two distinct sections. Instantiate the symmetry control on `zz 1` (two choices of the same value), where the two valid alternatives still differ. |
| T2 | Both generated pairs, every Boolean result, demand lists and per-value counts. Include a mixed result that only the independent program admits. |
| T3 | Keep C6's `t10_refused` and the compensating eight-result mutant. Alter the site association on the generated side while preserving alternative lists. Exhibit a concrete failing event with fixed expected places. Swapping the expected labels too invalidates the test. |
| T4 | Keep an unread field and a repeated read as controls. An unused choice contributes no decision. Rerun the existing cut versus exhaustion and competing-normalizer tests. |
| T5 | Factorisation through the real quotient, uniqueness, positive client and impossibility for multiplicity. |

Land in dependency order, with REP1.3 independent of REP1.2. Prefer new leaf modules under `Cleap/Bridge/` and clients under `Cleap/Tests/`. Limit shared edits to necessary imports, inventory and per-module records. Follow [CHECKS](CHECKS.md) and [the integration procedure](../CLAUDE.md). Pin headline axiom profiles, keep maps computable and check that no new choice dependency enters the proofs. Run the normal warning-free build, tests, coverage, inventory and applicable text and audit checks. Record exact commands and outcomes.

Return `doc/reports/REPORT-REP1.md` and `doc/trace/REP1.md` with declaration names, evidence by test, failed approaches, trusted inputs, and the smallest next step for a per-query check. Say which client proof became shorter or which mistake the abstraction exposed. Leave any wider adoption to review. No edit to shared design documents is needed in this step.
