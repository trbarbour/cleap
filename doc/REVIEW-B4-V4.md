# CLeaP design review after B4 and V4

18 December 2026 · [Revision 10e9043](https://github.com/trbarbour/cleap/tree/10e9043c76ba9a9752345e9292edaa07c25df6a5) · PRs #142–147

**The central experiment proposed in [the previous review](REVIEW-B3-K3-P3-S5.md) has succeeded.** For a recursive computation with no uniform sufficient fuel, the system can generate checked evidence in both directions against the reader's source term. The next milestone should be a single query declaration from which a client can obtain a Lean proof of exactly the correctness claim shown in its record. Start with the four V4 queries. Keep the supplied-view case separate until the interface says what happens when a view returns nothing.

This review compares [the design](DESIGN.md), reports and implementation. [CI passed on the reviewed revision](https://github.com/trbarbour/cleap/actions/runs/50341045443). I did not rebuild Lean locally. Suggested lemmas and new counterexamples below are design arguments awaiting mechanisation.

| Change | What is now established | Remaining boundary |
| --- | --- | --- |
| #142 and [B4](reports/REPORT-B4.md) #146 | Three distinct claims, supplied-view laws, named positives and a path progress condition with positive and negative controls | Partial views, construction of the combined proof and a general schedule theorem |
| [V4](reports/REPORT-V4.md) #147 | Checked pairing proofs for individual queries and registration of coverage for four targets | Automatic registration of the reverse direction and a theorem about a whole fragment |
| [K4](reports/REPORT-K4.md) #143 | Solver refinement, equivalent extremal solver runs and the interval default | Search-level preservation and cost |
| [S6](reports/REPORT-S6.md) #144 | Alias-aware branch and exact-store prototype | Witness certification and integration into search |
| [P4](reports/REPORT-P4.md) #145 | One-step simulation and a common typed model, with a decisive counterexample to the old interface | Product result instances and their search clients |

## B4 · What correctness means when the view can fail

### 1. Adopt the three directions, qualify the conclusion

Keep certification and source soundness independent of schedule choice, and coverage at the stated schedule. Keep bare certification and its typed conjunction distinct. The counterexamples with a spurious 2, zero nodes and frozen fuel justify all three distinctions. Preserve the per-observation, per-fee-slice quantifiers and both stopping modes.

The important phrase in [SourceSound and Correct.spec](../Cleap/Bridge/Statement.lean#L281-L333) is **whenever the view returns a value**. A branch may hold and its instance may exist while the view yields `none`. [Certified](../Cleap/Bridge/Statement.lean#L152-L160) also imposes no obligation on the view. Accordingly, the combined theorem gives correctness of the relation *after applying the view*. A client must not infer that every raw witness can be displayed as a source answer.

Here is a stronger test than the empty specification in [B4Tests](../Cleap/Bridge/B4Tests.lean#L399-L430). Consider a reader observing only 1, an enriched specification observing just `(1,0)`, and a faulty target returning 1 or 2. Project the first coordinate. Let the view return `some (1,0)` on 1 and `none` on 2. Suppose the run certifies both and covers the 1.

* Projection, anchoring and correspondence hold. The supplied specification is inhabited and even **lossless** in B4's sense.
* The viewed relation is exactly right. The raw 2 still escapes scrutiny. Neither a named positive nor the converse repairs this gap.

This is a countermodel to a stronger inference from the definitions, not a claim about an existing generated program. It suggests two inexpensive reusable theorems.

| Desired scalar result | Sufficient evidence in addition to the view laws |
| --- | --- |
| Reader coverage | Supplied coverage and `Lossless`. Lift a reader observation, apply coverage, then project each witness back under the same valuation, including the stopping case. |
| Reader soundness | Supplied soundness and **definedness** on every represented instance. Obtain the view result, apply soundness, then use `project` and `projection`. |

The two transfers are independent. For the second, a convenient sufficient lemma proves `∃ v, view σ b = some v` for every coherent, well-typed successful joint evaluation. Transport it with search soundness. For [t6View](../Cleap/Bridge/T6Run.lean#L202-L206), try decoding the typed numeric root. For scalar views it is immediate. A direct reader soundness proof is also sufficient when the user deliberately filters results. Keep partial views useful, and say “correct for this view” until the scalar obligations are discharged.

### 2. Record three facts separately

Adopt both B4 F3 suggestions as optional evidence. The absence of a converse proof does not demonstrate a strict restriction.

* **Specification** — proved inhabited, proved empty, or unknown. Accept a constructive existential or a checked positive list. Keep the empty case expressible. Proving that a query has no solutions is valuable.
* **Projection** — converse proved, a missing reader observation exhibited, or unknown. A witness of strict loss is a reader observation together with a proof that no supplied observation projects to it.
* **View domain** — total on represented instances, explicitly partial with an example, or unknown. Display the output projection and the scope alongside the correctness claim.

I agree with F2's semantic approach to [anchoring](../Cleap/Bridge/Statement.lean#L343-L369). It proves admissibility of the observed tuple. It cannot in general establish the provenance of an individual coordinate. If both bits are permitted alongside every output, replacing a bit by its complement preserves the relation and could preserve coverage too. The spare-root rejection for T6 exploits that particular relation. For “this is the value of binding x in this execution”, specify an independently interpreted source environment or binding relation and prove agreement under the same valuation. Keep private allocation paths out of that public contract.

### 3. Check compatibility when assembling evidence

Adopt proposal 3 for a single default claim slot. Longer term, allow a query to have both reader and joint claims. Index them by a named specification and view, checking the actual terms, context, program, instances and encoding. Coverage additionally names the schedule and scope. Reject accidental replacement and diagnose conflicts on import as well as at local registration.

[The current display](../Cleap/Meta/Capability.lean#L1057-L1086) compares arguments by position and prints a conclusion. Have one elaborator construct an application of a Lean theorem returning `Correct` from the three checked proofs. Make the record and a client command consume that same result. Test mismatched views, a different schedule, named-only coverage and opposite import orders. An axiom report for the composite must include all evidence actually used, including typing if advertised.

### 4. Keep conditional lists

Migrate `e12` to `CoveredNamed`. Retain `CoveredOn` as an explicitly conditional capability. A finite region of interest may include values whose attainability is precisely the question. A proof that all attainable values there are covered remains useful. Do not count it as positive evidence or universal coverage. Keep the empty-list registration refusal.

### 5. Generalise the run theorem now

[PathProgress](../Cleap/Bridge/Statement.lean#L470-L502) addresses the central defect of root-credit progress. The delivered allowance is a lower bound, so success at all larger budgets matters. Generalise [both uses of the reference run theorem](../Cleap/Bridge/Statement.lean#L382-L404), retaining a separate argument for early exhaustive stopping.

Factor out eventual fuel and node growth from the solver clause. Today those guarantees sit under a satisfiable nonempty store premise. They can be recovered by instantiating a trivial satisfiable store, but an empty-log path should need only the resource facts. Keep the finite derivation and its store fixed before choosing the threshold. If a future transformation changes the store with the stage, pointwise progress for each fixed store alone will no longer justify that step. Keep direct coverage registration available without this sufficient law.

## V4 · Finish the route from generated evidence to a usable theorem

The strongest evidence here is the combination of the recursive example, the sharing mutants and the independent source reading. The mutant that can produce 2 is rejected against the original source and accepted against its own reading. This distinguishes disagreement with the specification from an unsupported language construct. The colliding-choice test separately exercises freshness. Keep both tests. A failed prediction alone is a failed proof attempt, whereas an exhibited extra observation is semantic evidence.

The [target prediction](../Cleap/Meta/PairTarget.lean#L471-L496) meets the actual lifted term through checked equality. This makes a partial metaprogram a reasonable engineering choice. Its failure can limit automation. Its success gives a proof about the particular source and target supplied. The fidelity of the reader to the programmer's syntax, and acceptance of every member of a stated fragment, remain separate questions. Update Q26's “proved for one query” and “open” wording accordingly.

### P1. Emit independently, commit atomically per request

Yes. Keep the existing all-or-nothing command for clients requesting both. Add explicit single-direction requests and a diagnostic mode reporting availability. Share the validated target, root assignment and equality. Allow a second request to reuse them after checking their types and definitions. Keep comparison against another source side-effect free.

[The current command](../Cleap/Meta/PairGen.lean#L583-L712) attempts completeness first and also emits `natOnly`. Move that last obligation to the route that consumes it. The soundness proof has no such premise. Test [caseRec](../Cleap/Bridge/PairGenTests.lean#L177-L186) for soundness alone before extending completeness. A failure in shared translation, such as a demanded unsupported guard, can still block both. An ignored unification under the present zero-body rule establishes no general support for unification.

### P2. Adopt a family of small bridge theorems

Start with [paired_ofF](../Cleap/Bridge/PairCompleteF.lean#L103-L120). It already combines both directions at the reference natural type and uses `NatOnly S` to initialise typed roots. Transport the result through the actual lift, its `toRef` semantics and registered encoding. Target [SourceLevelA](../Cleap/Bridge/Statement.lean#L39-L68) for joint answers. Use the agreement theorem where justified to recover the binding reading. Raw coherent answers require their own conservation argument. Avoid a signature silently identifying these three relations.

In parallel, adapt [sound_of_snd](../Cleap/Bridge/PairGenRules.lean#L318-L334) to return scalar `SourceSound`. Obtain coherence from branch holding and rewrite the result with the encoding lemma. This route needs goodness and typing but should remain usable without completeness. Conversely, keep `covered_of_cmpF` independent of soundness.

[The four pinned records](../Cleap/Bridge/PairGenReg.lean#L145-L181) all say `sound: not registered` despite generated `q.snd`. Only `call5` shows registered certification there. Close that gap by deriving certification from goodness and typing, registering soundness and producing a client-usable `Correct` proof for all four. The existing specialised exclusions remain valuable regression tests. B4 [already registered predQ](../Cleap/Bridge/S5Guard.lean#L302) before V4 replaced its evidence. Correct V4's “first time” claim when updating the trace.

### P3. Accept C6's practical result and revise the metric

Do **not** relabel handwritten library theorems as generated. The reduction from 34 to three hand items for `call5` is meaningful. The remaining route is query-specific handwritten wiring even though no query-specific mathematical insight is supplied. Count separately the generated premises, reusable proved dependencies, manually supplied query lemmas and manual registration code. The right acceptance criterion is zero manual query lemmas, followed by zero manual wiring once registration is automated.

[The current guard](../Cleap/Bridge/PairGenReg.lean#L190-L205) checks an allowlist and exempts the route itself. It cannot by itself establish that the route's body is a single application. Generate the application from checked arguments, or inspect that shape explicitly. Keep the transitive axiom audit independent. Move reusable rules below the examples in the import graph so a clean test can import just the framework and declare a fresh query. Exercise it without `type_of%` of a prior hand proof or a later import overwriting a registration.

### P4. Add case analysis in two stages

Yes for a fuel-independent scrutinee and recursive branches. [Cmp.case](../Cleap/Bridge/PairComplete.lean#L778-L804) already protects the scrutinee's support across the chosen branch. Follow its proof, obtain fuel only for the branch used, raise it to at least one where narrowing requires it, and preserve the selected predecessor under the final assignment. Test a recursive selected branch beside a failing unused branch. Demanding successful evaluation of both would change the language.

Treat recursion in the scrutinee separately. [The prediction](../Cleap/Meta/PairTarget.lean#L197-L203) uses one fuel throughout. A scrutinee successful at i can expose a predecessor passed to a branch successful at j. At a common larger fuel the predecessor term itself may have refined. Branch monotonicity in fuel alone does not cover this change. Reuse the [LetCmp](../Cleap/Bridge/PairLetF.lean#L10-L20) idea, proving stability of constructor selection and approximation of the predecessor, or factor through a shared let with a checked equivalence. Test a partial successor whose tail is demanded only by the selected branch. This is why I would avoid budgeting the whole extension as a few emitter lines.

### P5 and P6. Accept both with explicit boundaries

Record `recL_mono_all` as the actual reference-level justification. Preserve the generated program's separate refinement evidence. Defer a public open-term command, keeping the internal environment-indexed lemmas. Revisit when verifying a reusable parameterised declaration independently of callers. One fixed parameter without a supply, a limited matcher shape and dropping a binding only for a zero body are real boundaries. Fresh allocation across recursive calls still needs Q25's identity and sharing laws.

## Three decisions elsewhere that affect these claims

**K4.** [solveW_interval_refines](../KicsLean/IntervalRefine.lean#L261-L342) vindicates the local proof strategy. [Equality of the two closer runs](../KicsLean/ExtremalCloser.lean#L471-L500) is stronger still. Use step refinement as a sufficient preservation test. A sound closer that replaces a split needs a different simulation. Keep the pairwise default until the extrema table has efficient indexed lookup and measured benefit. Show the closer in records. For a round, first compare the same program fuel and stage, preserving the remaining queue up to deletion of infeasible work and accounting for surviving nodes' allowances. Increasing program fuel changes the tree. Avoid assuming general fixed-budget witness monotonicity across fuel or early stopping.

**P4.** Adopt the split interface. A well-typed term can still encounter an incompatible alias in the old universally quantified map. Stronger term goodness cannot fix that. Keep [one-step simulation](../Cleap/Std/ProdStep.lean) scoped and [common-model existence](../Cleap/Std/ProdModel.lean#L164-L180) typed under a compatible map. Require search to preserve compatibility. Start with the owner's product rules and extract a reusable transport once it demonstrably preserves probes, field types and decoding. Test nested products before generalising. A common model for decisions alone need not satisfy arithmetic constraints.

**S6.** Adopt reachable representatives, raw key payloads and canonical store construction. There is a public interface change hiding in the integration. [exactStoreA_complete](../KicsLean/AliasBranch.lean#L461-L480) interprets the model against canonical columns. B4's `Certified` still names raw log columns. If two raw fields collapse into one canonical column, a one-entry model cannot simply be read positionally as two entries. Either carry the checked column map with the witness or expand the public vector by a proved reindexing. Test repeated, merged and reordered columns through the actual witness stream. Switch admission, refusal, branch validity, labels **and certification** together. For unopened product fields require a live typed parent and a proved field step through the store. A single constructor at a descendant type does not make an unreachable ancestor live.

## Recommended next acceptance test

In a fresh client module declare a recursive query and derive its reader-level correctness without any earlier query-specific proof. Check the proof's type and axioms, then disable completeness and retain soundness alone. Finally add a supplied view that hides an extra output. The client should still be able to prove the viewed relation correct, while transfer to reader soundness must demand the missing evidence. These three tests distinguish useful automation, independent capabilities and an honest public contract.
