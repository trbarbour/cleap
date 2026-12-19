# Design review through P11

[Reviewed revision 2b26f9b](https://github.com/trbarbour/cleap/tree/2b26f9ba6390ea8ee28e2639dd9ff585c7ee1aa5) · after [#183](https://github.com/trbarbour/cleap/pull/183) through #194 · 19 December 2026

This review compares the seven reports with the Lean definitions, proofs and client tests. [CI passed on the reviewed revision](https://github.com/trbarbour/cleap/actions/runs/50482106011). I did not independently rebuild it. The recommendations below concern language design and verification. They leave the adopted decisions and code unchanged.

## Judgement

**The constrained product milestone succeeds as a proof of the design. It remains incomplete as a facility a programmer can use without writing a proof about their query.** Keep both judgements in the status table. The next step should close P11.6, including a change to the claims command that is easy to miss in the report. There is no reason to redesign search first.

The strongest result of this round is that the system can explain *which* assignments an answer represents, even when a single solver certificate mentions only part of the result. The main architectural risk is losing this distinction when exposing the answer to a user, reusing it in a larger query or complementing it. A closed query's set of possible results and an open relation on its inputs and results require different theorems.

### What the three claims actually buy

In [P11Query](../Cleap/Bridge/P11Query.lean) the user writes

```lean
@[logic] def qa : N × N :=
  let p : N × N := free
  atom!(1 ≤ p.1) &> p
```

Lean's `p.1` is the first field, runtime argument 0. The [independent client](../Cleap/Bridge/P11Client.lean) gets the reading, typing, goodness, legality, key consistency, branching bound and refinement. Consider the model `[3]` in the example.

* **Certification** gives one valuation for the branch, instance and model. The two fields decode from that same pair. The certificate fixes the first field here. The exhibited second field 0 is one possible completion.
* **Source soundness** constrains every represented instance, including ones other than the exhibited model. [Mutant I3](../Cleap/Bridge/P11Mutants.lean) covers every required observation yet also admits (0,0). This is an excellent permanent test of why certification and coverage alone are insufficient.
* **Coverage** includes every (k,j) with k ≥ 1. In [Statement](../Cleap/Bridge/Statement.lean), `CandCovers` requires a witnessed label and a representing valuation. It does **not** require that valuation to realise the label's particular model. `CoversObs` fixes a valuation per observation and slice for the late rounds and stopping guarantee. There is no promise that the solver prints every j, or that one finite round suffices for all observations.

Document the last distinction on the answer display. Show the residual answer and a separately labelled example instance. Attaching the model as an extra conjunct to the residual answer would silently destroy coverage. Conversely, dropping the residual and showing a bare pair of holes would destroy soundness. Make the display test recover the represented relation, including an instance different from the example.

## Finish [P11](reports/REPORT-P11.md) in two independently testable steps

### 1. Let the claims command consume a registered joint theorem now

F7 identifies the missing source emitter rules correctly. There is a second, independent dependency. In [`elabLogicDeriveClaims`](../Cleap/Meta/PairGen.lean), soundness currently looks for `q.snd`. Coverage tests for `q.cmpF` and constructs a route using `q.natOnly`. Merely emitting and registering `qa_sourceA` would leave those tests in place. The assembled expression printed by `#logic_record qa` and a generated declaration `qa.correct` are different deliverables.

Add a route selected by the checked joint source capability. Resolve the active registration, including conflicts, and verify the actual context, reading, encoding, program and instances. Do not require a particular theorem spelling. Use `Certified.of_good_typed`, `SourceSound.of_sourceLevelA`, [`Covered.of_sourceLevelA`](../Cleap/Bridge/CoverJoint.lean) and the existing `Correct.of_claims`. Keep the established scalar routes for partial evidence. A pair data root has no business satisfying a numbers-only context restriction. Keep resource and leaf progress explicit for this route.

**First test.** In a fresh client register only the existing hand-proved joint source fact alongside generated premises. Omit the three manual claim declarations. Derive correctness, check the dependency report still credits the hand proof, repeat the command and test a second named schedule. Remove leaf progress and expect certification and soundness to survive without this coverage proof. A mismatched specification or conflicting source registration must fail before emitting dependent claims.

### 2. Generate the joint source fact

[V9](reports/REPORT-V9.md) genuinely generates a guarded product theorem for its supported fragment. [`env_guard_rule`](../Cleap/Bridge/PairEnvGuard.lean) assumes a guard over an explicitly built `.mk` and uses binding `holds`. The program here returns the original pair hole and the guard reads an atom by its truth. Matching a little more syntax cannot change either premise.

* Give a free product a single root and a realisation law for its two projections. Reuse [`hole_semA_iff` and `hole_fields`](../Cleap/Std/ProdProjSem.lean). Prove any necessary reverse reconstruction with its typing and coherence hypotheses. Two fresh scalar holes could accidentally give exactly the right *closed* answer set while breaking sharing with another reader.
* Give the guard joint semantics and include the atom's referenced subtrees in its reads. Prove the reader's projection-local `let_` corresponds to the operand at that root. Repeated uses must agree. Keep the proof of a guard key's identity separate from the locations whose values determine truth.
* Factor the rule into a guard and a result reader. A constructed product can discharge the result obligation by its field rules. A variable can discharge it directly. This avoids rebuilding a returned variable as a constructor merely to fit a theorem. Prove equivalence at the intended observations before using any such reconstruction, particularly in contexts admitting partial values.

**Second test.** Replace the hand source fact in the first client by the emitter. Require the same theorem type, no query-specific hand evidence transitively, the same schedule obligations, and coverage by the ordinary audit. Include the swapped-field and independent-root mutants. Run an additional test where the same root is read outside the result. It catches loss of sharing that result-set comparison alone cannot detect. Only then mark M1 and G8 complete.

### Reader, aliasing and the match cases

**P11 proposals 1–5.** Retain the reader anchor of `ViewLaws`. A supplied specification refines or compares with a known reading. Where the reading is unavailable, allow separately labelled program-versus-specification results if independently proved. Withhold a claim about the user's source until there is a checked link. Extending the reader here was justified. [`headDemands`](../Cleap/Bridge/Extract.lean) uses the demand imposed by the guard. Preserve that argument if simplifying atoms. For instance, cancelling two occurrences of a variable algebraically could remove the last demand on a failed scrutinee. Test source expressions before and after simplification for this case.

Accept the explicit match as the current spelling of field aliasing. Implement product match key lemmas and typed `narrow_lg` next. Pass the scrutinee's type evidence into the narrowing proof so it can justify the fields introduced in that branch. Keep `OpsGoodS.hole`. A legal operand of an atom need not be a legal standalone result.

I favour direct field unification eventually, as a separate D10 change. Share the path-opening operation with posting, but do not import the requirement that the terminal type be numeric. Open only necessary sole constructors, follow representatives again after bindings, preserve sort and occurs checks, and keep the map local to the branch. Prove equivalence with the explicit match on free typed products for total answers. Test reversed operands, an already aliased parent, nested paths and a failed or partial scrutinee before broadening that law. Do not promise identical fuel or rounds.

The [alias](../Cleap/Bridge/P11Alias.lean) and [equation control](../Cleap/Bridge/P11Surface.lean) are good reasons to retain distinct operations. M7 has two raw columns but one canonical column. M8 closes the contradiction while the equation control remains unresolved in rounds 2–4. **Qualify F2's “every round” wording.** `gEq8_rounds` checks indices 0–4. An unbounded assertion needs an invariant about the store, schedule and closer. A stronger closer could change this result without changing the source relation. Keep source emptiness, absence of witnessed entries, exhaustive closure and a budget cut separate.

## V9 · How general should the source rules become?

**P1 and P3–P5.** Keep [PairEnvKit](../Cleap/Bridge/PairEnvKit.lean) over every coherent well-typed valuation and keep the root-built numerical rules for their proven uses. P11's successful hand route resolves part of V9 F7's dilemma. A joint source theorem already feeds coverage directly. No global migration of `CmpF` is required for that connection. Where a future proof genuinely crosses domains, prove agreement for its reads or restrict it explicitly. Coherence alone cannot reconstruct an arbitrary out-of-arity child.

Keep the guard as a reader with the same shared environment. The point of `MergeExt3` is one final witness. Pairwise compatibility is insufficient for three or more readers. A fold is fine if each step preserves **all** earlier observations. Avoid a growing family of lemmas indexed by the number of readers. The stronger unconditional realisation in the free/failed fragment is a useful derived result. Retain conditional realisation in the general theorem so an unused, partially defined computation need never be completed.

**P2.** Check owned lifts against a capability contract indexed by supported operations and field hypotheses. Derivation on a comparable shape is an excellent reference test. Blind equality of instance lists would also enshrine accidental instances and demand unsupported capabilities. Test a minimal client, a nested product and a deliberately missing capability. E5's owner scan answers who supplied an instance. It cannot detect one that is absent.

## [P10](reports/REPORT-P10.md) and [S10](reports/REPORT-S10.md) · What the runtime may assume

* **P10 1–3.** Fold `DemandBound.Scoped` into the main class at the next interface migration. Include the hypothesis relating the scope to the actual map, then derive the closed form. A field under a branch is the ordinary compositional case. Record [ProdDemand](../Cleap/Std/ProdDemand.lean) and ProdGen in the owner contract. Keep an explicit agreement lemma between the key walk's posts and the derivation's posts.
* The universe of roots can safely be broad. Posts must respect selection. Concatenating the two selected field lists may include a right post the probe never reaches. That is safe for an upper bound. A consistency check over a superset is **stronger** and can reject a term. Retain the approximation, describe this direction accurately, and test a failing left field and a conflicting but unreachable right post at the raw-term level. Generated disjoint allocation may exclude that example. If so, name the invariant that excludes it. Do not add probe simulation to the static bound without a demonstrated need.
* **P10 4–5.** Generate fuel-only goodness through the same uniform program adapter used for scalar and product clients, proving supply irrelevance where needed. Distinguish an existing walk lemma from a registered capability. Update F9 against P11. Projections in atom operands and [product legality](../Cleap/Std/ProdLegal.lean) now work for the main query. Registration of typed pair source theorems was already possible. Automatic joint correspondence and the match cases remain.
* **S10 1, 2, 4 and 5.** Adopt [per-reference legality](../KicsLean/Legal.lean), valid-map non-refusal and the corrected description of the re-proofs. A successful static check suffices to issue evidence. A rejected check does not prove semantic illegality. Keep projections confined to positions with a preparation rule. P11 implements the two main surface follow-ups, with the limits demonstrated by `gChoice` and the alias cases. When sums arrive, start at a path justified by scope and walk a possibly empty suffix of sole constructors. Never guess the missing alternative of a sum.
* **S10 3 — approve the refactor.** [`bvisit`](../KicsLean/BranchSearch.lean) shares the probe but has two paths to preparation. Compute the post result once in the post case and derive children and refusal from it. Keep the old definition temporarily as a reference and prove equality of the whole returned pair, including refusal order, flags and counts, then lift equality to the loop. Use instrumentation if claiming a runtime saving. A proof of equal pure results cannot establish an evaluation count. Leave budgets unchanged.

## [NEG2](reports/REPORT-NEG2.md) · Projecting answers without losing the question

The [splitting lemma](../KicsLean/Negation.lean) and [projection theorem](../KicsLean/NegProjection.lean) settle the previous review's logical questions constructively. Adopt the `EvidenceOn` vocabulary and keep the `Evidence Γ` abbreviation. Neither theorem supplies an executable negative search.

**P1.** Use `projection_iff` to explain disjointness, and require registered `AnswersSound` against an independently stated invariant source. The converse constructs *some* separating proposition by taking the positive relation itself. That proves separation alone cannot identify the intended meaning. Likewise `project_covers_self` is a useful identity, never a coverage certificate for an independently specified predicate. For D43 also require production of the requested **evidence**. A proof of ¬G can be sound as a proposition without being a success of the declared negative rules.

**P2.** Factor root extraction, whole-subtree agreement and merge into a small lower-level module independent of search. Keep the constructive membership implementation and axiom checks. Qualify “with no condition”. Two inputs admissible for the same typing context can be combined without an extra compatibility premise. Arbitrary domains A need not be closed under this operation. For A requiring x = y, merging x from (0,0) and y from (1,1) violates A. This is precisely the kind of domain a constraint store supplies. Require a closure proof or re-establish the joint constraints for the merge. Keep `Public A X` as extendibility.

**P3.** Attach polarity and public inputs to the query, and include the result observation as an explicit index or through public roots with an observation map. A computed result need not have a single root. Share a stage and valuation across all readers of one success, or prove transport to a common stage. Independent projected answers may use different stages. Do not force two searches of opposite signs to terminate at the same fuel.

A useful next theorem relates candidates to a relation **at a fixed public assignment**. Imagine a query returning its free bit x and a faulty implementation returning its complement. Both closed result sets are {0,1}. The [`SourceLevelA`](../Cleap/Bridge/Statement.lean) equivalence after existentially hiding x cannot distinguish them. The public graph can. Use that mutant to test the bridge from P11 to NEG2, and derive the existing closed theorem by hiding inputs. Keep private choice paths out of that graph.

**P4.** Keep existential projection for each answer. To complement a source existential, first prove universal exclusion of positive witnesses, or the required family of negative evidence for a strong dual. Certify a public residual such as x = 0 for ¬∃y : Nat, x = succ y. Permit fresh implementation witnesses for the residual itself. Only the original quantified witness must disappear from the public condition. Where elimination is incomplete, permit a sound partial answer with an explicit coverage gap. Test delayed disequality after aliasing both fields. Neither unresolved nor cut counts as negative evidence.

## [V10](reports/REPORT-V10.md) · Which support should the language require?

**Choose P3(a), reachable support, as the general rule.** Keep `TailFail` as a useful invariant of the present emitter and as a conversion for existing proofs. Apply the L23 thought experiment. Starting with a selector whose index type is `Fin ars.length`, would out-of-range alternatives ever appear in the support obligation? No. Two alternative functions equal on every legal selection should impose the same read obligations. `tailT_no_read_set` shows how much the representation can otherwise cost, even at fixed fuel. The example is hand-built. For present generated terms satisfying `TailFail`, [`supp_iff_suppR`](../Cleap/Bridge/ReachSupp.lean) explains why the two routes agree.

The migration has a subtlety. `Supp.toR` converts a **supplied** premise. A step that must work for **every environment** with reachable support is being asked for more than one required to work only on environments with full support. Check the direction at every higher-order premise. Do not infer automatic compatibility of old completeness proofs from the pointwise implication. Prove reachable environment agreement first, then the actual step consumer in `iterS_cmp`, then the recursion theorem. Use the conversion under proved tail invariants while migrating. Aim for one public support discipline. Here “reachable” means in range, without attempting to solve global path feasibility.

**P1, P4 and P5.** Record the generated lift equation with its exact shape restrictions. One shared recursive result and two syntactic calls have different supply layouts. Reject the second shape until modelled. Keep reusable rules in library modules. Index reads by term, fuel and supply as [`wT`](../Cleap/Bridge/ReadSetTerm.lean) does. Generalise the step support premise beyond the worked example before dispatching automatically. A numeral's depth contributes even at fixed fuel. Keep private scrutinee roots and allocating base cases explicit limits.

**P2.** Adopt strict suffix delegation and innermost typing with two additional checks in the generated proof.

1. [`Regions.check`](../Cleap/Bridge/Regions.lean) checks unique owners and pairwise clashes. A singleton entry naming a nonexistent parent passes those checks. Even a self-parent on a singleton is never compared with another entry. This does not invalidate the clash theorem. If links are to certify allocation ancestry, separately check that each declared parent exists, strictly contains the child and corresponds to the actual call. Strict descent then excludes cycles.
2. `typed_every_fuel` concludes `isSome`. Prove the actual site gets the intended sort and owner and that a parent never allocates in a delegated child's region. Equal sorts can conceal a collision. Generalise the finite three-level layout test by induction or prove a symbolic region invariant covering every depth. A fixed typing context must keep earlier site meanings when more recursion becomes visible.

## [E5](reports/REPORT-E5.md) · What the audit can certify

Adopt proposals 1–5 with the following priorities.

* **Close gate coverage first.** Compare expected and actually checked pairs of audit kind and declaration name. A job importing a `gateDeclExt` name has not necessarily run the gate check on it. A single gate audit over the main environment is reasonable now. Include the separate-module rule and a negative test that omits the gate job while retaining the imports.
* **Record generated inductives explicitly.** Give `generatedTypeExt` a type-specific check covering the inductive group, constructors, recursors and safety, with clear treatment of Lean auxiliaries. Keep the [entry-point fixtures](../Audit/Registration.lean) independent of those records. E5.1b closed the known `instLifted` omission. A passing fixture per command still samples its paths. Add one for the new joint claims route, since extending an existing command need not add an entry point.
* **Keep both owner checks.** Scan exported and scoped instances across environments and check what each proof actually selected. A section-local test instance and a low-priority export have different effects on clients. Document required capabilities as suggested under V9.
* **Classify by use.** The investigation of eleven imports vindicates the distinction between absence of constant references and absence of dependencies. Only PairUnify became reusable. Commands and registrations matter. The five dependencies moved into [Witnesses](../Cleap/Source/Witnesses.lean) are a sound reason for the split. For the later namespace change enumerate literal generator references as well as fixture outputs.
* **Keep the versioned decoder.** Bind names to roles, then reconstruct from independent registrations. A well-typed interchange of two arguments states a different proposition unless they are definitionally equal. No decoder reading that statement alone can know the caller's intent. Retain the separate probe provenance policy.

The [memoised structural walk](../Cleap/Meta/Audit.lean) makes a single job reasonable again. Keep the comparison with fresh walks in both orders. Preserve the distinction between facts about a constant and results relative to a fixed scope. Reusing the latter across a changed inventory or generated set would invalidate the optimisation.

## Order for the next design round

1. Update the status ledger. Close the claims-command gap using the registered hand proof, and cover the new route in E5's audit. Gate coverage can proceed independently.
2. Finish the free-product and joint guard rules. Close P11.6 in an ordinary client, then automate the explicit match cases. Keep direct projection unification a separate change.
3. Connect the candidate relation to NEG2 with a fixed public input and an observed output before relying on closed-query results for negation or capsules. Proceed with residual disequality using this contract.
4. Develop reachable environment support and region ownership proofs alongside that work. Keep the binding-search migration and mechanical rename separate from semantic changes.

The acceptance criterion is a short client that can ask what every answer means, which answers are covered and under which assumptions, without proving a query-specific lemma or exposing the solver's private allocation choices.
