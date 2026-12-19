# CLeaP design review through V11 and the V13 proposal

Review of [main at 5c77c96](https://github.com/trbarbour/cleap/tree/5c77c9628d692001c53d078701798c100ec980ec) through #212, following [#203](https://github.com/trbarbour/cleap/pull/203). I reviewed [#207](https://github.com/trbarbour/cleap/pull/207) separately at [3064c76](https://github.com/trbarbour/cleap/tree/3064c76acf1c48f5ce5a07ba2c5c9eddfe65d484). This is a source and proof review. I did not run an independent Lean build. The counterexamples proposed below are deductions from the definitions, not additional kernel-checked tests.

## Judgement

**Close P11.6 for the stated fragment.** The product example now has a generated joint source theorem and generated correctness at two schedules. The client checks the dependency on the new theorem and the absence of its hand-written predecessors. This is substantially stronger evidence than comparing theorem statements.

**Make the next milestone a public product with both positive and negative requests.** G2 can describe a relation at a fixed numerical input. V11 can return a constrained pair. NEG3 can distinguish coverage of negative rules from logical completeness. Joining these three developments will test whether CLeaP preserves the user's question through generation, search and presentation.

Two boundaries deserve attention before generalising.

* A certified negative result in the display API currently has a weaker meaning than a success of the declared negative rules. Fix that before presenting the display as a source of strong negative answers.
* V13 greatly improves allocation checks. A successful summary instantiation still does not guarantee a well-formed ownership table. There is a concrete reason the stronger theorem is missing. Keep the current scope of the claims and require the additional check before consuming a table.

## [NEG3](reports/REPORT-NEG3.md) · Which negative answer has been proved?

Adopt proposals 1–3. [`Spec` and `Run`](../KicsLean/Complement.lean) correctly tie the two signs to one domain, public interface, observation predicate and graph. The three claims have different owners. Negative soundness and coverage of the declared rules concern a particular run. Refutation completeness concerns the specification. Keeping the last one separate is essential to constructive open-world programming.

The [checked arithmetic example](../Cleap/Bridge/NEG3Complement.lean) proves complements for unary natural-number bounds, including the empty complement of x ≥ 0. It is a checked procedure for that language. It leaves general linear stores, private-variable elimination, and generated negative search open. Require a meaning-preservation lemma from the actual runtime atom and its decoder to this small language before using it to certify runtime answers. In particular, preserve the natural-number domain when translating signed coefficients and constants.

### A gap between the display and declared evidence

`Valid S false res` requires a full result, an allowed observation, and a proof that satisfaction implies ¬G. `Display.resultsSound` delivers exactly that signed graph guarantee. `NegSound` instead requires satisfaction to imply E⁻. The latter implies ¬G, but the converse is a separate claim. This matters even with no search involved.

Take NEG3's own `openSpec`. Its domain and observation condition are true, and G and E⁻ are both constantly false. Construct one full result at unit with `sat := fun _ => True`. It passes negative `Valid` because ¬False holds. It can therefore occur in a valid negative display with empty diagnostics and remainder. Its run fails `NegSound` at every valuation, since it would have to prove False. This does not invalidate a theorem. It shows why the word “certified” needs a precise object.

**Keep the current statement as graph validity. Add a stronger validity predicate for evidence returned by the language.** For the negative request require E⁻ on every satisfying model in the domain. Prove that an evidence-valid display yields `NegSound`, then derive the existing graph guarantee. Allow upgrading graph validity under `RefComplete` via `public_of_mem`. Retain direct graph refutations as useful, separately labelled proofs. Test the example above and a successful upgrade for x ≤ 3. Also keep satisfiability separate. A residual whose condition is false is vacuously valid and supplies no witness.

### What exactness and absence mean

`ExactSplit` says that at least one run answers each allowed observation at each public input. It needs positive and negative soundness to give exclusion. Package the three together when describing an exact decision to a user. They imply G ∨ ¬G pointwise in `Prop`. They do not extract a terminating executable decider from that proof. `IsComplement.decides` already takes a decision as a premise. A name such as `graph_or_answer_of_decidable` would make that direction clearer. For the bounds example the executable operation is `Lin.compl`.

**Adopt the separate request in proposal 4, but remove the requirement that every proof of absence use an exhaustive snapshot.** The semantic obligation is to exclude every allowed result at that fixed input, with all private alternatives accounted for. An exhaustive snapshot plus the appropriate coverage and exclusion proofs is one implementation. A source inversion, induction or a checked contradiction can establish the same fact without enumeration. For example, a guard requiring x ≥ 1 and x ≤ 0 precludes every output even if the body contains an unbounded generator. Requiring the generator to finish would make the implementation dictate the logic.

Keep the open-world qualification. A proof of absence counts as declared evidence only via an authorised rule of the absence specification. An empty search covering merely the *declared positive rules* cannot by itself refute G. Nor does excluding (2,4) for `succFree` exclude its actual result (2,3). `Spec.noResult` correctly makes existence the positive proposition of a new unit-valued specification.

**Proposal 5.** Migrate the claims when a negative request exists. In the meantime [the registry](../Cleap/Meta/NegClaim.lean) keys rows by specification and kind. Two different runs of the same specification can supply soundness and coverage. The strong implication from coverage and refutation completeness is valid for the covering run. It says nothing about soundness of that run if the soundness row came from the other one. Print the run with each run-specific claim, check run identity before bundling, and keep `RefComplete` at specification level. Use `probeRun` and `negRun` for a mixed-registration test. A second test should register the same claim kind from conflicting imports.

## [G2](reports/REPORT-G2.md) · Names and the meaning of an open query

Adopt the four proposals with two interface refinements. The [decoded graph](../Cleap/Bridge/Graph.lean) has the right shape for users. Soundness accepts a representing valuation that decodes to x. Coverage constructs one with the actual numeral at the root and preserves the late-round and stopping guarantees. Keep the lower-level proof available. A single projected success cannot recover that guarantee.

1. **Make the binder selection data.** Currently the [generator](../Cleap/Bridge/GraphGen.lean) resolves a name in the skeleton, emits `q.opened : OpenAt (source% q) q.body`, and later recovers the index by counting constructors in the proof body. The kernel checks a legal opening. The proposition does not record which name the user requested. A proof through a helper theorem can also have the same type without the expected constructor spine. Store a typed selection of binder positions as data and index the opening judgement by it. Report the source names, positions and mapping to roots. Preserve a check against the skeleton. If names are absent from the source syntax, say explicitly which part of that mapping remains the elaborator's responsibility.
2. **Use a named environment with a deterministic order.** Reordering private leading unknowns should preserve the graph under the proved renaming. Reordering public arguments should give a proved permutation of the environment, never a silent coordinate swap. The present implementation selects one numerical binder. Test two same-typed inputs with a nonsymmetric relation and a private unknown between them. Mutating only the chosen index while leaving the displayed name unchanged should fail. For unread inputs, derive an unused typed root from allocation data or accept a logical input with a proof of independence. The current search over 64 singleton paths is a generator limit, not a limit on constant relations.

The [dependency tests](../Cleap/Bridge/G2Query.lean) for deriving closed claims from open ones are the right tests. Finish the resource-only route for atom-free programs. Separate construction of the open completeness proof from the schedule step using it. A proof of `noAtom` for the same program can then remove the solver premise where the discovery theorem permits it. Keep a negative control with an actual atom. Preserve the closed-only route for unsupported openings.

Keep cuts as events beside results. The successful sibling and the zero-node examples demonstrate both directions. Preserve the successful answer and withhold the exhaustive conclusion. Add locations only when a consumer needs them, from the visit or remaining frontier. Do not infer a branch location from a round flag.

## [B8](reports/REPORT-B8.md) and [V11](reports/REPORT-V11.md) · What is now automatic

The [client](../Cleap/Bridge/B8Client.lean) imports the [query and reference proofs](../Cleap/Bridge/P11Query.lean), generates `qa.sourceA` with `#logic_pair_source`, then obtains certification, soundness, coverage and correctness through `#logic_derive_claims`. The dependency check excludes the four old hand claims and confirms that coverage reaches the generated source theorem. The second schedule and the refusal without leaf progress test different aspects of the result. Keep both. A small standalone example with the query and commands, importing no comparison proofs, would now make a good first page for users.

**B8 proposals.** Rebuild the required statement at use, as [the joint route](../Cleap/Meta/PairGen.lean) does. A local instance changes what a client requests. It cannot retrospectively change the theorem Lean already checked. In the [diamond test](../Cleap/Bridge/B8Diamond.lean) the mismatch is real even though the encodings agree extensionally. A deliberate transport theorem is the right way to cross that boundary.

Do not reverse E7 by resurrecting a general snapshot of instance names. Compare the old argument expressions in the registered theorem type with the freshly elaborated arguments and show both on mismatch. If a role cannot be recovered, store just that role with its origin for diagnostics. Keep the independent expected statement authoritative. Split the elaborator into resolution, validation and emission by claim, preserving atomic rollback on conflicts. A missing schedule fact should still permit independent claims. Test a failure after the first attempted emission as well as an initial conflict.

**V11 proposals.** Adopt [`env_core`](../Cleap/Bridge/PairEnvJoint.lean) as the common theorem parameterised by guard and result meanings. The soundness and realisation premises still give it semantic content. Describe it as independent of the choice between binding and joint semantics. Its present `Completes` conclusion existentially chooses a final valuation. This is exactly what the closed theorem needs. For a public graph require the final valuation to agree with the initial one on the public environment, and require the initial realisation to respect the supplied input. Do this before admitting private extensions. The current valuation-preserving cases can discharge the extra condition directly.

Extend the atom reader by induction on the operand list with a single shared valuation, retaining the distinction between the key equation and truth dependencies. Test repeated fields, two different fields, opposite coefficients and zero coefficients. Preserve the source demand even if the solver later cancels a term. Generalise field decoding through the owner's laws where available. A type whose holes realise all values need not support arithmetic. Rename `HoleScalar` along with the next planned name migration to describe realisation, not scalarity.

The [V11 tests](../Cleap/Bridge/V11Tests.lean) pin the matched aliases as refusals. They need a choice or match rule and field binding. Nested product realisation is reusable even though the emitter's public fragment remains narrower. The positive diagonal test for (p,p) ran, the proposed scratch mutation did not. Add a permanent mutant returning (p,q) for an independent q and exhibit a non-diagonal represented result. This tests the semantic failure even if a later emitter fails at a different lemma.

## [V13 in #207](https://github.com/trbarbour/cleap/blob/3064c76acf1c48f5ce5a07ba2c5c9eddfe65d484/doc/reports/REPORT-V13.md) · A sharing identity and a table are different proofs

**I support merging the scoped work once integration checks pass.** It addresses the specific problem from V12. Looking only at the inlined equation had lost the distinction between two independent calls and two reads of one bound call. The [generator check](https://github.com/trbarbour/cleap/blob/3064c76acf1c48f5ce5a07ba2c5c9eddfe65d484/Cleap/Meta/PairTarget.lean) now looks before that inlining. Keep the conservative refusals. The wider summary walker in [V10Tests](https://github.com/trbarbour/cleap/blob/3064c76acf1c48f5ce5a07ba2c5c9eddfe65d484/Cleap/Bridge/V10Tests.lean) is a test instrument. Its entire acceptance policy has not become a production generator guarantee.

**P1–P3.** Accept occurrence in `G.eq_def` as a local identity for the recognised lift. A preorder number need not survive a rewrite or identify a dynamic invocation on its own. Compose with the invocation path, and retain an explicit origin correspondence across transformations. The long list of cases involving aliases and closures is evidence for eventually emitting identities with the lift and checking the resulting summary against the equation. Keep an allocation distinct from delegation even when the edges coincide.

[`recLS_covers`](https://github.com/trbarbour/cleap/blob/3064c76acf1c48f5ce5a07ba2c5c9eddfe65d484/Cleap/Bridge/Regions.lean) bounds where exposed sites can occur, allowing input and base sites. That implication survives adding unused permitted sites. By itself it establishes neither uniqueness of origins nor exact use of each site. Retain the lift equation, identity checks, root and edge checks, parent validity, and `SortGoal` as distinct obligations. In particular `exactCheck` checks edges and roots. It does not call `check`.

### P4 · A counterexample to the tempting strengthening of I4

Keep caller coordinates for closures and relative coordinates for ordinary named callees. The following variant of the existing T5 fixture illustrates why F5's missing theorem needs a design decision.

1. Keep `hoSum` unchanged. It delegates region `[0]` to k and allocates locally at `[1]`.
2. In `hoGood`, change the callback's sole allocation path from `[0,0]` to `[0]`, retaining its local identity `[0]`.
3. The suffix test in `instUse` permits equality. The extended child identity is properly inside the delegation by identity prefix. The corresponding arm of `pairFault` also permits equal paths. The unrelated allocation at `[1]` is disjoint. Thus the definitions admit this instantiation.
4. In `flatTable` the delegated parent and its child now both have suffix `[0] ++ s`. The table's `strictlyContains` requires a strictly longer suffix. The table fails `check` even though its only root is the caller and the summary passes `identCheck`.

This is consistent with `instantiate_exact` as stated. Add the case as a computed Lean test. Until the representation is settled, check the constructed table before use and refuse this shape explicitly. If a callee is allowed to allocate at the very root it receives, I favour recording use of the delegated root on that owner, without creating a second owner of the same region. Otherwise require proper descent when constructing child entries. Keep strict nesting between distinct owners. Also canonicalise repeated identical uses before assigning one owner per list entry, or require unique identities as an input invariant.

For higher-order composition, a summary found in a list is data. Its connection to the actual closure needs evidence. Require a unique binding for each callee and a checked relation between the callee and its summary, including captured supply. Treat `resolved` as the result of a validated instantiation, not authority supplied by a raw tag. A one-level composition proof can then reuse a callee theorem quantified over all supplies without unfolding recursion.

The revised `recCallFault` and `mutHelper` test are useful. The production check for a callback passed to an unmodelled consumer tests `a'.isLambda` after removing metadata. The test walker has a broader type-based check. Add a differential test with a function-valued argument behind a wrapper or partial application, as well as the explicit lambda. Require refusal or a checked explanation that the value is a shared result. This is a test recommendation, not a demonstrated acceptance by the complete generator.

## [P13](reports/REPORT-P13.md) · State the invariant at the point where a value is shared

Adopt the three proposals. [`keyCons_mk_iff`](../Cleap/Std/ProdDemand.lean) gives the exact criterion for the static lists at fixed σ. Each field is internally consistent and common keys agree on the atom. Independent supply regions and repeated reads of one consistent field are sufficient ways of meeting it. Neither characterises all legal sharing. These lists can also include posts the probe never reaches. Keep K4 open until there is a theorem about the emitted fragment.

Use [`KeyS.bind`](../KicsLean/KeyShape.lean) at the binding that introduces a guarded argument. Prove the producer consistent once, extend the frame by its posts and check the consumers under that frame with fresh regions for their own work. For `(g, post1 g)`, disjointness is between the producer's allocation region and the callee's **new** sites. Demanding disjointness between the two complete field footprints would lose the very sharing being proved. Keep [both current missing-capability cases](../Cleap/Bridge/P12Tests.lean) as positive tests after the change. Add a callee that reads the same parameter twice, two independent evaluations of the producer, and the raw conflicting-payload control.

The useful connection to V13 is ownership of the producer before inlining. Distinct origins justify disjointness. One shared origin still needs a proof that the payload is stable at the fixed valuation. The same guard syntax inside two invocations with different environments cannot supply that proof on its own. Record the distinction in the generator's correctness argument. Correct the brief's tactic location to `Cleap/Meta/MonoTac.lean`. The literal continuation case already works.

## [S12](reports/REPORT-S12.md) · Close the visit change

Adopt the D36 wording. [`bdecide`](../KicsLean/BranchSearch.lean) supplies children and refusal together to the reference and [pruned](../KicsLean/BranchPrune.lean) visits and the two instrumented paths. The [pruning and zero-credit tests](../Cleap/Bridge/S12Tests.lean) exercise the observable distinctions. Retain the visit equations as the proof interface. They justify preservation of outcomes, counters and budgets without making claims about compiled evaluation counts.

Unify `kept` and `keptP` opportunistically. [DeliveryPolicy](../KicsLean/DeliveryPolicy.lean) imports [BranchDelivery](../KicsLean/BranchDelivery.lean). Move only the common policy-parametric definition to the lower layer if its dependencies permit it, then specialise for a fixed slice. An equality lemma in the upper layer suffices if moving the definition would create a cycle. This does not warrant a separate performance project.

## [E7](reports/REPORT-E7.md) · Trust and recovery

Accept all four proposals. Keep expected, examined and met distinct. The gate verdict comes from the job's pinned output. Retain the clean ordinary job and a deliberately failing bypass fixture. The [type audit](../Audit/Types.lean) now checks group uniformity and distinguishes proof-like constants from those capable of computing data. Keep the latter on the strict profile even if the current count in predicate groups is zero. Keep the scope memo local to the environment and inventory. Retire the old selection snapshot as discussed under B8.

Two follow-ups deserve priority.

* [The provider check](../Audit/Contract.lean) conservatively treats hypotheses as compatible. That is a sensible policy. The declared pair test is symmetric. An exemption documents overlap, but does not prove direction of specialisation, actual instance selection or agreement of results. For each intentional exception require distinct providers, a reason, a minimal client that selects the intended provider and a combined-import test. Where executable operations differ, require an explicit choice or a preservation theorem.
* E7 F2's recovered declaration is a reason to test failure paths of all multi-declaration generators. A caught kernel error may leave a recovery axiom even when the command returns normally. Restore the environment and registration state on failure. Inject an error after one successful declaration and check that no declaration, recovery axiom, claim slot, origin or audit record survives. Then retry under the same names. Keep the independent axiom scan as a second check. A command deliberately emitting partial evidence should validate each successful claim before committing it.

## Next acceptance test

Use the existing guarded product query with p public. At input (k,j), the graph should hold exactly for output (k,j) when k ≥ 1. Require the following claims, keeping their hypotheses visible.

1. Every represented result at that input is the same pair, and coverage preserves the input through the late-round and stopping statements.
2. At input (2,7), output (2,8) is excluded even though it satisfies the guard. Output (2,7) is present. A complement of the guard alone is therefore not the complement of the graph.
3. At input (0,7), no output exists. Derive that from the failed guard. If reported as strong negative evidence, identify the rule of the separate absence specification that licenses it.
4. Replace the returned pair by a separately allocated pair constrained in the same way. The closed result set can stay unchanged. The public theorem must fail, with a concrete off-diagonal input and output.
5. Repeat with two named inputs and a reordered private binder. Keep a version with an open negative rule set that deliberately leaves a gap. The display must distinguish an excluded observation, a certified negative answer and an unanswered request.

This example is small enough to serve as a language tutorial. It also forces the next implementation to preserve input identity, handle output equality and state exactly how much negative information the program supplies.
