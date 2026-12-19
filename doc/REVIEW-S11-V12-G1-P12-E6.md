# CLeaP design review through E6

[Revision 0f1e99c](https://github.com/trbarbour/cleap/tree/0f1e99c4fcf64dbacac39eb2835516964d16c65d) · 19 December 2026 · #196–202 following [#195](https://github.com/trbarbour/cleap/pull/195)

I compared the five new reports with the Lean definitions, proof statements, generator paths and tests. [CI passed on this revision](https://github.com/trbarbour/cleap/actions/runs/50512869513). I did not independently rebuild it. This document advises the next design round and leaves the decisions and implementation unchanged.

## Judgement

**Make the public graph the primary specification for an open query.** The most consequential result this round is the [Boolean mutant](../Cleap/Bridge/G1Mutant.lean). Returning a free bit and returning its complement give exactly the same closed observations. Even a perfect implementation of the closed specification could give the wrong answer at every input. G1 distinguishes them, including by producing actual counterexamples from search. This is the right basis for a language in which the user can leave variables free, supply values later, or ask a relation in several directions.

There are two priorities. Finish the product client promised by P11.6. Before implementing NEG3, decide exactly what is being complemented. The answer to that question determines whether the language retains its open-world interpretation.

| Area | Established at this revision | Remaining boundary |
| --- | --- | --- |
| G1 | Generated public soundness and coverage for the supported one-number-input fragment | Multiple inputs, product graphs and negative search |
| P12 | Generated keys and legality for matched products, including the alias cases | The joint source proofs for `qa` and `m6` are still written by hand |
| V12 | One allocating recursion proof for two notions of support, stronger region checks | General generation of call summaries and their connection to the executing lift |
| S11 | One source-level preparation in the reference visit, with whole-result equality | Pruned execution and associated counter and delivery paths |
| E6 | Audit coverage by kind and name, type audit and owner contracts | Instance coherence and semantic laws still need their own proofs |

## [G1](reports/REPORT-G1.md) · Public values, private witnesses

### 1. Keep whole-subtree agreement internally. Expose a theorem about values.

Accept `CanonOn` for the present proof. Do not weaken NEG2's `Agree` globally. The [source graph](../Cleap/Bridge/Graph.lean) reads a decoded number at a root. The runtime agreement relation also compares values at descendants beyond the arity of that number. A valuation built by `val` fixes those locations. An arbitrary coherent valuation need not. Requiring agreement there explains why a proof that constructs a canonical witness needs the extra hypothesis.

The observation a programmer cares about is simpler. For each input numeral x and total result v derived by the source body at x, there is a representing valuation decoding the public root to x, with the late-round and stopping guarantees. Prove this corollary now. Choose the canonical representative of x, apply `graphCovers_of_cmpAt`, then retain just the decoded equality and representation. Conversely, prove soundness for every represented instance decoding to x. Use two admissible valuations with the same numeral and different out-of-arity children as a regression test. They should give the same source answers. No proof needs to reproduce the unused children.

For more inputs, specify a typed public environment and prove that each allowed environment has a realisation and that the graph factors through decoding. This is weaker than demanding that every runtime reader be invariant under arbitrary changes to descendants. Keep the stronger relation for operations that actually inspect those IDs. A future change to agreement needs a locality proof for each such consumer.

Make the choice of public variables explicit before generalising [the emitter](../Cleap/Bridge/GraphGen.lean). In [`succFree`](../Cleap/Bridge/G1Query.lean) the first free number is public and the second is private. Reordering two independent bindings should not silently change the question. A declaration of the public binders, or a query interface naming them, should determine the mapping to roots. Test renaming and reordering private bindings. Decide explicitly whether a public variable unused in a constant body means an unconstrained input. I recommend yes. A constant relation is useful, and refusing that shape in a proof generator is a limitation of the generator.

### 2. Prove the open claim once and derive the closed claim when justified.

Adopt G1 proposal 2 for supported shapes. Generate `sndAt` and `cmpAt` at the public environment, then derive the closed claims. Preserve a closed-only path for existing fragments. The current command asks for `natOnly`, search evidence and both schedule facts up front. Separate graph formation, soundness and schedule-indexed coverage. Failure to prove leaf progress should not prevent inspecting the independent graph or proving soundness. A product root should use a typed realisation law rather than the scalar `NatOnly` route.

Two details matter when generalising.

* `closed_iff_obs` uses completion of a partial number by `totN` and monotonicity of the body. Hiding a variable in a lazy source term can allow a partial binding. For each new public type prove that the relevant partial bindings admit the required total realisation, or state the restriction. A product of inhabited fields is a good next case. A binding that computes and may fail needs its own argument.
* The examples equating two Lean proofs by `rfl` check that they inhabit definitionally equal propositions. Proof irrelevance makes them poor tests of which derivation the generator used. Check dependencies or the evidence record to establish that the second pairing has really gone away.

Keep the strength of `LateRep` visible. One extension works for every fee slice, with thresholds allowed to vary. The proof of `posCovers_of_graphCovers` picks slice zero and one late witness. The resulting existential statement cannot recover the schedule guarantee. Nor does a witnessed label require printing every instance represented by its residual answer.

### 3. Report cuts without inventing a value.

I would revise G1 proposal 3. A [`Result γ`](../KicsLean/Graph.lean) requires a value of γ. A budget cut can happen before there is any result at all. A zero-node run is the decisive example. Manufacturing a value to attach `Gap.cut` to would make the reporting interface depend on an arbitrary inhabitant of γ.

Keep a value-bearing candidate with an unresolved label where one exists. Represent a cut as a separate run or branch event carrying its cause, stage and available location. A round-level flag is enough until a client needs branch locations. Distinguish fuel exhaustion from a budget cut. Test a round with a witnessed sibling and a cut sibling. The witness remains evidence and the round cannot establish absence. Also preserve the zero-node test with no answers and a visible cut.

### 4. NEG3 needs two different meanings of negative coverage.

This is the main amendment to G1 proposal 4. In the current code `GraphSound` and `GraphCovers` use `q.graph` regardless of `q.sign`. `ResultsSound` applies the sign. The existing positive bridge explicitly requires `q.sign = true`. This is consistent today. Flipping the bit alone cannot give the negative bridge.

Moreover, `graphEvidence.neg` is defined as Lean refutation of the graph. That is an appropriate target for a certified, logically complete complement. D43 allows predicates for which a refutation exists but no negative rule succeeds. Preserve three separate statements at each allowed input ρ and observation v. Write G for the source graph, E⁻ for the independently specified negative evidence and R⁻ for a full projected negative answer.

| Claim | Implication |
| --- | --- |
| The answer implements the declared negative rules, which are sound | R⁻ → E⁻ and E⁻ → ¬G |
| Search covers those rules | E⁻ → R⁻ |
| The rules are logically complete for refutation | ¬G → E⁻ |

The literal dual of `PosCovers` against `graphEvidence` gives ¬G → R⁻. Reserve that stronger claim for domains where it is proved. For an open predicate take G constantly false and give it no rules of either sign. Empty search covers all declared evidence. Requiring the stronger claim would force a negative answer everywhere. Pin this example alongside a decidable arithmetic complement. Use a single specification and public interface with two requests so that positive and negative runs cannot accidentally be checked against different graphs.

**Specify the universe of observations before complementing.** `srcGraph` includes `Total v`. Its negation holds trivially at bottom. A negative search for natural-number answers should not have to produce bottom. Quantify both soundness and coverage over an explicit observation domain, or index the public result by a total decoded value. Test an invalid observation even when the inputs are well typed.

Finally, refuting one result differs from refuting the existence of any result. For `succFree`, at x = 2 the pair (2,4) is outside the graph, yet (2,3) is inside. Hiding the output after finding a nonmember would wrongly refute existence. Likewise, complementing one positive branch does not complement the union. Keep private implementation witnesses existential, prove exclusion of all relevant positive alternatives for a complement, and keep `ClosedUnderGlue` local to proofs that actually merge valuations. The [equal-roots counterexample](../Cleap/Bridge/G1Scratch.lean) shows why an arbitrary constraint domain cannot be assumed closed under that merge.

There is a related distinction in `Gap.incomplete`. Its comment describes a sound residual for some instances. Yet `answersAt` excludes every gapped result and `ResultsSound` imposes no condition on those excluded residuals. The current theorem cannot justify displaying one as a certified partial answer. Separate **validity of an individual residual** from **coverage of the family**. Return proved sufficient alternatives as answers and mark the unexplored remainder separately. For an uncertified residual show only a diagnostic. Test a solver that proves x = 0 sufficient, leaves x = 1 open and also proposes a bogus alternative. The first should survive, the second should remain unknown, and the last should fail validation.

## [P12](reports/REPORT-P12.md) · Typed narrowing and the product milestone

The [alias example](../Cleap/Bridge/P11Alias.lean) now uses generated `m6.keyCons` and `m6.legal`. The typed rule in [ProdLegal](../Cleap/Std/ProdLegal.lean) justifies the newly exposed fields from the scrutinee's type code. It does not license descent through an undecided number. Keep the dead-predecessor control. This is a good resolution of the earlier match problem.

1. **Adopt the scoped demand law.** Record the actual premises, including `ScopeSat σ Γ`, valid branch and holding valuation. [`posts_eq`](../Cleap/Std/ProdGen.lean) equates two static lists given field agreement. `probe_mem_kposts` proves inclusion of actual posts and clashes in the list. Neither promises that every listed post executes.
2. **Keep `LegalHole` separate for now.** [`LegalShape`](../KicsLean/Legal.lean) requires only `NonDet`. [`LegalHole`](../KicsLean/LegalHole.lean) also uses normalisation, semantics and the selected typing instance. Making that law a field would either propagate dependencies to clients that only compose legal terms, or require a carefully quantified law about compatible typing instances. This differs from folding the scoped law into `DemandBound`, which already had the relevant vocabulary. Reconsider at a migration if the minimal typed interface becomes clear. A present constructor in every implementation is evidence for the law, not sufficient reason to enlarge the interface.
3. **Keep the pair rule now.** For a second record owner, factor the positional proof over the field code and index bound. Preserve the type of each field in the continuation. Avoid an untyped intermediate list whose positions must be recovered by convention.
4. **Narrow the proposed non-rejection claim.** [T2](../Cleap/Bridge/P12Tests.lean) refutes key consistency of a raw term. The generated call examples demonstrate disjoint sites. Neither establishes a universal theorem about everything the lifter can emit. An inability to prove a capability does not imply that the term cannot be lifted. State the sufficient condition directly. At a fixed valuation, overlapping keys in the two selected lists must carry identical payloads. Disjoint supply regions imply it for independent calls. A shared let-bound guarded computation used in both fields can satisfy it by sharing one payload. Test both, including when the left side fails before the right is probed. Reserve “never rejects a generated program” for a proven generator invariant.
5. **Literal continuations are a low priority.** Allow a bounded application of the existing typed narrowing lemma when the continuation is syntactically a lambda. Keep a direct raw-term theorem test independent of tactic success. Avoid general unfolding of lifts to make the tactic succeed.

### B8 and V11 remain the next integration work

The [B8](TASK-B8.md) and [V11](TASK-V11.md) briefs match the two outstanding tasks. At this revision [PairGen](../Cleap/Meta/PairGen.lean) still seeks the scalar pairing ingredients and [`qa_sourceA`](../Cleap/Bridge/P11Query.lean) remains manual. Do not infer completion from the presence of an assembled correctness proof or the later step numbers.

* For B8 use the active registration as a lookup and reconstruct its expected proposition independently. Keep the five named checks for diagnostics. Definitional equality of the reconstructed statement handles mathematical identity, while the provenance check handles the selected implementation. A second stored copy of the proposition would add another consistency obligation. Test an instance mismatch as well as the four mismatches in T4. In Lean, a proof equality by `rfl` cannot establish that no hand lemma was used.
* For V11 prove product realisation compositionally. To recurse into nested pairs the reverse direction must recover the parent shape and both child decodings from typing and coherence. Equality of two independently decoded children alone does not supply the parent constructor. Separate a generic dependency lemma for atom evaluation from a proof about the generator's key allocation. Keep K5 as the finish line. Add a later graph test where the **input** pair is fixed and the result returns it under a guard. That is stronger than checking only output correlations.
* **Correct V11 K6 before implementation.** It calls `m7` the contradiction. M7 is satisfiable and has the witness `[2,2]`. M8 adds the contradictory upper bound. Use M6 for sharing, M7 for a successful second post through the alias, and M8 for absence. Pin separate refusals where the fragment does not support them.

## [V12](reports/REPORT-V12.md) · Support, ownership and sharing

Adopt all three proposals. The solution to the higher-order premise is the right one. [`SuppNotion`](../Cleap/Bridge/ReachSupp.lean) names only the two operations used by [the allocating recursion proof](../Cleap/Bridge/AllocRec.lean). A step proved correct assuming full support need not accept an environment justified only by reachable support. Proving the rule once over the common operations avoids that invalid conversion. Keep reachable support as the intended general interface and derive the old statement at full support. Migrate other consumers when a client needs the weaker support assumption. Read sets still depend on term, fuel and supply.

The [region checks](../Cleap/Bridge/Regions.lean) now address missing parents, self-parenting, cycles and non-strict nesting. Strict growth of suffix length gives the mathematical acyclicity argument independently of the diagnostic walk. Keep three claims distinct.

* A table is internally well formed.
* Its parent edges correspond to the supplied call and allocation summary.
* That summary faithfully represents the program's sharing and the intended owner and sort of each exposed site.

The first two do not imply the third. `edgeCheck_ok` proves mutual membership of edge lists. It cannot see a duplicate occurrence or an extra disjoint, parentless entry. For example, add a fresh owner at suffix `[2]` to the three-level table rooted at `[1]`. The new entry has no parent edge, meets no existing region and changes the context at `[2]`. This is harmless if such additional roots are expressly allowed. If the table is meant to be exact, check the permitted root set too. `typed_every_fuel` identifies the innermost table entry's sort. The obligation that it is the sort required by the program remains per instance.

The [test walker](../Cleap/Bridge/V10Tests.lean) deduplicates by supply. That is appropriate for repeated appearances of the one call in `addTwo` after inlining. It cannot independently prove that two originally distinct calls were entitled to use the same supply. Retain a sharing identity from before inlining or a proof relating the emitted equation to the source binding. Mutate two independent calls to use one supply and require rejection even if the summary after deduplication is unchanged. Conversely a genuinely shared call must still pass. This is the same distinction as P12's independent calls versus repeated reads of one guard.

For higher-order calls prefer a checked summary supplied at instantiation. Distinguish a transfer to a callee from a local allocation. Describe what subregion is delegated and what remains available to the caller. Use the model to prove the summary for supported recursion shapes. Keep the present explicit refusal for unknown callees. The finite layout example and walker in the tests do not yet constitute a general generator proof.

## [S11](reports/REPORT-S11.md) · Extend the refactor to the pruned engine

Yes to both proposals. State D36 precisely in the interim. [`bvisit`](../KicsLean/BranchSearch.lean) branches on one prepared result. [`pvisit`](../KicsLean/BranchPrune.lean) still reaches preparation through both child formation and refusal recording. Agreement follows from the pure definition. No timing conclusion follows from the equality proof.

Factor the part that decides children and refusal so the two visits cannot gradually acquire different post rules. Keep pruning, credit splitting and accounting outside that shared operation. Prove `pvisit_eq` for the entire output, including residual credits, calls and spent counters. Exercise a post that opens a path and is then pruned, a refusal with an existing refusal list, and zero available credit. Check [Counters](../KicsLean/Counters.lean) and [BranchDelivery](../KicsLean/BranchDelivery.lean) for paths that recompute children while also calling the visit. Changing the visit alone cannot guarantee one evaluation across a larger instrumented operation. Leave the cost policy alone unless measurement motivates a change.

## [E6](reports/REPORT-E6.md) · Audit coverage and the limits of owner contracts

**Status correction.** The report's opening and acceptance table quote 2,115 declarations and 7,006 proofs. The merged [AuditAll](../Cleap/Bridge/AuditAll.lean) pins **2,158 declarations, 7,440 proofs and 72 generated types**. [AuditGates](../Cleap/Bridge/AuditGates.lean) pins six declared gates and three deliberate bypasses. P12 also removed the scoped demand mixin still mentioned in E6 F7. The merged [contract table](../Cleap/Std/Contract.lean) already reflects this. Use the revision and pins when publishing counts.

**Proposals 1, 2 and 5.** Adopt the two-way comparison by kind and name in [Coverage](../Audit/Coverage.lean), the separate audit of generated types and the independent registration fixtures. Move the bypass examples into a fixture and require an empty bypass list in the ordinary job. Keep a negative test proving that the fixture still triggers detection. Name three states in the design. A declaration was expected, a command reports examining it, and its verdict met policy. For gates the last step relies on the pinned output. A recorded visit alone cannot certify acceptance.

Keep the job record with its stated trust assumptions. A source scan for writers helps catch accidental misuse. Its authority does not come from the Lean kernel. If independent assurance is needed, run the checks in the coverage process over the same loaded snapshot, replacing duplicated work where possible. No reason to design a certificate language now.

**Proposal 3.** Accept the proof profile for generated predicates with a precise qualification. A predicate family is a declaration whose applications are propositions. Its indices can mention instances containing proofs. That explains the dependencies E6 found without granting permission for arbitrary executable helpers to depend on classical choice. Keep data types and computational definitions on their existing strict policy. [`groupOf`](../Audit/Types.lean) classifies a mutual group from the first recorded member it visits. Check that every member has the same classification, or establish why the generator guarantees this, before extending the set of emitted inductives. Pin the profile of any auxiliary that can compute data independently of an erased proof. No violation in the present groups is alleged.

**Memoisation.** The present [audit loop](../Cleap/Meta/Audit.lean) already creates a fresh scope memo outside the per-name loop. Keep it local to a fixed environment, generated set and library inventory. A 64-bit hash alone cannot justify the comment that different scopes never share results. If sharing across runs becomes useful, check exact identity once at the scope boundary and allocate a fresh memo on change. There is no need to compare thousands of names per constant.

**Proposals 4 and 6.** Retain [the contract checks](../Audit/Contract.lean) and remove the duplicate global `TypedShape` instance. Keep [ProdInst](../Cleap/Std/ProdInst.lean)'s instance beside `TermTyping` and remove the identical one in [ProdGen](../Cleap/Std/ProdGen.lean). Both currently give the same four constructor proofs. This is a provenance and maintenance issue. Test synthesis in minimal and combined imports after removal. C6 checks whether a class belongs to multiple rows. It does not detect two providers in one row. Add a targeted duplicate-provider check for the same normalised instance head and overlapping hypotheses, with explicit treatment of intentional specialisations.

Use `selectedInstExt` in a client regression check if keeping it. Compare the recorded selections with those obtained in the combined client and report drift by class. Distinguish a changed default today from a change in what an already elaborated proof used. If provenance matters, record the actual instance arguments by role at elaboration. A flat list of constants alone cannot reconstruct that mapping. Retire the unused record if no such consumer is adopted.

Keep the distinction between a missing required capability and an unsupported operation. The current reference connection supplies unification and conservation for some lifts. That is a construction technique, not a mathematical prerequisite for either property. A future direct implementation should be admissible on its own proofs. Likewise, existence of a projection name in a contract cannot establish its meaning. Require typed examples instantiating its laws. The derived structure `Pt` is a useful measure of missing generalisation, not a target to which the product should be reduced.

## Recommended order

1. Correct the V11 test names and status ledger. Finish B8, then V11 in an ordinary client. Remove the duplicate product instance and isolate the bypass tests independently.
2. Specify the public domain, valid outputs, declared evidence and coverage implications before NEG3. Test the open predicate without rules, the invalid output, a partial complement and a cut beside a successful sibling.
3. Derive closed claims from public claims for the supported fragment. Extend to one public product and then multiple named inputs. Use the fixed-input product example to connect the two main lines of work.
4. Carry the S11 equality through pruning. Extend V12 from checked tables to generated summaries before relying on it for new allocating recursion shapes.

The important standard for the next round is that every reported success can be read as a statement about the user's named inputs and observed result. The same interface must make it clear which failures are proved and which questions the search left open.
