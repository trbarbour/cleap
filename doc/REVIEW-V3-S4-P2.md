# CLeaP design review of V3, S4 and P2

[Reviewed revision d6e8750](https://github.com/trbarbour/cleap/tree/d6e8750b6201af3837e6e7f1201d64b4965bf47d) · [Previous review](REVIEW-B2-P1-U1.md)

**Mark Q26 proved for T6. Keep the general fragment open.** The project has now taken a specified source observation through a finite derivation to an actual scheduled run, without assuming a successful search. The next challenge is to generate evidence that this route works for a family of programs whose successful fuel is unknown in advance.

I reviewed the design round in #125 and implementations in #126–130 against [DESIGN](DESIGN.md), the reports, Lean statements, proofs and regression cases. [CI passed on this revision](https://github.com/trbarbour/cleap/actions/runs/50217315064). I did not rebuild locally. The suggested theorems and tests below are prospective.

| Area | Established | Decision |
| --- | --- | --- |
| [V3](reports/REPORT-V3.md), #126 | A refining let rule, a genuine counterexample to fixed fuel and joint observation of a shared choice | Adopt the rule and generate monotonicity. Separate support at a given fuel from stability of names across fuels. |
| [S4](reports/REPORT-S4.md), #127 and #129 | Exact stores for valid branches, finite derivation under explicit premises, T6 coverage, empty-log support and stream certificates | Generate evidence for safe posts separately. Make coverage and certification independently available. |
| [P2](reports/REPORT-P2.md), #128 and #130 | One product owner, scoped conservation for free pairs with scalar results and better evidence diagnostics | Keep the owner. Extend scalar clients first. Specify the observation of a pair before adding its result instances. |

## 1. S4 changes the public guarantee

### Q26 and L19

[The T6 proof](../Cleap/Bridge/T6Run.lean#L59-L120) starts with either source observation, obtains a valuation through the joint pairing, derives at fuel zero and preserves the observation through all sufficiently late reference rounds. With stopping enabled, the earlier exhaustive snapshot is an allowed alternative. The threshold can depend on the observation. The theorem concerns the pair-valued specification `t6pS` and a scalar program with an observed root. It does not require a semantics for generated pair results.

This resolves the main question in the previous review. One residual candidate can cover both `(1,0)` and `(2,1)` even when its returned model exhibits only the first. The two valuations have different jobs. Equating them in a future interface would impose enumeration on a residual-answer system.

Two details deserve precise status in DESIGN.

- [The store theorem](../KicsLean/StoreBuilt.lean#L328-L368) discharges construction for a valid branch's own log columns. The proof tolerates cycles. A holding valuation supplies a model separately. An unresolved candidate therefore need not signal a store-construction failure. Keep defensive handling for unchecked inputs. The [any-log corollaries](../KicsLean/StoreBuilt.lean#L467-L526) remove the nonempty-log obligation for this route through N3–N5.
- [T6's checks](../Cleap/Bridge/T6Run.lean#L125-L185) have several strengths. The stage table is finite. The mutant exclusion is universal over stages for the mutant at `(1,0)`. The store check tests two completions of `(2,0)`. Add the symmetric theorem that **no candidate of the original program at any stage covers (2,0)**, by `searchP_sound` and `t6_joint`, mirroring `t6M2_not_covered`. This removes any dependence of that regression on which private-column values the test happens to try.

### D39 · Accept the fourth premise, keep it separate

The brief's original assumptions were insufficient. [K9](../Cleap/Tests/Derive.lean#L61-L86) is especially useful. Two true atoms can share a key, disagree in payload and cause refusal even though evaluation succeeds. Likewise, numeric truth under one valuation does not give the search permission to access a field at the point of posting.

**Keep `Good` and `Typed` as they are.** Generate separate evidence for the two obligations in [no_refusal](../KicsLean/Derive.lean#L555-L590), and bundle it where discovery needs both. This lets programs that lack discovery evidence retain their existing capabilities. It also avoids making root-only operands a permanent restriction on CLP.

1. **Generate pathwise `KeyCons`.** At a choice, prove each alternative under its selecting decision. At sequential composition, also prove that keys occurring in both parts agree on the selected path. Fresh disjoint supplies suffice for independent allocations. For a shared computation, preserve the original key and prove agreement of repeated posts. A rule checking each child in isolation would admit K9. Keep K8 as the positive repeated-key case.
2. **Generate `RootRefs` for the current restricted fragment.** A type-correct numeric operand alone does not prove root provenance. [The lifter](../Cleap/Meta/Lift.lean#L566-L585) lifts the operand expression and [linK](../KicsLean/AtomGuard.lean#L33-L54) preserves whichever hole ID it receives. Test a predecessor obtained by matching a free successor, then passed to a helper posting a numeric atom. The generator should either establish a valid field access or explain why it cannot issue the discovery proof. I have not established a failing generated query here.
3. **For fields, prove legality at the posting branch.** Generalise the reference premise to require `refsOK` for posts reached under the derivation invariant. Keep `RootRefs` as a sufficient lemma. A parent alias and an opened constructor are different facts. Canonicalising the parent can locate the decision, but does not manufacture one. Prove that rewriting a reference preserves its decoded value under every holding valuation, its sort and its identity in repeated guard comparisons. Test posting before and after an alias merge. The same guard must not clash with itself merely because its representative changed.

For a concrete first implementation, retain the original atom payload for key comparison and prove a separate translation to live store columns. Normalising only the admission test risks admitting a post that later violates the raw log invariant. Normalising only the stored payload risks a spurious clash on re-probe. Change the proof of branch validity and the store interface together if the representation changes.

**One correction to S4's proposed next fragment.** Do not require generated `KeysOK` at every fuel. The report itself explains why moving a choice out of an operand can produce different payloads under the same key in disjoint alternatives. [KeysOK](../KicsLean/Derive.lean#L709-L763) is a useful sufficient check on small terms. Generate the pathwise property at every fuel, then instantiate it at the fuel supplied by pairing. Include a test that fails the global check and passes the pathwise theorem.

### Demand, branching and capability registration

Emit `DemandBound.ofRef` once per supported connection and add the Boolean reference instance. [The finite measure](../KicsLean/Derive.lean#L644-L700) bounds decisions and posts at the fuel of one successful evaluation. It need not be uniform across fuel. The branching bound used by the present schedule does need to persist across refinements. Confusing these two requirements would exclude useful recursion.

Adopt the Q20 proposals. [Z7](../Cleap/Tests/RunGenerated.lean#L160-L182) now has its bound discharged. [The generator](../Cleap/Meta/Alts.lean#L5-L37) currently proves 2 where it succeeds. An unsupported query has no such generated evidence. Accept supplied bounds through checked lemmas. Combine alternative counts by maximum for sequential probes, including the narrowing and continuation code. A rigid callee can still require evaluation of nondeterministic arguments. Prove the bound for its lifted wrapper before advertising it.

Adopt S4 F9 with two independently reported claims.

| Claim | What it depends on |
| --- | --- |
| Every displayed witness is sound | Goodness, typing, the run and the candidate certificate. [E13](../KicsLean/StoreBuilt.lean#L553-L579) already works for arbitrary indexed schedules. |
| Every specified source observation is eventually represented | A fixed observation and pairing, finite derivation including post safety, refinement, branching and the stated schedule or a proved substitute. |

Define the statements now. Accept checked hand evidence under the same audit rules as generated evidence. Derive a combined capability when both hold for the same query and observation. A new solver should retain certification even if it cannot establish progress. Requiring automation before a claim can be registered would work against L22.

### D36 and D40 · Certificates and interval closure

Start capsule work from E13, with a separate projection theorem. E13 certifies one valuation on **log columns**. The public variables may include an unlogged result and omit logged auxiliaries. Define a public tuple in the caller's order. Prove that membership is equivalent to extension to a holding valuation that instantiates the result. A certificate gives a point in that relation. Dropping private constraints can change the relation.

**Add a checked interval closer, keeping box enumeration separate.** For contradictory unit bounds on any one column, retain the two input atom indices and signs, form a combination and submit it to [checkClose](../KicsLean/Linear.lean#L249-L256). Other columns in the store need not prevent this local proof. Keep the no-closer configuration as a control.

Never close solely because [lo and hi](../KicsLean/RefSolver.lean#L92-L112) cross. They include radius-dependent sentinels. At radius 3, `x = 5` gives lower 5 and clipped upper 4, yet the store has a model. Test this beside a genuine contradiction such as `x ≥ 0` and `x + 1 = 0`. Only constraints in the current store may justify the certificate. The checker already enforces this if all closures pass through it.

[The two K7 tables](../Cleap/Tests/EmptyLog.lean#L207-L224) evaluate six and eight rounds. They do not themselves prove “every round from stage 2” or “never exhaustive”. Either qualify the report or prove the universal claims for this example. Preserve the separate eventual coverage result for the plain answer.

## 2. V3 resolves a real compositionality problem

### D34 and D38 · Adopt both let rules

[CmpF.letF](../Cleap/Bridge/PairLetF.lean#L50-L94) uses the comparison at the final root assignment returned by the body. That detail answers my earlier concern about a larger approximation discovering new roots during this step of the proof. The order comparison holds under that very assignment. The body has already established the observation there. Keep the cheaper constant rule and use `LetCmp.of_mono` as the standard way of producing the comparison.

Two qualifications for DESIGN are important.

- `LetCmp` quantifies over every well-typed root assignment and every pair of fuels. It is a clean sufficient interface. The proof uses only assignments and fuels reached through its premises. Equivalence to a formulation quantified over smaller values does not prove necessity for every possible client. L24 gives no reason to complicate the interface further today.
- [Demandless](../Cleap/Bridge/PairLetF.lean#L120-L141) says that the body can derive the same observation with the argument at bottom. It does not say every evaluation trace ignores the argument. For example, a nondeterministic body choosing between a constant zero and a branch that tests the argument and also returns zero can have this property. Preserve the distinction when optimising or accounting for work. Syntactic non-use is a useful sufficient test. Keep the target-side soundness and completeness premises of the drop rules.

Generate [recL_mono_arg](../Cleap/Bridge/PairLetF.lean#L145-L171) from the step's monotonicity in predecessor and recursive result. Compose it with fuel monotonicity. The best regression is [call5](../Cleap/Bridge/LetFuelCall.lean#L294-L365). The finite choice in the original nested-add example never forced the bound recursion to narrow an unknown. [bound_not_cmp](../Cleap/Bridge/LetFuelCall.lean#L146-L154) explains why no fixed fuel can serve all unknowns. Retain the allocation mutant too. Repeating a read of one hole and allocating a fresh choice at each occurrence have different semantics.

### Q25 · Growing support alone does not establish sharing

Adopt a support family `X i` where needed. At the bound computation's chosen fuel `i`, require support in `X i ++ R` and state the body's completeness under that same protected set. This is the direct generalisation of the current proof. A monotone chain of support sets is useful for some implementations, but set inclusion alone says nothing about which dynamic allocation owns each ID.

Specify allocation independently. Name a site from its call path and position in the source computation. Increasing fuel must preserve the IDs of already exposed decisions. Distinct recursive invocations allocating the same syntactic site need distinct IDs, and multiple uses of a shared invocation must reuse its IDs. A counter based on remaining fuel could satisfy a growing set bound and still rename every earlier choice.

Test two allocating steps and observe both decisions. Expect four histories from independent steps, two diagonal possibilities when duplicating one result, and preservation of every already visible choice under refinement. Include an allocating sibling that is initially cut. This tests interaction with S4's key consistency and carries more information than a comparison of final answer sets.

### Named observations and pair results

Adopt V3 F7 for the shape it proves. [joint_iff](../Cleap/Bridge/KxChoice.lean#L48-L76) uses the shared argument and the specific `sumToR` body, with explicit support, typing and decoding premises. It is a template for a general rule. The [swap test](../Cleap/Bridge/KxChoice.lean#L177-L219) shows why a branch number is not an observable payload. When generalising, bind the observation to the actual shared occurrence in the generated program. Two independently reconstructed expressions can have the same possible values and still lose the correlation.

## 3. P2 and the design of product results

### Q24 · One relation with several observations

Adopt the three capability levels. The scrutinee and argument table exists. [firstFree and linkedFree](../Cleap/Bridge/PairTypingTests.lean#L81-L107) now have generated typing, goodness and scoped conservation for scalar results. Add the approximation order, narrowing monotonicity and alternatives lemmas in the owner next. Keep the absence of a generated proof distinct from a counterexample to refinement or boundedness. Pair-valued results still need their own semantics.

**For a public pair answer, use the joint relation on observable values.** A total instance is a pair of values obtained under one valuation satisfying the branch. An open answer denotes all such pairs, with private roots existentially hidden. Include named public variables in that same relation when the query requests them. This reconciles the two options in P2 F4. Exposing every internal root would make the meaning sensitive to private allocation and compiler rewrites.

Keep internal observations demand-sensitive. A function selecting the first field of `(zero, failed)` must still obtain zero. Asking for a total pair should yield no total answer there. Test a partial pair separately in the source semantics. For a shared bit choice `x`, the answer to `(x,x)` must be the diagonal. Two independently allocated bits must give four pairs.

The hard part of `Completes` is simultaneous realisability. An existence proof for each field separately can choose incompatible valuations. Test two fields guarded respectively by `x = 0` and `x = 1` for the same bit. Each field in isolation has an instance, yet the pair has none. Probe the second field with the first field's decisions and log in force. Before committing to an instance hierarchy, prove the joint instance lemma for a small product and verify that exposing fields in either order preserves the total answer relation, allowing different work budgets.

### Ownership and diagnostics

Keep [the explicit owner check](../Cleap/Meta/Connect.lean#L936-L959) and [the diamond test](../Cleap/Bridge/ProdDiamond.lean#L20-L55). Rejecting duplicate derivation at the declaration is the right intervention. A collision detected by Lean during import is already too late. Test ownership and interoperability as stable properties. Treat the exact count of generated names as an audit snapshot that will change as tables grow.

I would amend the proposed extension to user types. Default to the defining module for types opting into CLeaP there. Permit a designated companion module for a library that deliberately keeps its datatype independent of CLeaP. The designation must be shared by both clients before derivation. Two unrelated modules cannot establish global uniqueness simply by registering themselves locally. For external types use a canonical integration module or an explicit wrapper type when independent representations are intentional. Avoid classifying ownership by incidental imports. Give `Bool` a canonical owner before broadening its use. Settle constructor-dependent sorts before using the product pattern for sums.

Adopt D39/O6. [typingSource](../Cleap/Meta/Typing.lean#L443-L476) distinguishes generated evidence, a valid hand proof, a wrong statement and absence with a reason. [Registration](../Cleap/Meta/Capability.lean#L281-L299) still constructs its expected typing statement separately. Share the statement constructor where possible, or add a test of equivalence for both lift arities. Preserve an independent check against the actual registered program. The diagnostic and registration must agree when proof generation is disabled.

### Q21 · The current scope records too little for sums

P2 F7 identifies the right point to extend the proof. [The scope entry](../Cleap/Std/Prod.lean#L139-L153) records the parent ID and arity. It does **not** record the constructor index. For `left Nat` and `right Bool` both arities are one. No lookup of that entry can distinguish the two field sorts. Keep the current scope for existence of fields. Carry constructor evidence separately in branch typing or enrich the decision context, then prove agreement with holding valuations. This same evidence will be needed for S4 field atoms. Use equal-arity alternatives as the first negative test.

## Recommended sequence

1. Update DESIGN and TRACE to separate universal proofs, query-specific proofs and finite tables. Register certification and coverage as distinct statements. Add the direct T6 exclusion and the K7 radius control.
2. Generate pathwise key consistency, reference evidence and transported demand bounds. Use a recursive query whose required fuel depends on the source observation. A good first target is V3's `call5`, followed by a variant with a demanded numeric guard and an empty-log alternative. Require no hand-selected fuel or earlier successful run.
3. Finish scalar free-pair refinement and bounds. Use a field atom after narrowing and aliasing as the joint acceptance test for P2 and S4. Establish safe posting and preservation through store compilation before claiming general field support.
4. Extend allocation and pair-result semantics against the independent tests above. Keep solver improvements separate from semantic progress. A better closer improves exhaustion without changing the relation a query denotes.
