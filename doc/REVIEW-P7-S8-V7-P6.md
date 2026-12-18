# CLeaP design review after P7, S8, V7, P6, B6 and E3

18 December 2026 · [Revision 8bbf6e4](https://github.com/trbarbour/cleap/tree/8bbf6e4e0040dfcd66ffcf95b00dcecdad702f88) · PRs #162–167 and [E3 at 8f11ea5](https://github.com/trbarbour/cleap/commit/8f11ea509680328a07741463bd3cf070a88b3653) (#169–170) since [the previous review](REVIEW-V5-V6-B5-P5-S7.md)

**Make the next integration target a constrained pair returned by the actual search.** The parts now agree on what a successful answer means. The remaining risk is in how they compose. P7 relates source pairs to typed program meanings. S8 constructs the right valuation at a checked leaf. P6 removes an impossible requirement from the search interface. None of the three yet proves that the running search reaches such a leaf for a product query.

Two obligations deserve attention before extending the generators. A generic product needs field laws under a nonempty scope. Opening a pair during a post can introduce a decision outside the current proof's finite set of roots. Both are visible in the Lean definitions.

| Work | What I would record as complete | Boundary |
| --- | --- | --- |
| [P7](reports/REPORT-P7.md) and [B6](reports/REPORT-B6.md) | Compositional encoding, typed pair source theorems and a registered example | Hand proof for binding semantics. General generation and constrained search remain separate. |
| [S8](reports/REPORT-S8.md) | One pinned valuation, alias law, live projections and one opening step | Prototype beside the search. Multiple openings and the new post transition remain open. |
| [V7](reports/REPORT-V7.md) | Generated recursive scrutinees and unary recursion | Zero or one fixed parameter. Allocating steps still fail shared translation. |
| [P6](reports/REPORT-P6.md) | Branch search and claim statements use scoped simulation and typing | Product branch operations and some generated evidence still need work. |
| B6 | Separate inspection and generation, incremental claims, explicit relation selection and schedule evidence | Naming, evidence reporting and automatic absence-of-atoms proofs need finishing. |

[CI passed on the original review revision](https://github.com/trbarbour/cleap/actions/runs/50396374276). This is a source and design review. I did not rebuild Lean locally. Proposed counterexamples, proof reorganisations and acceptance tests below have not been added to Lean.

## P7 · Generate the joint relation before projecting it

**Proposals 1, 2 and 5.** Adopt the field-read formulation of law 4. [FaithfulProd](../Cleap/Bridge/FaithfulProd.lean#L58-L93) gives the mathematical law relative to two reads. The [recursive registration check](../Cleap/Meta/Capability.lean#L353-L406) establishes which reads those are. The [swapped Boolean pair](../Cleap/Bridge/B6PairEnc.lean#L14-L44) is the right negative control. Injectivity, totality and surjectivity alone all survive the swap.

B6 has already implemented most of proposal 2. [twoFreeQ_source_reg](../Cleap/Bridge/PairSourceGen.lean#L93-L120) registers, and E3 has corrected the module introduction. Read the refusal in P7 F5 as historical. Update the typing diagnostic. Say that typed source correspondence is available directly and that the raw-to-typed conversion lacks conservation. Defer product repair until a client needs the raw route. Replace P5's duplicate encoders with the registered ones, retaining the equalities as migration tests. The current recursion limit of 64 in the checker is an implementation limit, not a mathematical restriction on product depth.

**Proposal 3. Prove the frame lemma, with two corrections.** [Glue](../Cleap/Bridge/PairSourceLemma.lean#L94-L132) says that any two separately obtainable values can be realised together. This is a property of the answer relation. It cannot detect all sharing. For instance, two fields can both inspect a shared bit and then return constants whatever the bit. Their answers combine perfectly. Disjoint private roots are a sufficient way to prove the property.

The second correction concerns fuel. A field answer is existential in both fuel and valuation. For a compositional proof, retain the *same valuation* when raising fuel. Here is one constructive route.

1. Take witnesses at fuels i and j. Raise both to their maximum by preservation of successful values at each original valuation.
2. At that common fuel, identify finite read sets and prove locality of each field. [The existing agreement lemmas](../Cleap/Bridge/PairComplete.lean#L438-L462) are a useful model for numbers. Include choices, bindings and guard operands as appropriate. A list of newly allocated sites misses imported dependencies.
3. Merge **root assignments** by decidable membership, taking the left assignment on its read set and the right elsewhere. Reconstruct descendants coherently from those roots and prove well-typedness in the common context. Pointwise selection between arbitrary field IDs can disconnect a child from its parent.
4. Transport both successes by locality. For overlapping sets require agreement on the intersection. Work at root granularity initially. Two projections of one root are a reason to use a joint rule, even if their final IDs differ.

**Proposal 4. Generalise the vector rule to an environment with shared and private parts.** Fix one realisation of each shared binding. Derive both fields relative to that environment, extending only their private choices. Prove that the extensions agree on the shared part before merging them. Existentially hide the shared bindings only *after* pairing. This covers [the nested example](../Cleap/Bridge/PairSourceNest.lean#L87-L116) and explains the diagonal without special syntax.

A useful discriminator is a shared free bit x and an independent bit y, returning `(x, (x, y))`. There are four observations. Independent scalar ranges admit eight, and conflating x and y leaves two. Add a version with a private choice inside just one field. Keep [pair_share](../Cleap/Bridge/PairSourceLemma.lean#L134-L151) as a convenient specialisation. For more general let-bound computations preserve the source's partial derivations. Requiring every shared expression to have a total value before either field runs would reject a successful pair of constants whose unused binding fails.

Finally, the current field rules assume the target has outer form `mk (A n) (B n)` at every fuel. A choice between two whole pairs, a guarded pair or a pair initially cut by fuel needs outer rules too. Use a choice between `(0,0)` and `(1,1)` to catch a transformation distributing that choice independently into the fields.

## S8 · Open projections without losing the discovery proof

**Proposals 1, 3, 4 and 5.** Accept typed admission for numeric projections of live single-constructor parents. Keep the alias law as the key result. Typed decoding alone gives no justification for replacing a reference by its representative. Preserve [LiveT.parent](../KicsLean/PairField.lean#L234-L238) and defer the dead-alternative example to sums. In the present signature a pair cannot occur below such an alternative. A pair as an arithmetic operand should continue to fail the type check.

**Proposal 2.** The [pinned model](../KicsLean/PairField.lean#L55-L110) resolves the concern from the last review. Decisions, raw log, raw-column certificate and typed value can all use one valuation. Be precise about the quantifiers. [joint_of_leaf](../KicsLean/PairField.lean#L117-L147) takes a typed value before producing the existential witness, and assumes a nonempty log. For an explicit shared valuation theorem, extract the accepted model once, choose its `pinnedModel` and then quantify over all typed residual values. The existing lemmas support that strengthening. The public vector need not uniquely determine the valuation. This result supplies an instance and does not establish that an arbitrary typed term was the result of the probe. Keep the empty-log path separate.

### A missing premise in the proposed switch

Consider a lifted natural term consisting of a guard posting `p.0 ≥ 1` followed by zero, with p an otherwise unused pair root and the map initially empty. This is a test of the proposed runtime rule, independent of what today's surface accepts.

* [N.L.roots](../KicsLean/Derive.lean#L310-L319) ignores the atom and returns the continuation's roots, here empty. The Boolean definition does the same.
* [Today's post](../KicsLean/BranchSearch.lean#L91-L109) keeps the map unchanged. Accordingly [dstep](../KicsLean/Derive.lean#L839-L855) reuses the old root invariant.
* S8 would open p before logging the atom. Now the map contains p. [DInv.roots](../KicsLean/Derive.lean#L749-L764) is false for the old set. Even the size bound fails here. One map entry and one log entry exceed the old allowance of zero positions and one post.

This is a proof gap in the proposed extension. The current search still refuses the unopened projection. Changing only admission and proving that opening preserves valuations would leave discovery unfinished.

**Suggested repair.** Extend the fixed universe used by [size_le and derive_aux](../KicsLean/Derive.lean#L866-L907) with the roots of every reference in the finite list of possible posts on the chosen valuation's path. That list is already fixed before the induction. Use `posts_mem` to obtain membership, [canon_root and GrowsIn](../KicsLean/Derive.lean#L90-L107) to include representatives and prove that opening a chain preserves the enlarged invariant. The fresh log entry supplies strict growth even when no opening is necessary. Keep semantic read sets and this bound on possible map keys distinct.

Build a single deterministic operation for preparing a post. Traverse each path top-down, re-reading the current representative after earlier openings. Skip an already justified constructor, open an undecided sole constructor, and reject an inaccessible parent. Use [open_one](../KicsLean/PairField.lean#L376-L403) inductively. Prove validity, preservation of holding valuations, reachability of all prepared references, map extension and idempotence. Two paths may share an ancestor through an alias. Requiring the second ancestor to remain undecided would be too strong. Let admission, child construction and refusal reporting consume the same result. Keep opening deterministic within the post and account for its traversal cost separately from branching.

## P6 · Make the field interface compositional

**Proposal 1.** Record the split as implemented. [BranchProbe and BranchTerm](../KicsLean/Branch.lean#L971-L1008) let [LawfulAlts](../KicsLean/AltBound.lean#L195-L198) express a bound without assuming semantics. [P6Client](../Cleap/Bridge/P6Client.lean#L88-L146) gives stronger regression protection than successful scalar builds because it tests the absence of the old dependencies.

**Strengthen two laws before writing the generic product instance.** [ProdInst.Good](../Cleap/Std/ProdInst.lean#L52-L62) requires both fields good at the current scope. A choice alternative extends that scope. In an induction proving erasure preserves goodness of a pair, reaching `mk a b` below a choice therefore supplies `Simulates.Good Γ a`. The field's [erase_good and realize_good](../KicsLean/Branch.lean#L997-L1000) accept only `Good []`. A reference to a newly introduced child illustrates why one cannot simply discard Γ.

Expose preservation at **every scope** for composable fields, with the present top-level results as specialisations. The [natural](../KicsLean/Branch.lean#L509-L526) and [Boolean](../KicsLean/Branch.lean#L851-L868) proofs already have the stronger form. Check transport and generated instances. If some clients genuinely only prove the closed law, put the stronger lifting requirement on field types. Test a pair constructed inside a choice, with one field depending on the newly bound child and the other posting an atom. A top-level pair of root holes will miss this issue.

**Proposals 2 and 3.** Move [GoodAtEveryFuel](../KicsLean/Capability.lean#L35-L43) and generated goodness to `Simulates.Good []`. Keep explicit bridges for flat types during migration. Avoid relying on definitional coincidence of independently synthesised instances. Recheck whether delayed application is still needed after the change. Migrate the remaining binding-search results by the facts they consume. Move agreement, well-scoped children and simulation first. Preserve the stronger unconditional existence theorem for types that prove it. Do not silently add typing premises to old theorems or assume typed existence implies the old result for an arbitrary map.

**Proposal 4.** Enforce ownership at the boundary where a query selects its runtime instances. Record the selected declarations and check that the probe used in the bound proof agrees with the probe used by search. Look through transported instances and check the owner of the head lift. Allow local experiments that never enter a public claim. Add an import check for use of the internal product core outside the allowed construction modules. E3 resolved the duplicate `Bool.L` derivation reported in P7 F8 and passed the combined audit acceptance test.

**Proposal 5.** Prefer named binders to offsets, with a single checked decoder per statement family. Treat expected binder names as a small versioned interface, check head, roles and types, and reconstruct the full proposition for definitional comparison. An inserted implicit argument should be harmless. A missing or renamed role should produce a focused diagnostic. Do not let name extraction alone authorise registration.

## V7 · Retain independent proofs and plan allocation around identity

**P1. Keep both directions public.** Offer both by default. Keep the explicit one-direction requests and registration of independently useful evidence. “Exclude this impossible answer” and “eventually represent each intended answer” are different client questions. The [current case dispatch](../Cleap/Meta/PairGen.lean#L519-L548) discharges all seven stage-two obligations for the tested shapes. The lack of a current surface example separating the walks is an observation about that table. Preserve the metaprogram negative test and a surface test requesting only soundness on a supported term. Keep [allocHaz](../Cleap/Bridge/V7Tests.lean#L229-L253) as a shared-translation refusal. It establishes neither a counterexample to source soundness nor a failure specific to completeness.

**P2. Use finite fuel-indexed support, with a stable allocation rule.** Mere inclusion of root sets permits swapping the meanings of two existing roots while keeping the sets identical. Define a site's identity by its source location and dynamic invocation path. Reusing a shared computation reuses that identity. Independent calls obtain disjoint private regions. Raising fuel preserves the IDs and sorts of already exposed sites. Give each finite approximation a finite read set inside its region. Keep inherited roots separate. A supply subtree can describe all potential private IDs without enumerating them or requiring an infinite assignment to be constructed by choice.

There is a way to simplify the first proof experiment. In [CmpF.caseRec](../Cleap/Bridge/CaseRec.lean#L180-L217), the current proof raises fuel to K under the original assignment, then transports selection to the final assignment using support at K. K depends on the branch witness, chosen later. Try reversing the steps.

1. Obtain the scrutinee witness at i. Protect its finite support X(i) and the inherited environment while constructing the selected branch witness at j.
2. Use `csel_agree` **at i** to transport the original selection and predecessor to the final assignment.
3. At that fixed assignment apply `csel_approx_succ` or its zero counterpart to raise the scrutinee to K. Use `BodyMono` to raise the branch while refining its predecessor.

This removes the need to predict X(K) at the point of branch construction. It still requires a branch theorem parameterised by the protected set, a support proof for the selected predecessor, and refinement under the final assignment. New roots must respect the global ownership and typing rules. It does not solve allocating recursion by itself. First mechanise this reordering on the existing rule, then generalise the frame. Reuse the same agreement vocabulary for P7. Test two independent binary choices across recursive steps, a shared result read twice, and a sibling first exposed at larger fuel. Check the old decisions under refinement as well as counting outcomes.

**P3.** Record “at most one fixed parameter” for the implemented recogniser. [Unary six](../Cleap/Bridge/V7Client.lean#L93-L119) and [sixPlus with zero](../Cleap/Bridge/V7Controls.lean#L17-L28) have the same observations by proof despite different readings. Generalise recognition over a telescope of fixed parameters. An internal tuple adaptor must preserve each argument's sharing and demand. Test an ignored failing argument and two uses of one nondeterministic argument. Treat unchanged semantic rules for two parameters as a plausible plan until recognition and those tests pass.

## B6 and the next merge sequence

Keep the inspection/generation split, explicit reader and supplied requests, reuse checks and single `Correct.of_claims` constructor. The [incremental tests](../Cleap/Bridge/B6Tests.lean#L185-L247) and [resource-only route](../Cleap/Bridge/B6Tests.lean#L459-L512) address the previous review. Four refinements remain.

* Generate a checked `q.noAtom` proof when possible. The reader classification can trigger the attempt. Only the proof should discharge the premise.
* Transfer resource growth by eventual domination. For leaf progress require the same solver at corresponding stages or a theorem transferring success. A schedule with more credit and an always-unknown solver is an immediate counterexample to numerical domination alone.
* Use the full hierarchical schedule name **always** for nondefault generated names. [Using the last component](../Cleap/Meta/PairGen.lean#L868-L873) collides for two namespaces. Switching conventions only once ambiguity appears would make names depend on unrelated imports. Keep the short name for the stated schedule.
* Prefer explicit reusable-evidence annotations for generic builders and keep estimates labelled. A function-valued parameter does not prove reusability. Distinguish per-query uses from unique library declarations.

## E3 · The client boundary and the audit

[PR #170](https://github.com/trbarbour/cleap/pull/170) meets the client isolation goal of the previous review. [PairRouteClient](../Cleap/Bridge/PairRouteClient.lean) now asserts zero modules defining closed logic queries and zero registrations. The generator's package dependencies fell from 150 modules to 132, including a reduction from twelve `Cleap.Tests` modules to zero. [One Boolean lift](../Cleap/Std/Bool.lean) has a [declared owner](../Cleap/Meta/Connect.lean#L1219-L1220). Product clients should import the public product owner explicitly. Depending on instances brought in by a test suite would defeat the purpose of that owner.

Keep the [client comparison](../Cleap/Bridge/E3Census.lean#L42-L60). It compares normalised type hashes, directly referenced instance names and transitive axiom sets. The 107 and 209 declarations in [the two clients](../Cleap/Bridge/E3Isolation.lean) provide good regression coverage. This is evidence about those clients, not a general theorem of import independence. Separating the client modules was reasonable given Lean's reuse of matchers. Keep a smaller same-module test comparing the public claim types and selected instances, allowing private helpers to differ. The pre-move comparison was a one-time check. Both sides of the ongoing comparison could change together, so retain explicit expected types for the public claims.

### Decisions on [REPORT-E3](reports/REPORT-E3.md)

**P5 first. Make omission from the audit detectable.** The [combined audit](../Cleap/Bridge/AuditAll.lean) covers 1,189 generated declarations and 3,157 generated proofs in its imported environment. E3 found four library proofs that failed the structural recursion rule when generated clients reached them. The induction rewrites preserved the statements and axiom profiles. This was a failure of the project's structural criterion. It did not establish that well-founded induction is classical or that erased proofs prevent computation.

A green audit of a manually chosen import list cannot detect a new module omitted from that list. Enumerate production modules from the build targets, collect the generated declarations and proofs each contributes, and compare that inventory with the union actually audited. Fail on missing names, even if totals match. Exclude deliberate negative fixtures by explicit module and run them separately with expected failures. Split the audit into bounded jobs if needed, keeping the combined client test for coexistence. Test the inventory check by omitting a module containing a generated claim. This is more important than increasing a heartbeat allowance.

**P1 and P2. Share module identity, distinguish the policies.** Enforce imports using one versioned inventory of runtime, source, generator, reusable bridge, example and fixture modules. Reject unclassified project modules and forbidden edges. Keep the stronger independence rule for source semantics. Separate Lake targets can reinforce this direction. A generic “library may import library” rule alone would allow the source semantics to import the implementation it is meant to judge.

The [evidence display](../Cleap/Meta/Capability.lean#L693-L704) omits library dependencies, while [structural check 1](../Cleap/Meta/Audit.lean#L400-L438) follows generated declarations and auxiliaries plus modules under `Cleap` outside `Cleap.Tests`. Those policies serve different purposes. In particular, the latter prefix includes bridge examples and excludes ordinary runtime helpers under `KicsLean`. Do not reuse a single Boolean for both. Keep generated origin independent of module category, and make the structural traversal boundary explicit. Before changing it, compare the visited declarations and report newly excluded dependencies. Keep the transitive axiom walk independent of presentation. Moving a reusable lemma such as `toRef_hom` between two library modules should leave the evidence summary stable.

**P4. Finish the runtime extraction after the overlapping edits.** [OpenAnswer](../KicsLean/OpenAnswer.lean#L1) still imports `ReferenceMilestone` for [the numeral helper](../KicsLean/OpenAnswer.lean#L237), bringing in `KicsLean.Tests`. Move the helper to a runtime module with no example dependencies, then assert that both test trees are absent. Review the remaining example-named modules by their contents. Moving a dependency to a less conspicuous name would satisfy a prefix check without establishing the intended boundary.

**P3. Rename in a separate change after the boundary checks.** Preserve the canonical declaration identity wherever generator tables and persistent registrations use it as a key. Update quoted constants, generated-name lookups and owner metadata together. Verify old qualified spellings with a downstream client. An `export` alone should not be assumed to preserve the names seen by metaprograms. Run the census with an explicit old-to-new name map and check for changes outside that map. Avoid a second derivation or a second instance during migration.

## Revised sequence

E3 clears the way for the constrained-product work. I would proceed in this order.

1. Add audit inventory coverage alongside the next implementation work. Finish the runtime numeral extraction once S9 and P8 no longer overlap it. Namespace cleanup can follow separately.
2. Prove the S8 post transition on a **scalar** result first. Use the guard returning zero above, then nested and aliased projections. This isolates admission, the finite bound and replay from the work of implementing product probes.
3. Add scoped field laws and product branch search. Return `(x,x)` under `x ≥ 1` through the actual witness stream, repeat through an alias, then add the contradiction `x ≤ 0`. Require the same valuation for both fields, the actual probe result, the raw log and the certificate. Check source soundness and coverage separately from one model's existence.
4. Generalise P7's environment rule and V7's support proof before admitting recursive allocation. Keep the existing refusal until stable identity and agreement are proved.
