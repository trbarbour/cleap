# CLeaP design review after #213 — what a public answer certifies

Reviewed the design round [#214](https://github.com/trbarbour/cleap/pull/214), implementation PRs #215–220 through `284b2952`, and [#221](https://github.com/trbarbour/cleap/pull/221) at [dd6c8b8](https://github.com/trbarbour/cleap/commit/dd6c8b8cf1c2b3c0195f9c492b80660eb76662fd). This is a reading of the reports, definitions, theorem statements, proofs and regression examples. I did not rerun Lean or CI. The merged tree at `4f1c9f27` matches the reviewed G4 head. The decisions below are recommendations for the next design round.

## Judgement

I would accept G4 at this scope. **Make preservation of the public input–output relation the primary correctness criterion whenever a public interface is declared.** Derive closed results by hiding inputs. Retain a closed-only capability for programs where that is all we can prove. A failed request for a public theorem should never silently fall back to that capability.

The decisive evidence is [G4Query](../Cleap/Bridge/G4Query.lean). The intended query returns its input pair when the first field is at least one. The mutant ignores that input, constrains a fresh pair and returns it. Both closed claims about the intended source hold for the mutant, proved by hand. At public input `(2,7)`, a checked candidate returns `(3,5)`. The proof `qaM_refused` refutes graph soundness. Even a perfect test of the closed answer set could miss this error. Keep this example as a requirement on compiler optimisations, especially dead binding elimination, freshening and sharing.

**The next milestone should be one generated negative request with a trustworthy explanation.** The positive pair route generates theorems. The negative examples establish real logical results, but the request, rules and three sample replies still involve hand construction. A proof that a reply would be valid and a procedure that produces it from a particular run are different accomplishments.

## What is available

| Area | Implemented evidence | Limit that matters to a client |
| --- | --- | --- |
| G3 and G4 | Several named numeric inputs, or one leading public pair. [G4Tutorial](../Cleap/Bridge/G4Tutorial.lean) obtains `soundAt`, `coversAt` and the closed consequences. | Mixed inputs remain refused. Coverage gives eventual representation under schedule premises. The readable equation `qa.graph_iff` is hand proved. |
| NEG4 and G4 | Graph and evidence validity, run-specific claims, checked guard exclusion, and an example of sound, rule-covering, incomplete negative evidence. | No general generated negative search. Coverage of declared rules alone says nothing about omitted rules. |
| V14 and P14 | Multiple operand occurrences from one pair and generated keys for guarded arguments passed to calls. | Cross-pair atoms, general projected result types and universal key generation remain open. |
| V15 | Successful instantiation yields a checked ownership table, including allocation at a delegated root. | The supplied closure description still needs a checked connection to the lifted program. |
| E8 | Shared rollback machinery, separate claim generation phases, instance diagnostics and checks of provider selection. | New elaborators need their own registration and failure tests. Passing an inventory count alone cannot establish semantic correctness. |

## G4 and NEG4 — what can the user conclude?

For the same source, these are three distinct questions.

| Question | Example | Justification |
| --- | --- | --- |
| Can this output be excluded? | `(2,8)` at `(2,7)` | Yes. The guard holds but the result must equal the input. |
| Does a declared rule certify that exclusion? | Same observation under `specM8` | No. Neither guard failure nor a wrong first field applies. See `c7`. |
| Is there no total output at all? | Input `(0,7)` | Yes. The failed guard excludes every total result. See `c6_request`. |

At `(2,7)` the first exclusion coexists with a positive answer. At `(0,7)` a single inversion proof suffices even if the output type is infinite. This is a good constructive foundation for CLP. Keep absence as its own specification, with universal exclusion over outputs and private witnesses. A covered exhaustive snapshot is one possible proof.

### Three obligations before generating replies

1. **Prove the particular rule named.** [NegReply](../Cleap/Bridge/NegReply.lean) now requires `rs.holds rule ρ v` for certification. That fixes the outer rule identity. At the finer level, [NEG4Absence](../Cleap/Bridge/NEG4Absence.lean) proves `absRule? ρ e = some n → AbsRule ρ e`. The conclusion forgets `n`. Swapping the two successful labels could preserve that theorem. The current concrete check for `.guardProjAtom` helps, and the broad M8 rule `.guardFails` is justified. Before printing the finer name as certified, prove a relation indexed by that name, then forget it to obtain `AbsRule`. Test a swapped label with the logical conclusion unchanged. If the list of applicable rules is itself public, prove each rule respects public agreement. Invariance of their disjunction allows individual explanations to change with a private witness.
2. **Prove the origin of operational explanations.** In `G4Query`, `cut_noNodes` proves a particular round has a budget cut. The constructor of `replyCut` takes an event directly. Changing its stage would still give an unanswered reply of the same type and preserve the kind test in `t4`. Keep the small logical reply type. Have the reporting function take a request and one run report, with a theorem relating its output to both. A reported event must belong to that round. If only round-wide flags are available, say “the round was cut”. Claiming that a particular branch was prevented from answering requires branch evidence. Test a cut borrowed from a neighbouring round and a successful answer alongside a cut elsewhere.
3. **Distinguish failure to find a rule from proof that none applies.** A sound partial checker returning `none` justifies “no certificate found”. Reserve “no rule applies” for a complete check of that table at this input, or a direct proof. Table completeness relative to its rules is weaker than `RefComplete`. In particular, a complete checker for M8 can still miss genuine graph exclusions. A rule established at a valuation also needs a public-domain witness before being offered as an attainable answer. Carry that premise at the reporting boundary, as `c6_request` does.

These are requirements on the next interface. None invalidates `NegReply.refutes`. The three constructors classify evidence presented. They do not partition mathematical truth. A certified answer also refutes the graph, and an unanswered request can have a proof elsewhere. Prefer a certificate when available, retain direct exclusion when independently proved, and report any cuts alongside the outcome.

### Decisions on [NEG4 §3](reports/REPORT-NEG4.md) and [G4 §3](reports/REPORT-G4.md)

* **NEG4.1, .2 and .5 — adopt.** Keep the two displays and the explicit forgetful map. An upgrade under refutation completeness establishes evidence validity, but does not in general compute a named certificate from a proposition in Lean. Return the name as data with its proof. Require `Witnessed` for answers. An empty residual can satisfy a universal validity statement vacuously. Keep “valid, unwitnessed” for inspection.
* **NEG4.3 — adopt as a staged library of inversion laws.** Start with failure, choice (both alternatives), and joint guards. Then handle input cases and total pairs. State the totality premise explicitly. A failing component can still permit partial observations. For a private binding require exclusion for every admissible witness. Use a contradictory conjunction such as `1 ≤ y ∧ y ≤ 0` where neither conjunct alone suffices. Test the satisfiable neighbour `1 ≤ y ∧ y ≤ 1`.
* **NEG4.4 — adopt with a domain condition.** Extend the bound representation with false and intervals, with true expressible as the whole natural domain. Equality may yield a singleton or the empty set. Its complement may require two alternatives. Test `2*x = 3`, `2*x = 4`, the endpoint zero and a non-numeral. Keep the decoding premise of `toLin_truth_xAt`. Cancellation can simplify arithmetic only after preserving operand demand and definedness. A runtime read that fails to decode cannot be replaced by a successful read of zero.
* **G4.3 and .4 — adopt with the obligations above.** Let the user declare the table. Prove checker soundness per rule, derive the specification, compute the reply from the same run and register run-specific claims against that run. Keep refutation completeness a property of the specification. `Run.ofEvidence` represents a relation as a residual. It supplies no general decision procedure for membership.

## Public inputs and private witnesses

**[G3 §3](reports/REPORT-G3.md) 1–3 — adopt.** Keep gaps and types in the selection, names and allocation roots beside it. Names help humans select binders. They are checked against the elaborated skeleton, whose correspondence with source text remains an elaborator responsibility. The kernel checks opening against the term. Keep public arguments in source order and require an explicit permutation law for exchanges. Use asymmetric test data, particularly for two inputs of the same type. Report private witnesses by projection from a result. Promoting one to a public input changes the question.

**[G4](reports/REPORT-G4.md) 1–2 — adopt within the stated fragment.** [GraphPair.graphCovers_of_readers](../Cleap/Bridge/GraphPair.lean) reuses the domain witness because each reader completes at that valuation under `Keeps`. Realisation supplies the domain premise for a decoded input. Preserve `env_core` for extensions. For the next private case, require that an extension preserve public agreement and whatever earlier readers need, and finish in the domain. An arbitrary new valuation from closed completeness is insufficient.

A useful counterexample is a public number `x` and private free `y`, returning `y` under `x ≤ y`. For `x = 2`, a witness with `y = 2` need not realise output 3. Requiring the same witness for every output is too strong. Allowing the extension to change `x` to 1 would admit output 1. The right quantifier order is **for each public input and each source answer, there exists a compatible realisation**. Make this the first test before extending the pair route to private search.

**G3.4 and G4.5 — approve the destination and allow the temporary split.** Keep `Sel`, `OpenAt` and `Fixed`. Give each typed binder an interface footprint, a decoder respecting agreement, a realiser with a decoding law and the conditions for composition with other binders. A pair's field paths belong to that footprint. Prove that the existing number and pair cases specialise the common laws. Promote reusable pair readers out of the examples before adding a third route. Two elaborators using `throwUnsupportedSyntax` are a reasonable migration device. A recognised request with a failed proof must give that error. Test imports in both orders and a number binder with a pair result as well as the converse.

**G3.5–6 — adopt.** Separate derivation coverage from schedule progress. Use the proved empty log from `noAtom` to discharge the solver obligation and keep the neighbouring refusal with an actual atom. The pair theorem still takes leaf progress. For generated proofs prefer eliminators and projections, with registration of any necessary auxiliaries. The invariant is that every generated declaration is accounted for.

## Demand, sharing and ownership

The following three reports bear on a single optimisation. If a field occurs twice in an atom, a compiler may want to read it once, combine coefficients and discard a zero result. Each step has a different proof obligation. A shared producer can have several demanded occurrences. A unique supply owner does not prove that an operand may be erased.

### [V14 §3](reports/REPORT-V14.md)

1. **Extend on demand.** For several pair variables, identify each projection by binder and path, bind once in first-occurrence order and retain the ordered operand list with multiplicity. Test `p.1 ≤ q.1` with unequal values and reversed roots, plus cancellation and zero coefficients on a partial field. Keep the R3 check even if later arithmetic normalisation is proved.
2. **Adopt a result-field interface.** State exactly the projection, encoding, totality and realisation laws needed by `FS.proj` and `FC.proj`. A field returned as data need not admit linear arithmetic. Keep arithmetic eligibility separate. Demonstrate this with a nonnumeric returned field before declaring the abstraction complete.
3. **Adopt all three usability changes.** Move the example number type to a supported library module. Give the printer stable, unambiguous names under shadowing. Show public binders, observation, schedule assumptions and missing claims in short mode. Keep the full term available. Printing the source with names and deriving a simplified predicate are separate projects. For the latter, generate an equivalence theorem like `qa.graph_iff` and use it to rewrite both claims.

### [P14 §3](reports/REPORT-P14.md)

1. **Adopt `KeyS.share` at a binding.** [KeyShape](../KicsLean/KeyShape.lean) checks the producer, disjointness and the consumer under an extended frame. Syntactic recognition after inlining is a proof search heuristic. Preserve the originating binding in the lift when emitting V15 identities. Test a value read twice against two identical-looking producers at distinct sites. An identity for finding a proof must never license merging independent choices. Before changing all generated signatures, exhibit a continuation that needs the extension and prove a local lemma quantified over future compatible frames. A continuation proved only at the old frame does not acquire that property automatically.
2. **Adopt the inventory with one qualification.** P14 F4 reports 54 walk failures, 9 incomplete group proofs, 45 dependent callers, 56 missing type cases and 76 queries without a supply. Date these counts to that build. Separate inapplicable cases from missing proofs and dependent failures. Failure to generate evidence settles neither consistency nor inconsistency. K4 remains open. Prioritise one representative root cause with many dependent clients.

### [V15 §3](reports/REPORT-V15.md)

* **P1 and P4 — adopt.** Use `instTable` as authoritative, retain `flatTable` for comparison, and keep `descentFault` only where it explains the older representation. Equal-path use under a delegation belongs to the anchor's owner. Distinct owners still descend strictly. Retain `rootUses` for inspection. Canonical list positions are internal numbers. Reordering independent entries should preserve the ownership relation up to renaming.
* **P2 — strengthen the target before proving it.** In [Regions](../Cleap/Bridge/Regions.lean), `Covers` accepts an entire suffix region for any non-allocation. `instUse` retains the named delegation or changes the parameter to a resolved delegation. Consequently a proof about the instantiated list can still succeed using only that broad entry. Even omitting a child allocation could go undetected by such a coverage test. Prove the useful coarse lemma, then separately require a witness tracing a callee allocation to its rebased identity, path, kind and owner (including a folded root use). Distinguish named callee paths rebased by the call from captured paths already placed in the caller. Test deletion of one child while leaving the enclosing delegation intact. The precise check must fail.
* **P3 — adopt, with independent validation.** Emit the capture and body description with the lift. Connect them to the actual lifted closure by a checked equation or conformance proof. Keep identity, table, composition and semantic checks separate. A well-formed summary of a different closure can pass structural checks. Swap two individually valid captures as a regression. Keep the current conservative production refusals until the replacement catches that swap and the partial-application mutant.

## [E8 §5](reports/REPORT-E8.md) and release discipline

1. **Adopt.** Include `#logic_pair_source` in the registration audit. Keep the G4 pair fixtures too. Registration and rollback are different tests. Add injected failures for the three new pair elaborators, including a failure after bundle registration, and retry the same names successfully. Check the imported client sees exactly the expected claims and provider. Equal extension counts can conceal a change of contents.
2. **Adopt the test-only check.** Restrict settings of injection options to fixtures and cover the V14 cancellation mutant as well. Permit the necessary declarations and reads. A text check guards against accidental settings. It is no proof that a client cannot set an option. Mutants must still go through ordinary proof checking.
3. **Adopt with accurate diagnostics.** Distinguish different heads from different argument counts in `statementDiff`. Retain both statements when role recovery fails. Continue recovering instance arguments from the theorem rather than duplicating them in metadata.

Preserve E8's distinction between an invalid request that rolls back as a whole and an independently optional claim that can fail during emission. In particular a graph request must not advertise a capability whose prerequisite was rolled back. Test a successful sibling and a failed dependent claim together.

## Suggested order for the next round

1. Generate one end-to-end negative request for the existing pair. Include an incorrectly labelled rule, a foreign cut, an unattainable residual and a valid exclusion outside the declared table. Require a meaningful diagnostic in each case.
2. Prove public-preserving private extension on the `x ≤ y` example, then absence for a contradictory private conjunction. This exercises both existential positive evidence and universal exclusion without assuming a finite search space.
3. Unify the public binder representation before widening the mixed-input surface. In parallel, connect emitted closure descriptions to the lift and track allocation witnesses through instantiation. Use those identities to improve key proof generation.

Update the “Order from here” paragraph of [DESIGN](DESIGN.md) in the next design round. It still describes these seven briefs as future work. Record separately what is generated, what has a hand proof and what remains a proposal. That distinction is now essential to understanding the milestone.
