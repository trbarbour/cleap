# CLeaP design review · PRs #63–79

16 December 2026 · [Merged code through #78](https://github.com/trbarbour/cleap/tree/0b0a0b928eb09bf0236dec23774c230e1b591581) · [Proposed DESIGN in #79](https://github.com/trbarbour/cleap/blob/cf6289948e6c328fd280714f03a60f7a18e09e30/doc/DESIGN.md)

**Accept the direction of #79 after correcting the contracts below. Adopt N2 for the public meaning of a typed query.** The two decisions can proceed separately. The most consequential error in #79 concerns when a run can establish absence. N2 concerns which valuations can establish presence. Neither substitutes for the other.

## 1. What N2 would change

Here `Sorted` means that each data ID with a known sort receives a ground term of that sort. It says nothing about the order of enumeration. Coherence says that following an argument ID gives the corresponding subtree of its parent. A perfectly coherent tree can still be of the wrong type.

The current definitions differ along **two independent axes**.

| Relation | Admissible valuation | Demanded theory guard |
| --- | --- | --- |
| [`answers P v`](../KicsLean/Meaning.lean#L340-L350) | Coherent | Cuts |
| Proposed `answersSorted S P v` | Coherent and sorted by `S` | Cuts |
| [`answersA S P v`](../KicsLean/AtomGuard.lean#L418-L424) | Coherent and sorted by `S` | Tests the atom under that valuation |

The middle row can be defined with [`Sorted`](../KicsLean/SortedModel.lean#L176-L178) and the existing `Semantics` interface. In Lean notation its body would be

```lean
∃ (n : Nat) (σ : Valuation), Coherent σ ∧ Sorted S σ ∧
  Semantics.sem σ (P n Supply.root) = .value v
```

For fixed `S` this can **only remove** binding answers. Dropping the sortedness proof recovers the old witness. Replacing `sem` by `semA` is a separate step that can add answers. For example, a demanded true atom followed by zero cuts in the binding evaluator and yields zero in the joint one. [`sem_semA`](../KicsLean/Branch.lean#L533) agrees away from cuts for the reference naturals. It neither sorts a valuation nor proves the converse on atom guards.

### Three tests that distinguish the obligations

1. **A wrong context changes the answer set.** Take the constant-in-fuel program returning the natural hole `x`. The old relation admits 1 by assigning `succ zero` to `x` and zero to its child. If `S` declares `x` Boolean, neither Boolean constructor has the unary shape of `succ`. Only 0 remains, because false and zero both encode as `app 0 []`. This follows from the [decoders](../KicsLean/Meaning.lean#L216-L244) and [signature](../KicsLean/Sorts.lean#L50-L59). This deliberately ill-typed test shows why silently returning fewer answers is a poor diagnostic. Reject the context mismatch before certifying the query.
2. **A sorted witness can coexist with an illegal alias.** Give `x` sort natural and `y` sort Boolean. The alias `x = y` holds on the two encodings of zero and false above. A coherent sorted valuation exists, yet [`AliasOK`](../KicsLean/Sorts.lean#L182-L191) rightly rejects the alias. N2 alone cannot enforce D28. This is a test of raw states, not a claim that the surface emits such a binding.
3. **A correct answer need not need the original witness.** Return zero while ignoring a free natural. A raw witness may assign that unused root nonsense. A sorted witness can assign zero. The theorem we want preserves the observed result while allowing the witness to change. Requiring every successful raw valuation to be sorted is false even here.

### The decision from scratch (L23)

I would define the public relation over a query with a fixed context. A client should be able to use the same notion of a well-typed solution before and after adding a redundant true constraint. Keep the raw calculation available to prove evaluator laws. For programs with no atoms, prove agreement between the sorted binding and joint relations wherever both are defined. This gives one public meaning without forcing the binding evaluator to interpret atoms.

Avoid `∃ S, answersSorted S P v`. The everywhere-`none` context makes sortedness vacuous. Fix the context from the declaration, independently of the proposed proof, just as S3 fixes the source term and encoding. Require evidence that the generated program uses that context correctly. A context is a prediction of what can occur. Typedness checks that prediction. Scope establishes when an occurrence is live. In particular, [`ConstraintOK`](../KicsLean/Sorts.lean#L457-L460) accepts any atom in the binding layer. The joint path still needs its [reference and key checks](../KicsLean/Branch.lean#L54-L74).

There is an architectural opportunity here. The present `answersA` requires `Normalize`, `Agrees`, `Completes` and `BranchTerm`, among other instances. [`BranchTerm`](../KicsLean/Branch.lean#L921-L944) bundles the interpretation with the probe and its laws. A new type should be able to acquire a mathematical meaning before it has a complete search implementation. Define the common sorted existential over a supplied interpretation, specialise it to the two readings, and have the existing execution interfaces supply the laws. Keep the interpretation fixed in capability registration. Avoid a second arbitrary parameter that a registering theorem can choose.

### Consequences and proof plan

- **For a programmer**, N2 by itself changes a proposition. It adds no enumeration, runtime sort tags, sorting pass or solver calls. The generator can supply `q.ctx`. A query lacking context or evidence can still run where supported, with an explicit missing typed guarantee. A genuine mismatch is a translation error. Neither situation establishes emptiness.
- **For Lean clients**, changing `answers` in place breaks its arity and proof patterns. [`SourceLevel`](../Cleap/Bridge/Statement.lean#L30-L52), adequacy statements, witness construction and discovery results need review. A theorem consuming an answer can often forget sortedness. One producing an answer must supply it. Strengthen the instance premise in public soundness too, so the same sorted valuation satisfies the residual map and instantiates the result.
- **For existing examples**, require a conservation theorem on the supported, scoped, typed binding fragment. At each fuel show that a coherent success for `v` has a coherent sorted success for the **same** `v`. Then quantify over fuel. [`searchAt_has_instance_sorted`](../KicsLean/SortedSearch.lean#L438-L471) supplies *some* value under a canonical model. For a free natural whose old witness gave 7, the default model can give 0. That theorem alone cannot justify migration.

A constructive proof to try starts with the reference natural and Boolean types. Repair each data tree according to its declared sort, retaining legal constructor heads and recursively repairing their fields. Use a canonical inhabitant at a malformed head. Preserve branch selections. Build children from the repaired parent where present, filling absent positions by sort. Prove that repair fixes decodable trees at their own sort, preserves successful typed constructor tests, and treats equal trees at equal sorts identically. Use [scope](../KicsLean/Meaning.lean#L354-L393) to justify descent only through established fields. Prove preservation of successful binding guards and then of successful evaluation. Independent repairs of aliased occurrences would lose the equality argument. Treat products and Q21's constructor-dependent fields as explicit extensions. This is a proof proposal, with no blanket equivalence assumed for arbitrary `Semantics` instances.

Start additively with the middle row, the three tests above, and a positive conservation test for `positive` retaining an arbitrarily large successor. Check joint agreement on atom-free examples. Then migrate the public name and capability statements, preserving a clearly named raw lemma layer. [N1](reports/REPORT-N1.md) leaves generated typedness, dynamic paths and the generated product connection open. Do not commit to the current path-only representation of `SortCtx` as a permanent public interface.

## 2. Corrections to #79 before merge

| Priority | Passage | Suggested correction |
| --- | --- | --- |
| High | D12 and Meaning | A constrained round is exhaustive exactly when the flags are clear **and the refused list is empty**. Preserve the no-run status for an empty schedule. Limit the coherent-only formula in Meaning to the binding layer. State the joint formula and qualify the coverage theorem there too. |
| High | L14, D36, D37 | Every **witnessed** result has a joint model under the stated program hypotheses. An unresolved candidate can denote the empty relation. Say that N1 emits contexts for the supported static paths and transports instances for connected types. |
| Medium | L7, D25, plan 9 | The chunked binding round starts at most `max k 1` tasks, one per live chunk. The pruned parallel implementation still starts a task per frontier worker. |
| Medium | D14, Q18 | The round bounds solver fuel allocated. Report calls separately. The credit schedule exists. A general eventual-resolution theorem remains open. |
| Medium | L15, D32, D35, D38 | Distinguish registered `source`, hand pairings, and joint pairings. State the order result for the checked examples and distinguish denotational equality from bounded observations. |

**Why D12 matters.** A second posting under the same key with a different payload can drop the path and record a refusal. No narrowing cut, budget cut or unresolved leaf is needed. A caller checking just the flags could report no solutions for an invalid translation. Both [`BSearchResult.exhaustive`](../KicsLean/BranchSearch.lean#L158-L160) and [`PSearchResult.exhaustive`](../KicsLean/BranchPrune.lean#L355-L356) already protect the caller. Use the existing `b3_other` and `b10_dead` controls from [C3a](reports/REPORT-C3a.md) to check any public absence API. Show the refused key and reason to the user. More credit cannot repair a key collision.

**Why the qualifications matter.** [`searchPStages_complete`](../KicsLean/BranchRounds.lean#L395-L406) assumes refinement, a lawful monotone probe, goodness, typedness, a nonempty schedule and an exhaustive last result. Its conclusion covers coherent **sorted** joint solutions at that fuel and above. The claim in D12 about arbitrary coherent valuations belongs to the older setting. Reading D12 with D37 should never require a caller to guess which quantifier applies.

## 3. Judgement on the merged work

### #63–67 · Evidence, provenance and observation

**#63** makes accidental use of the unproved list and pair unifiers less likely. Keep the explicit experimental scope. When enabling another connection, require laws for the actual selected unifier, including preservation of scope and sort compatibility. Namespace visibility alone cannot supply those laws.

**#64 and #66** resolve both earlier capsule counterexamples at different levels. The ordinary membership quotient identifies `[0]` and `[0, 0]`, so their derivation counts cannot be recovered from that result. A finite set may still have a cardinality. The counted path has a weaker trust boundary. [C2 §4](reports/REPORT-C2.md) demonstrates why a proposition indexed by compiled code can transfer between definitionally equal programs with different origins. Describe D24's source check as a generator check backed by an audit. A client importing the library does not thereby obtain a kernel proof of source provenance.

N1 makes it tempting to replace the audit with a check for data sites. Keep the audit until a theorem connects the recorded sites to the source and the generated computation. A free Boolean eliminated by a match and a written choice can produce the same target tree. N2 controls assignments to IDs. It cannot recover where an ID came from.

**#65 and #67** improve the meaning of the evidence display. The fixed extracted term and constructor check exclude a convenient but wrong specification. The reader remains trusted. Extend [registration](../Cleap/Meta/Capability.lean#L180-L221) so the declaration fixes the reading, context, encoding and program together. Test that a binding proof about a cut at a true atom cannot certify the joint result. Even a correct theorem about an empty binding denotation is the wrong evidence for that request.

### #68–73 · Constraints, pruning and rounds

**#68–69** vindicate D37. A valid log can be inconsistent, while the structural map still admits a model. The binding evaluator's cut on encountering an atom repairs false exhaustion. Keep this conservative fallback even for apparently trivial guards. A public runner should identify an unsupported theory path so that callers understand why repeatedly increasing narrowing fuel may never help.

**#70–71** make a useful distinction between a snapshot for coverage and accumulated positive evidence. [`searchPStages_present`](../KicsLean/BranchRounds.lean#L350-L363) gives a joint instance at the recorded fuel. Repeated observations across stages are neither additional derivations nor extra elements of a counted capsule. A later starved round can legitimately yield a poorer snapshot. Keep the witness history out of the count API.

[`fee` and `prune`](../KicsLean/BranchPrune.lean#L296-L309) charge fuel to children with nonempty logs, including after bindings or choices. [`leafCall`](../KicsLean/BranchPrune.lean#L358-L378) counts a nonempty log even at zero remaining fuel. Thus `calls` can be positive with `spent = 0`. State the unit of D14 in terms of fuel, with separate accounting for rebuilding stores and checking certificates. Use [`b6_starved`](reports/REPORT-C3b.md) to compare a leaf reserve with the current policy.

For L19 distinguish reaching a candidate, covering a concrete solution, and obtaining a checked witness. [`fairPStages`](../KicsLean/BranchRounds.lean#L232-L235) grows nodes and credit only with positive bases. Even then a solver that always returns unknown cannot witness a satisfiable nonempty log through that route. Prove eventual delivery of a specified leaf allowance along a fixed finite path under bounded splits and fixed guard charges. Require a separate solver progress hypothesis for eventual resolution. This avoids promising a decision procedure for every future theory.

**#72–73** give atoms an explicit source interpretation and separate syntax from overloaded Lean arithmetic. Preserve demand before algebraic simplification. [`linK`](../KicsLean/AtomGuard.lean#L31-L39) still inspects an operand with coefficient zero. As a regression, bind `x` to failure and ask for zero guarded by `0 * x = 0`. Dropping the operand before demanding it could turn failure into success. Pair this with an unused failed binding and a successful ground operand. The [reader](../Cleap/Bridge/Extract.lean#L273-L302) accepts variable operands only, so retain the distinction between executable surface terms and the paired fragment.

### #74–78 · Scaling the proofs

**#74** is the prerequisite for N2. [`emitSortCtx`](../Cleap/Meta/Lift.lean#L1055-L1085) can decline to emit a context. Test the negative capability report on `twice` and `useTwice` alongside successful transport for `twoGuards`. Generate typedness next. Preserve separate tests for live fields and repeated guard keys.

**#75** proves equality with the pure model, a good way to isolate scheduling. [`chunksOf` and `taskCount_le`](../KicsLean/ParallelTasks.lean#L45-L98) allow one live chunk when `k = 0`. Decide whether zero means a minimum of one or inline execution and test that case. Apply the same contract to [`parPTasks`](../KicsLean/BranchPar.lean#L278-L285) before advertising a general cap. Task count gives no bound on repeated prefix work or elapsed time.

**#76** makes the right choice for the first recursion rule. Recursing on the value avoids re-running a nondeterministic scrutinee. Test a choice of two numerals where the step observes both predecessor and recursive result, excluding mixed histories. Keep the quoted partial predecessor case too. [N3](reports/REPORT-N3.md) pairs hand-written terms for recursion and checked conditionals. The reader does not yet extract them. [`d35_order_operational`](../Cleap/Bridge/CheckedPaired.lean#L119-L126) proves two pairings and different exhaustiveness at fuel 4. This supports an order-free source observation and a specified operational order. It does not prove that all reorderings preserve bounded results or work. A client seeking a proof of absence has a real reason to care about the order.

**#77–78** are the strongest advance toward scalable translation validation. [`pval_iff`](../Cleap/Bridge/PVal.lean#L90-L141) justifies the second interpretation at total results. It collapses cut and failure to bottom, so keep it out of proofs about exhaustion. [`paired_of`](../Cleap/Bridge/PairComplete.lean#L690-L704) uses soundness at every fuel and completeness at one fixed fuel with `NatOnly`. The [eight pairings and two mutants](../Cleap/Bridge/AtomPairedGen.lean#L351-L487) are substantial evidence for the rules.

The fixed fuel is a useful sufficient condition for this fragment. It is too strong as a general interface for recursion. A query that needs successively deeper narrowing to reach each larger numeral may cover every numeral without a single round covering them all. Before combining N3 and N4, allow the completeness fuel to depend on the source derivation. Recover the current rule by a constant choice of fuel. This keeps the source fuel-free and gives a constructive route from finite derivations to search bounds.

## 4. Recommended sequence and verification

1. Correct the claims in #79, especially D12. Preserve the split between validity, satisfaction and witnessed presence.
2. Introduce the sorted binding relation and prove conservation for the reference fragment. Generate context evidence and make unsupported cases visible.
3. Bind public capabilities to the intended interpretation. Require the same joint valuation across the residual, theory log and result. Reuse this boundary for constrained capsules.
4. Generalise the pairing rule for recursion and prove the credit-delivery lemma independently of solver progress.

I reviewed the changed-file inventories and PR descriptions for #63–79, the relevant implementation, theorem statements, reports and proposed DESIGN changes. GitHub CI reported success on all 17 reviewed heads. Lean and Lake were unavailable locally. The proposed tests and conservation argument above have not been mechanised. This review changes documentation only.
