# Cleap progress review after step 2b

14 December 2026 · Codex review

**Recommendation.** Continue with the valuation semantics and unification proofs in step 2c. Run the independent elaboration experiments alongside them. The prototype has established a useful result about stability under increasing fuel. The main outstanding question is whether a stable search result covers every semantically possible answer.

## 1. Scope and repository state

This review covers the implementation at [79a3fff](https://github.com/trbarbour/cleap/commit/79a3fff7377ce186e41d3e26ee8f9c9618993a57) and the [design at 2fefc1d](https://github.com/trbarbour/cleap/blob/2fefc1dc81f2404b6504740152bc9f22f1cf9dee/doc/DESIGN.md). I checked the GitHub CI results and read the Lean sources and prototype reports. I did not rerun the Lean build locally. Examples below are schematic unless identified as repository tests or proofs.

| PR | Work | Status at review |
|---|---|---|
| [#1](https://github.com/trbarbour/cleap/pull/1) and [#2](https://github.com/trbarbour/cleap/pull/2) | Initial implementation and build infrastructure | Merged |
| [#3](https://github.com/trbarbour/cleap/pull/3) | Prototype steps 1–2, proofs and measurements | Merged |
| [#4](https://github.com/trbarbour/cleap/pull/4) | Design revisions following the earlier review | Merged |
| [#5](https://github.com/trbarbour/cleap/pull/5) | Unification fixes, flags, early termination and proofs | Merged, [CI passed](https://github.com/trbarbour/cleap/actions/runs/49196653775) |
| [#6](https://github.com/trbarbour/cleap/pull/6) | Valuation semantics, n-ary choice and unification specification | Open, [CI passed](https://github.com/trbarbour/cleap/actions/runs/49199589141) |

**Publication note.** PR #6 subsequently merged. [PR #7](https://github.com/trbarbour/cleap/pull/7) added the [step 2c brief](TASK-2c.md) and [step 3 experiments](TASK-3x.md), and clarified arity checking in `sem`. The findings below retain the original review scope. The briefs describe planned work, separate from the evidence in [REPORT.md](reports/REPORT.md) and [REPORT-2.md](reports/REPORT-2.md).

## 2. Progress against the original review

| Concern | Assessment after step 2b |
|---|---|
| Agreement on deterministic inputs | Useful proofs for two functions. Source-level correctness remains open |
| Rigid lifting changes semantics | Addressed in the design |
| Skeletons can justify invalid assumptions | Revised design awaits implementation |
| Structural recursion through suspended choices | Demonstrated for prototype types |
| General structural lifting | Open |
| Fuel monotonicity alone is insufficient | Stronger refinement and stability results proved |
| Occurs check and aliasing decided variables | Implemented and tested |
| Reference semantics of unification | Specification under revision |
| Higher-order sharing | Addressed in design, awaiting implementation |
| Proof-carrying types | Scope appropriately restricted |
| Constraint solvers | Improved specification, awaiting implementation |
| Independent search flags | Implemented |
| Duplicate suppression | Implemented, with a remaining correctness issue in section 6 |
| Encapsulated search | Appropriately restricted in design |
| Suspension performance | Initial measurements completed |

## 3. What the prototype established

### Structural recursion

[Lifted.lean](../KicsLean/Lifted.lean) demonstrates structural recursion on ordinary data and through suspended choice children, outer recursion on narrowing fuel, auxiliary matchers and unification continuations. This substantially reduces the risk of the runtime representation. Automatic generation for arbitrary supported definitions remains a separate experiment.

### Refinement and early stopping

The approximation relation supports increasing both fuel and the information available in an argument.

$$
n \le m \land x \sqsubseteq x' \implies f^L(n,s,x) \sqsubseteq f^L(m,s,x').
$$

This stronger form composes across calls. In [Proofs.lean](../KicsLean/Proofs.lean), `Refining.searchAt_stable` establishes that a round with no narrowing cut repeats at every larger fuel for a refining program and a fixed node budget.

[Measurement M3](reports/REPORT-2.md) counts all nodes visited across rounds for `add x y =:= 10`.

| Maximum fuel | All rounds | Early stop |
|---:|---:|---:|
| 4 | 30 | 30 |
| 8 | 57 | 57 |
| 16 | 91 | 91 |
| 32 | 125 | 91 |
| 64 | 159 | 91 |

At fuel 64 the saving is about 43%. Once this example reaches an exhaustive round, raising the maximum fuel no longer increases its node count.

### Counterexamples and independent checks

The formal counterexample `theoremE_arbitrary_map_counterexample` is particularly valuable. Consider a fresh Peano variable `x` and the query `guard (x =:= succ x); return 1`. Search rejects the cycle, yet an arbitrary cyclic decision map lets the evaluator return 1. Quantifying over such maps gives the language spurious answers.

The [reference unifier](../KicsLean/Reference.lean), approximately 29,500 comparisons reported for U11, and dedicated [regressions](../KicsLean/Tests.lean) provide useful independent evidence. The [build audit](CHECKS.md) checks the compiled environment for prohibited mechanisms and unexpected dependencies.

## 4. Valuation semantics in PR #6

The proposed meaning of a lifted computation is

$$
\operatorname{answers}(t)=\{v\mid\exists n,\sigma.\ \operatorname{sem}(\sigma,t_n)=\operatorname{value}(v)\}.
$$

A coherent valuation assigns finite ground terms. A decision map describes a set of such valuations. Each symbolic result represents its ground instances under the valuations satisfying its map. This also gives arithmetic constraints a natural interpretation later.

### 4.1 Specify the sorts of valuations

The reference term algebra uses constructor numbers and argument lists. `Nat.zero`, `Bool.false`, `List.nil` and `Unit.unit` can all have index zero and arity zero. A finite tree of the wrong shape can also be assigned to a Peano variable unless the semantics rules it out.

For each active variable, require that its assigned term has the expected sort, recursively including its fields. Possible implementations include a constructor signature with argument and result sorts, context-indexed valuations, or an untyped unifier with a separate well-sortedness predicate and preservation theorem. I favour the last approach for the prototype.

An existence theorem over an untyped term algebra can still be useful. State separately how it produces valid ground inhabitants of the supported Lean types. Account for inhabitance when generalising beyond the prototype.

### 4.2 Distinguish identifier kinds

Program choices select branches. Narrowed variables denote constructor terms. Theory variables will denote values in particular domains. An illustrative specification context could use

```lean
inductive IDKind
  | choice (branches : Nat)
  | variable (sort : SortId)
  | theoryVariable (sort : SortId)
```

This information can live in the proof context if the runtime representation does not need it. Define legal assignments independently of the decisions a particular search makes.

### 4.3 Constrain active descendants

If `σ(i) = C(t₀, …, tₖ₋₁)`, coherence requires `σ(i.child j) = tⱼ` for each `j < k`. A list assigned `nil` has no active head or tail. A list assigned `cons a as` has both. Terms and maps must not depend on inactive descendants. Make the Q14 hypothesis explicit in the first theorem statements and later show that generated code satisfies it.

### 4.4 State agreement by outcome

With an empty map, `eval` can return an open hole while a ground valuation assigns it 42. It can also stop at an undecided choice where a valuation selects a branch. Literal equality of evaluator outputs cannot cover both cases.

| Operational result | Semantic obligation |
|---|---|
| `value a` | Every satisfying valuation gives the corresponding ground instance of `a` |
| `fail` | Every satisfying valuation fails |
| `cut` | Establish the corresponding cut under the specified evaluation order |
| `need i` | Permitted decisions cover all satisfying valuations |
| Missing guard bindings | Adding the bindings preserves all and only valuations satisfying the guard |

The last two rows provide local coverage lemmas for a completeness proof. Prove separately that each reported answer has at least one instance. Otherwise a claim about every instance can hold vacuously.

## 5. Unification is the immediate proof challenge

The implementation records constructor arities, canonicalises aliases, reconciles decided arguments, checks occurrence and emits parents before their children. PR #6 correctly recognises that `Reference.Built` alone admits invalid maps. For example, an entry for the child of an otherwise undecided `x` can conflict with later binding `x` to 2.

### 5.1 Check both endpoints of aliases

Consider `x ↦ alias (0 :: y)` with `y` undecided. The entry key is a legitimate root. Its target refers to an argument of a constructor that has yet to be selected. If `y` subsequently becomes zero, that child does not exist.

Apply the scope invariant to alias targets as well as keys. Test aliases to children of undecided variables, nonexistent children of nullary constructors, out-of-range children, descendants below aliases and descendants whose representatives change after a merge. Separate malformed inputs that should be rejected from valid inputs requiring canonicalisation.

### 5.2 Prove the internal fuel bounds

[Search.lean](../KicsLean/Search.lean) uses `D.length + 1` to bound several recursive walks.

| Operation | Behaviour at zero fuel |
|---|---|
| `canonF` | Returns the current path |
| `occursF` | Reports occurrence |
| `addAliasF` | Reports failure |
| `resolve` | Reports failure |

The bounds look plausible on the intended acyclic representation. Prove they suffice on admissible inputs. If a legitimate walk reaches a fallback, a valid solution could disappear while the search claims exhaustive failure. During development, a distinct exhaustion outcome would expose that risk.

### 5.3 Expand differential testing

U11 compares generated systems of equations. Its domain differs from the set of all maps admitted by `Reference.Built`. This explains how passing comparisons can coexist with a false general specification. Generate well-scoped starting maps directly, apply additional equations and compare the represented solution sets. Include order permutations and the alias-target cases above.

### 5.4 Separate substitution semantics from storage

Consider a mathematical substitution or finite system of equations `S` and a relation `Represents D S` for the implementation map `D`. Prove that binding and canonicalisation preserve the intended solutions. This isolates the proof obligations for later changes to persistent maps or union-find.

## 6. A concrete duplicate-suppression issue

`searchRounds` filters new answers by comparing their maps with earlier answers using `sameAs`. The ordinary `search` interface accepts a `Program α` without a refinement proof. Consider this schematic program.

```lean
def badProgram : Program N.L :=
  fun n _ =>
    if n = 1 then .zero
    else .succ .zero
```

At fuel 1 it returns zero under the empty map. At fuel 2 it returns one under the same empty map. The filter suppresses the second value. The union over fuel contains both values. Returning zero alone is sound but incomplete.

The lack of refinement already prevents early stopping. It also undermines map-only duplicate suppression. Prefer `Refining` for the public iterative-deepening API and retain an unrestricted single-round debugging API. Alternatively report unrestricted rounds independently or require a weaker proof sufficient for deduplication. In the refining case prove that equal maps justify dropping the later result.

## 7. Early stopping and budget exhaustion

The implementation stops on `r.flags.exhaustive`. PR #6 permits an earlier stop when there is no narrowing cut, nothing undecided and the node budget stays fixed. For the binding-only evaluator, stability can justify avoiding identical budget-limited traversals.

**Keep the budget-cut flag on the returned result.** Repetition at a fixed budget says nothing about the unexplored part of a larger search. Revisit the optimisation when theory solvers arrive. Additional solver fuel could enable a deduction even without further narrowing.

## 8. N-ary choices

The proposed constructor `choice (i : ID) (ars : List Nat) (alts : Nat → T)` supports types with one or many constructors. Carrying the arities on the node solves a real problem. A function narrowing a Peano variable can return a Boolean choice, so the result type alone cannot supply the original constructor arities.

The function field has infinitely many possible indices. The operational traversal is finitely branching because it visits only `k < ars.length`. Use that bound explicitly in the finiteness argument. Ensure agreement of the selected constructor index and arity.

Experiment with `alts : Fin ars.length → T`. It excludes invalid alternative indices by construction, at the cost of dependent typing in generated code and proofs. Compare recursion, refinement, equality and code generation before choosing. The `Nat` representation remains reasonable with consistent bounds checks.

## 9. Proof status at the reviewed revision

| Property | Evidence |
|---|---|
| Structural termination of implemented core definitions | Checked by Lean |
| Refinement of prototype lifted functions | Proved |
| Operational justification of returned answers | Proved against `eval` |
| Stability without a narrowing cut | Proved for supported refining programs at fixed budget |
| Early stopping relative to running all scheduled rounds | Proved for the current model |
| Deterministic adequacy of `add` and `not` | Proved |
| Exhaustiveness over arbitrary maps | Refuted by formal counterexample |
| Semantic correctness of unification | Pending |
| Nonemptiness of each symbolic answer | Pending |
| Denotational exhaustiveness | Pending |
| Correctness of automatic lifting | Pending |
| General theory solvers and arithmetic | Future work |

`theoremE_of_round_complete` reduces the remaining exhaustiveness argument to completeness of a single exhaustive round. That premise still needs proof. A stable search can repeat an omission indefinitely.

## 10. Source-level correctness

Four levels remain relevant. The programmer writes a source expression, the transformation generates a lifted representation, valuations interpret the representation, and search enumerates symbolic results.

If a faulty transformation assigns the same ID to both occurrences in `coin + coin`, valuation semantics and search can agree perfectly on `{0,2}` while missing 1. A separate source-level specification should eventually cover freshness, shared lets, failure, match demand, narrowing and variable scope. Begin with the first-order core. This need not delay step 2c.

## 11. Suggested next work

### Step 2c

1. Specify constructor signatures, identifier kinds and well-sorted terms.
2. Define coherent valuations and structural `sem`.
3. Define well-scoped maps including alias targets.
4. Prove preservation by binding and merging.
5. Establish canonicalisation correctness and internal fuel bounds.
6. Prove unification correctness against valuations.
7. Relate operational outcomes to semantic evaluation.
8. Establish per-round soundness, nonemptiness and completeness.
9. Derive full exhaustiveness.
10. Justify duplicate suppression across rounds.

Start with Peano numbers, then generalise to lists and pairs. Indexed families and arithmetic need not be solved simultaneously.

### Independent step 3 experiments

Prioritise lifted inductive generation, skeleton elaboration with preserved choice-site identity, recovery of imported `List.append`, multiple scrutinees in `List.zip`, higher-order `List.map`, accumulator recursion in `List.foldl`, and nested and mutual types. These experiments can inform language design while the unification proofs proceed. Defer substantial search optimisation until both efforts produce results.

## 12. Assessment of the design revision

Adopt valuation semantics, the separation of `eval` and `sem`, n-ary choices carrying arities, parent-first unification and the revised exhaustiveness goal. Keep the early-stop argument scoped to binding-only programs until theory coverage is established.

Four additions deserve particular attention.

- Specify identifier sorts and valuation well-formedness.
- Include alias targets in scope restrictions.
- State agreement between `eval` and `sem` separately for each outcome.
- Give a correctness condition for cross-round duplicate suppression.

## 13. Overall assessment

Confidence in the runtime representation and bounded first-order narrowing has increased. The prototype demonstrates structural definitions, provides strong experimental evidence for sharing and proves useful refinement and operational search properties. The finite-term unifier still needs a semantic proof. Certified arithmetic and CHR remain too early to assess.

The largest untested engineering risk is automatic lifting of existing Lean definitions. The largest near-term mathematical risk is proving that operational search covers all valid valuations. Pursuing the elaboration experiments alongside the semantic proofs will reveal whether either result requires changes to the other before the project invests heavily in optimisation.
