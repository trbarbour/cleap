# Report: step E1, parts E1.0–E1.4 (capabilities and generated evidence)

16 December 2026 · brief: `doc/TASK-E1.md` · PRs 45 (E1.0), 48 (E1.1–E1.2), 49 (E1.3), and the E1.4 PR · parts E1.5–E1.6 (tier 2 surface): `doc/reports/REPORT-E1-tier2.md`, PR 47

Every part E1.0–E1.4 is done. The headline result:

> For a query over connected types, the generator now proves **all three** capabilities that `Refining.search_exact` needs, with no hand proof: `iterates` (the bundle `q.R`), `good` (`q.good`) and, from them, `exact` (`KicsLean.Capability.exact_of`). This holds through tier 2 calls, nested match sites and recursive groups, and, since E1.4, for definitions with parameters, for every argument (`sumTo.R k`, `sumTo.R.good k`). Every generated proof depends on at most `propext` and `Quot.sound`.

## 1. Status

### Acceptance criteria

| Criterion | Status |
| --- | --- |
| `lake build --wfail` and every check of `doc/CHECKS.md` pass | Met on each PR (178 jobs on the E1.4 state); `lake test`: R9 finds 0 declarations needing `Classical.choice` |
| T0–T5 and T9, axioms pinned | Met (table below). T6–T8: PR 47 |
| `doc/TRACE.md` §18 | Rows per part, added with each PR |
| This report | This file |

### Tests and pinned axioms

`∅` means no axioms; `pQ` means `propext` and `Quot.sound`.

| Test | What | Where | Axioms |
| --- | --- | --- | --- |
| T0 | `#logic_capabilities` / `#logic_outcomes` pinned for the named queries; a declaration merely named `q.R` (or, E1.4, `f.R`) is not evidence | `Cleap/Tests/Capability.lean` (`twice`) | — |
| T1 | `e2b.R` under the default heartbeats; `e2c` gets evidence at `maxHeartbeats 100000` (half the default) | `Cleap/Tests/Combinations.lean` | ∅ |
| T2 | `c5.R` through a tier 2 call; `(c5.R.search 8).flags.exhaustive` by `decide +kernel` | same | pQ (bundle), ∅ (run) |
| T3 | generated `q.good` for `q`, `c5`, `e2b`, `sumTwo`, `positive`, `Bridge.e1b`; agrees with the hand proofs by `rfl`; `exact_of` from generated hypotheses only | `Cleap/Tests/Capability.lean`, `Cleap/Bridge/Capability.lean` | pQ |
| T4 | `sumTo.R : N → Refining N.L` generated (`R_eq`: it is R1's hand bundle, by `rfl`); `SumTo.covers_iff` restated over `sumTo.R` and the generated `sumTo.R.good` | `Cleap/Tests/SumTo.lean` | ∅; pQ |
| T5 | `Refining.not_answers_of_empty'` under `[MonoSem α β]`; R1's `cyclic` absence re-derived (`cyclic_absent'`) with the generated `N.L.instMonoSem` and `cyclic.good` | `KicsLean/MonoSem.lean`, `Cleap/Tests/OpenAnswer.lean` | pQ |
| T9 | `mixed` (unconnected `T`) reports `unsupported`; `starved` (`logic.evidence.maxHeartbeats 1`) reports `resources` | `Cleap/Tests/Capability.lean` | — |

The audit's pinned counts were changed deliberately in each PR, only by added generated **proofs** (generated definitions are unchanged in shape): the test library goes from 634 to 667 generated proofs, `SumTo` from 191 to 199, the bridge from 151 to 152. Every count is `none` or `propext + Quot.sound`.

## 2. What was built

* **E1.0.** `KicsLean/Capability.lean` fixes the statements (`Iterates`, `GoodAtEveryFuel`, `exact_of`); the bridge states `SourceLevel`. `@[logic_capability q cap]` registers a hand proof only if `isDefEq` matches the fixed statement (K2). `#logic_capabilities` gives outcome kinds (K3), rigid callees and axioms.
* **E1.1.** `KicsLean/RigidMono.lean`: monotonicity of tier 2 calls from law A2 alone (`KnownMono`); `deriving Lifted` generates `ApproxRefl` and `KnownMono` for connected types.
* **E1.2.** `cleap_mono` (`Cleap/Meta/MonoTac.lean`) replaces `solve_by_elim`: it walks the generated body and applies one lemma per head symbol (K4), stopping at callees' lemmas.
* **E1.3.** Goodness generic over `ScopeShape` (`KicsLean/GoodGeneric.lean`, `KicsLean/RigidGood.lean`): `GoodS Γ t := SW GuardOK Γ t`. `deriving Lifted` generates a scope predicate `T.L.SW` per connected type and its transport lemmas (`connectGoodness`, synchronous, rolled back as a whole on failure). `Cleap/Meta/Goodness.lean` proves `f.L.good` for plain lifts, `G_good_all`/`L_good_all` for groups (induction on `T.L.SW`, then on fuel), and `q.good`, by the same walker in "good" mode (`cleap_good`).
* **E1.4.** `f.R a₁ … : Refining T.L` and `f.R.good` for definitions whose parameters are all connected (`emitParamBundle`, `goodParamBundle`); `#logic_capabilities` reports them "for every argument", checking the run by `isDefEq`. `KicsLean/MonoSem.lean` makes "values survive refinement" a class, with instances for the references and one generated per connected type (`MonoSem.transport`).

## 3. Findings

**3.1 Evidence silently covered only the last group (fixed in E1.1).** `genGroup` overwrote the list of units, so `liftGroup` tried evidence only for the last group it generated. A definition with a nested match site had no evidence for the outer group and no message. The lifting state now keeps the main group and every site group; evidence runs innermost first. This affected `Bridge.e1b`, which now has every capability.

**3.2 Check C1 scans only git-tracked files.** `MonoTac.lean` passed `check-forbidden` locally while untracked and failed in CI (PR 48). New metaprograms must be added to the exempt list and to git before the local run means anything. The same holds for `check-classical`'s explicit module list (new: `RigidMono`, `GoodGeneric`, `RigidGood`, `MonoSem`).

**3.3 Proofs through tier 2 calls inherit `Quot.sound`** from the transport isomorphisms (`c5.R` is pQ, its run ∅). This is within L13, but a query's axiom profile now depends on whether it calls rigidly.

**3.4 Heartbeats.** Before E1.2, `e2b` needed `maxHeartbeats 1000000` (about 5× the default). With `cleap_mono` it runs under the default, and `e2c` under half of it. A nested `elabCommand` gets a fresh heartbeat budget, so the plain `maxHeartbeats` cannot starve evidence without starving lifting; the option `logic.evidence.maxHeartbeats` exists for that (T9).

**3.5 Goodness coverage.** After E1.3, every lifted function in the tests whose types are connected gets goodness; every remaining gap is a definition over an unconnected type (`List`, `Prod`, `Ordering`, polymorphic). `e1p` stays without evidence because it matches on `Prod.L`.

**3.6 A name collision must cost only the capability it blocks** (Codex on PR 49). Goodness names were first added to the runtime connection's preflight, so a constructor named `SW` would have disconnected the type entirely. Goodness names are now checked by `connectGoodness` alone (regression type `Sw`).

**3.7 Bundles need a supply.** A definition whose lift takes no `Supply` (no free variable, e.g. `addq`) gets no `f.R`; it is deterministic and reported as "monotone, but takes no supply". This is by design, not a gap.

## 4. Choices made (small, reversible)

* Goodness option A (Fable): reuse `ScopeShape.SW GuardOK` and generate `T.L.SW` as an inductive, rather than going through `toRef` at each use. Proofs stay syntax-directed over the lifted type.
* Parameter bundles only when every parameter is a connected type (embedded by `KicsLean.embed`); others get none, without a message.
* `MonoSem` is generated by transport from the reference, so it costs one line per type and no proof search.
* Capability rows for definitions with parameters say "for every argument" instead of inventing a universally quantified statement; K1's statements stay fixed per program.

## 5. What the next source slice needs

* `IsCase` per match site (E1.7, deferred): one generic `IsCase.sem` lemma covers all generated case functions, but each site is a fresh constant (REPORT-S2 finding 2).
* Connection of `Prod` (and other unconnected types) to a reference: the remaining evidence and goodness gaps (3.5) and R2's W3 (product-sorted variables) all wait on it. W3 stays out of scope here.
* Holes in the bridge, the generic sound/complete lemmas of J3, and `need` bounds.
