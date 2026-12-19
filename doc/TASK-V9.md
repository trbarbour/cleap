# Task brief: step V9 (the source rule for a pair result, generated; a guard as a third reader)

19 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-NEG1-B7-P8-P9-V8-S9-E4.md` (its section on P9, and item 3 of its order), `doc/reports/REPORT-P9.md` (F5, F6, F9, F10, proposals 1 to 5), and `doc/DESIGN.md` D34, D41, L15, L16, L17, Q24

## Goal and scope

Step P9 proved one source rule for a pair result: `SourceLevel.env_rule` (`Cleap/Bridge/PairEnv.lean`), over an environment of shared bindings, with the way a field extends the realisation as a parameter. The earlier lemmas are its corollaries. It is applied by hand, and one shape is missing.

`SourceLevel.guard_rule` (`Cleap/Bridge/PairOutside.lean`) covers a guard whose roots are disjoint from the pair's read set. A guard on the pair's own unknowns, as in `x =:= 0 &> (x, y)`, is a shared binding read by the guard and by a field. An independent witness for the guard could use `x = 0` while the result uses `x = 1`.

## What was checked before this brief

On Lean 4.25.0, in a scratch file:

```lean
theorem three_readers :
    (∃ x y : Bool, x = false ∧ y = false) ∧ (∃ x y : Bool, x = false ∧ x ≠ y) ∧
    (∃ x y : Bool, y = false ∧ x ≠ y) ∧ ¬ (∃ x y : Bool, x = false ∧ y = false ∧ x ≠ y)   -- no axioms
```

Three requirements, each two of them jointly feasible, all three impossible. So a proof that merges readers two at a time is inadequate for a guard and two fields; one final valuation and fuel must realise all three observations.

Astra's other points on step P9 were read against the tree and are decisions below: the realisation premise is conditional on both field derivations; fuel is raised at a fixed valuation (`j1_counterexample`); a read set is roots with whole subtrees (`Cleap/Bridge/PairFrame.lean`).

Parts, in stop order:

- **V9.1** The environment rule with a guard as a reader.
- **V9.2** Negatives for it.
- **V9.3** An emitter for a pair of scalars over shared bindings.
- **V9.4** The guard in the emitter.
- **V9.5** Registration as the query's source theorem.

Six tasks run beside or after this one: `doc/TASK-P10.md` and `doc/TASK-S10.md` (the search side; they edit the generator's goodness, bound, key and legality modules, and not the pairing generator), `doc/TASK-V10.md` (which edits `Cleap/Meta/PairTarget.lean` for a recogniser; **put this step's emitter in a new module** and don't edit `PairGen.lean` or `PairTarget.lean`), `doc/TASK-NEG2.md`, `doc/TASK-E5.md`. `doc/TASK-P11.md` joins this step's source theorem to the search in its last part.

You may add modules under `Cleap/Bridge/` and one generator module under `Cleap/Meta/`, and add tests. Don't change `SourceLevel`, `SourceLevel.env_rule`, `MergeExt`, the three standard extensions, `guard_rule`, or the capability module's registration check.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| W1 | The general rule | `SourceLevel.env_rule` is the rule; `pair_indep`, `pair_share` and `pair_of_joint` stay as convenient forms. |
| W2 | The guard | A reader of the realisation, with the same protection as a field. The rule's conclusion is from **one** final valuation and fuel that realise the guard's success and both fields' values. A guard confined to protected roots is transported by agreement and refinement. A guard that allocates private choices needs its own extension and merge obligation, stated as a hypothesis. |
| W3 | The realisation premise | Conditional on the derivations that use it: both fields', and the guard's. An unused binding that fails is never asked for a total value, and no partial approximation is asked to be realised for its own sake. |
| W4 | Which extension | The weakest the merge proof supports: unchanged for a reader with no private unknown; agreement on a protected set for one with private roots, with read sets and monotonicity at a fixed valuation; the unconstrained one only with a gluing hypothesis, which shows joint existence and no independence. The emitter chooses by syntax and says which it chose. |
| W5 | Fuel | Raised at a fixed valuation (`Mono`). Monotonicity of a field's answers is not accepted as the hypothesis. |
| W6 | The emitter's first shape | A pair of two scalar fields over let-bound unknowns: the shape `nest_rule` proves by hand. The emitter checks the actual shape of the lifted term, a constructed pair at every fuel, against what the rule requires, and refuses anything else by name. |
| W7 | What the emitter supplies | Read sets by evaluation of the support predicates; `Mono` for a field constant in fuel; the realisation from the shared terms' values; each field's soundness and completeness obligations from the existing per-field evidence. No obligation is bundled or hidden. |
| W8 | Choices | The emitter distributes no choice over the fields. If a later one does, it must keep the selector, the arity, the order of alternatives and the correspondence of payloads; that is recorded here as a condition, with the test below. |
| W9 | Registration | The generated theorem is registered as the query's `source` claim through the existing check. The typed route needs no conservation of raw answers, and none is added. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| L1 | The environment rule with a guard reader (W2), with `SourceLevel.env_rule` as the case of a guard that always succeeds | Required for V9.1 |
| L2 | `x =:= 0 &> (x, y)` by L1: its observations are the pairs `(0, j)` | Required for V9.1 |
| L3 | A guard and two fields whose requirements are those of `three_readers`: each two merge, and the pair has no observation; L1's joint premise fails and the theorem says where | Required for V9.2 |
| L4 | A guard that reads `x` with a witness independent of the fields': the pair it would claim, `(1, j)` under `x =:= 0`, is not an observation | Required for V9.2 |
| L5 | A choice between `(0, 0)` and `(1, 1)` pushed into the fields at one shared ID with the second field's table reversed: the anti-diagonal, not the diagonal; it fails `SourceLevel` against the source, with `(0, 1)` named | Required for V9.2 |
| L6 | For `nestQ` and for a query of two scalar fields over one shared unknown and one private: `q.source`, generated, with the same statement the hand proofs have | Required for V9.3 |
| L7 | For L2's query: `q.source`, generated | Required for V9.4 |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| M1 | A pair below a choice, a pair cut by fuel, a pair with a recursive field | Each refused by the emitter, naming the shape |
| M2 | The extension the emitter chose for each field of L6's queries | Reported; unchanged for a field with no private unknown |
| M3 | A pair of constants under a `let` whose bound term fails and is unused | Generated; the binding is not demanded |
| M4 | The generated theorems' evidence | No hand lemma about the query; axioms pinned |
| M5 | The registration of L6's and L7's theorems | Accepted as `source`; the record shows the typed route |
| M6 | The audit's inventory | The new generated names are audited |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit re-pinned after merging `main`.
- [ ] V9.1: L1, L2. V9.2: L3 to L5. V9.3: L6, M1 to M4.
- [ ] V9.4: L7. V9.5: M5, M6.
- [ ] No statement of step P9 changed; `PairGen.lean` and `PairTarget.lean` untouched.
- [ ] `doc/TRACE.md` gains section 93. `doc/reports/REPORT-V9.md` is added.

## Out of scope

- Atoms in a pair result: the joint meaning, where an atom's IDs count in a read set. Say what L1 would need there; `doc/TASK-P11.md` meets it.
- Recursive fields; a choice above the pair in the emitter.
- The raw route.

## What to report back

In `doc/reports/REPORT-V9.md`: the status of each criterion and theorem; **design findings** against D34, D41, Q24 and W1–W9, with evidence (this matters most). In particular: the statement of L1 and what the guard's reader needed that a field's doesn't; whether three readers generalise to any number; what the emitter had in hand and what it had to compute; what an atom guard changes; and what `doc/TASK-P11.md`'s join will need from this theorem. Don't edit `doc/DESIGN.md`; propose changes in the report.
