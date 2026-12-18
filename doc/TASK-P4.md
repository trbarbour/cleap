# Task brief: step P4 (prototype of a pair result: one step of simulation, and a common model)

18 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-B3-K3-P3-S5.md` (P3, and item 4 of its order), `doc/reports/REPORT-P3.md` (F3, F6), and `doc/DESIGN.md` D28, D41, D42, L14, L17, L24, Q24

## Goal and scope

Step P3 specified what a pair result means: the joint relation under one valuation (`Cleap/Std/ProdJoint.lean`). REPORT-P3 F6 plans the instances by taking a map from each field's `Completes` and uniting them, with a lemma that a probe's value survives extension of the map. Astra reads the two obligations of `Completes` apart and finds a different plan, and a hazard.

The hazard was run before this brief, on Lean 4.25.0 at `0b0d0fe`:

```lean
def i : ID := .prog [0]
def raw : Prod.L N.L (Prod.L N.L N.L) := .mk (.hole i) (.hole i)   -- a number hole and a pair hole at one root

theorem no_common (g : GTerm) : ¬ ((N.L.decode g).isSome ∧ (decodePair N.L N.L g).isSome)   -- axioms: propext
#eval Normalize.probe (α := Prod.L N.L (Prod.L N.L N.L)) [] raw    -- a value
```

The probe returns the raw pair as a value under the empty map, and no tree at that root decodes as both a number and a pair. So `has_instance` can't hold for this term. Generated, typed programs don't produce it; the class as it stands gives `has_instance` no typing context to say so.

This step is a prototype, by hand, on one small product. It decides what the interface needs before any generator or instance hierarchy is extended.

Parts, in stop order:

- **P4.0** Pin the hazard and two companions.
- **P4.1** One step of simulation for a pair.
- **P4.2** The common-model lemma.
- **P4.3** A recommendation: where consistent root types and compatible decisions are carried.

Four tasks run beside this one (`doc/TASK-V4.md`, `doc/TASK-B4.md`, `doc/TASK-K4.md`, `doc/TASK-S6.md`); none edits the product owner.

You may add modules under `Cleap/Std/` and tests. Don't change `Completes`, `Agrees`, `Semantics`, `Normalize` or any class of the runtime, and don't add instances of them for `Prod.L`; state the pair's obligations as theorems beside the classes.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| Q1 | `simulate` | A coherent satisfying valuation is given, and one step is asked. In the constructor case: simulate the left field at the current map. If it requests a child, lift that child through the pair's probe. If it yields a value, simulate the right field at the very same map. After a child step the search probes the pair again. Prove the probe and children equations first, the demand and assumption cases included. No union of two terminal maps. |
| Q2 | `has_instance` | A common valuation is constructed. Two existence proofs don't combine, and `Agrees` relates evaluations without promising that decoding succeeds. Try a stronger field lemma: an instance under a **specified** common completion of the map that is compatible with the root types. |
| Q3 | Defaults | The scalar normal-form proofs complete a map with `D.model`, whose nullary default can't decode as a binary product. A fresh product hole needs a default of its shape. A repeated scalar hole must get one value at all its occurrences. |
| Q4 | Where typing comes from | Either a stronger goodness for pairs that really suffices for every map the class allows, or a typed variant of the obligation that carries the context. Decide by which the two proofs above actually need; don't choose first. |
| Q5 | Stability | If a stability lemma is used, say what is preserved. Resolving a hole to zero changes the residual syntax; a map extension that picks a binary constructor for a number hole can satisfy the same valuation and defeat number decoding. Ask for compatible reachable refinements, or a premise of semantic success, and prove only the observational property a consumer needs. |
| Q6 | Order of exposure | The equal relation in either order is about successful values (`semSndFirst_value`). Nothing here swaps evaluation order where a field fails or diverges. |
| Q7 | `LawfulAlts` | Stays open for pairs with the instances (REPORT-P3 F3). |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| B1 | The hazard: `no_common`, and the probe's value on `raw`; hence no joint instance of `raw` under any valuation | Required, pinned |
| B2 | For a pair of two number fields: the probe and children equations of the pair in terms of the fields', all five probe outcomes of the left field | Required for P4.1 |
| B3 | **One step.** Given a coherent valuation that satisfies the map and a successful joint meaning, the pair's probe gives a value, or a child that the valuation satisfies and under which the meaning is unchanged | Required for P4.1 |
| B4 | **The common model.** For a typed pair of number fields that the probe returns as a value under a map compatible with the context: one valuation that satisfies the map, is well-typed, and gives both fields an instance | Required for P4.2 |
| B5 | The same with a field that is itself a fresh product hole (a shaped default), and with one scalar hole used in both fields (sharing kept: the instance is on the diagonal) | Required for P4.2 |
| B6 | Two fields guarded by `x = 0` and `x = 1` for one bit: B3 never reaches a value under any valuation, and B4's premise fails | Required, as the control |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| E1 | The hazard under a context that types the root as a number, and as a pair | Rejected by whichever premise P4.3 recommends, in both cases |
| E2 | A map extension that decides a number hole with a binary constructor | The premise of B4 fails; pin how |
| E3 | `(zero, failed)` | No total instance; the left field's step still gives zero to a consumer that selects it |
| E4 | P3's I6 and I7 | Unchanged |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit re-pinned.
- [ ] P4.0: B1, B6. P4.1: B2, B3, E3. P4.2: B4, B5, E1, E2.
- [ ] P4.3: a section of the report that names one of Q4's two options, with the hypotheses the proofs used.
- [ ] No instance of a runtime class for `Prod.L` is added.
- [ ] `doc/TRACE.md` gains section 65. `doc/reports/REPORT-P4.md` is added.

## Out of scope

- Instances, generators, and `source` for pair results.
- Field atoms on a pair (the joint step with `doc/TASK-S6.md`).
- Sums (Q21).

## What to report back

In `doc/reports/REPORT-P4.md`: the status of each criterion and theorem; **design findings** against D41, Q24 and Q1–Q7, with evidence (this matters most). In particular: the exact hypotheses B3 and B4 used; whether one of them is strictly easier with a typed variant of `Completes`; whether scalar types would also be better served by that variant; and what the generator would have to emit. Don't edit `doc/DESIGN.md`; propose changes in the report.
