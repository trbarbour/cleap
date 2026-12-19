# Task brief: step V11 (the joint source theorem, generated; the milestone closed)

19 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-NEG2-S10-V9-V10-E5-P10-P11.md` (its sections on the milestone and on V9, and step 2 of its order), `doc/reports/REPORT-V9.md`, `doc/reports/REPORT-P11.md`, and `doc/DESIGN.md` D34, D38, Q26

## Goal and scope

**Start this step when step B8 has merged.**

The emitter of step V9 (`#logic_pair_source`) refuses the milestone query, for two reasons. Its rule (`env_guard_rule`, `Cleap/Bridge/PairEnvGuard.lean`) assumes a result built with `.mk` from two scalar fields, and `qa` returns a pair variable. And it assumes a guard with the binding meaning (`holds`), where an atom on a projection needs the joint one.

Parts, in stop order:

- **V11.0** The refusals today, pinned.
- **V11.1** A free pair as one root, with a realisation law for its projections.
- **V11.2** A guard with the joint meaning.
- **V11.3** The rule factored into a guard reader and a result reader.
- **V11.4** The emitter; `qa`'s hand proof deleted.
- **V11.5** Mutants, and a root read outside the result.

You may edit `Cleap/Bridge/PairEnv*.lean`, `Cleap/Std/ProdProjSem.lean` (additions), the emitter, and P11's client and query modules. `doc/TASK-P12.md` edits the key and legality generators, `doc/TASK-V12.md` edits `Cleap/Bridge/Regions.lean` and the support modules; don't edit those.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** A change that adds generated declarations merges `main` and re-pins `Cleap/Bridge/AuditAll.lean` before review. Do not edit `doc/DESIGN.md`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| J1 | The free pair | One root. Its meaning is given by a realisation law: a valuation realises the pair as `(a, b)` exactly when it realises its two projections as `a` and `b` (from `hole_semA_iff` and `hole_fields`). Two fresh scalar holes are **not** an implementation of it: they give the same closed answers and break sharing with any other reader of the root. **Amended after `doc/REVIEW-S11-V12-G1-P12-E6.md`:** the law is proved compositionally, so that it recurses into a nested pair. Its reverse direction recovers the parent's shape and both children's decodings from typing and coherence; equality of two independently decoded children doesn't supply the parent's constructor. |
| J2 | The guard | Its truth is the atom's truth at the valuation, with the joint meaning. The subtrees the atom refers to are among the guard's reads. |
| J3 | Key and truth apart | That a guard's key is the one the lift allocated, and which locations decide its truth, are two lemmas. Neither is derived from the other. The first is a proof about the generator's key allocation; the second is a generic dependency lemma for the evaluation of an atom. |
| J4 | Two readers | The rule takes a guard reader and a result reader. A result that is a variable discharges the result reader directly from the environment; it isn't rewritten as `.mk (fst p) (snd p)`. V9's rule for a built pair becomes an instance. |
| J5 | More readers | A fold in which each step preserves every earlier reader's observation, with one final witness. No lemma indexed by the number of readers. |
| J6 | What stays | `PairEnvKit` over every coherent, well-typed valuation, and the rules over valuations built from roots. No migration of `CmpF`. |
| J7 | Demand under simplification | The emitter's simplification of an atom never removes the last demand on a scrutinee (`headDemands` keeps its demand argument). A test that fails if it does. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| K1 | J1's realisation law, in the owner | Required for V11.1 |
| K2 | J2: the guard rule with the joint meaning; J3's two lemmas | Required for V11.2 |
| K3 | J4: the factored rule; `env_guard_rule` derived from it | Required for V11.3 |
| K4 | `qa.sourceA`, generated, with the statement of `qa_sourceA` (`Iff.rfl` or `rfl` against the hand statement before it is deleted) | Required for V11.4 |
| K5 | `qa.correct_at.<schedule>` through step B8's command, in a client that contains no proof about `qa` | Required for V11.4. **This closes P11.6.** |
| K6 | The same for P11's three alias queries, if their reads are in the fragment; otherwise a pinned refusal for each one: `m6` (sharing: exactly the diagonal), `m7` (a second post through the alias; it is satisfiable, with the witness `[2, 2]`) and `m8` (the contradiction: `m7` with the upper bound added; absence) | Wanted |

## Tests

| Id | Test |
| --- | --- |
| T1 | Swapped fields (`atom!(1 ≤ p.2) &> p` against `qa`'s specification): the generated theorem for the mutant doesn't prove `qa`'s statement; the claims command refuses. |
| T2 | Independent roots: a program that posts on one free pair and returns another. Its generated source theorem admits `(0, 0)`; source soundness against `qa`'s reading is refused. |
| T3 | The root read outside the result: `let p := free; atom!(1 ≤ p.1) &> (p, p.1)` or the nearest form the surface accepts. Every represented value has its third number equal to its first. With J1 replaced by two fresh holes in a scratch copy, this test fails; record that run. |
| T4 | J7's test. |
| T5 | V9's queries, unchanged statements. |

## Acceptance criteria

1. `qa_sourceA` is gone from the repository, or kept in a test as the reference for K4 only.
2. The fresh client of step B8 holds: the query, one emitter command, one claims command.
3. Axioms of generated declarations: at most `propext`, `Quot.sound`.
4. The audit and the registration fixture cover what the emitter emits.

## Out of scope

A graph test in which the input pair is fixed and returned under a guard: it follows this step and step G2 (`doc/TASK-G2.md`), and is the stronger test, since it checks more than correlations of the output. Direct unification of two fields (`p.1 =:= p.2`), a change to D10 of its own. Sums. Recursion over pairs. The display of answers.

## What to report back

`doc/reports/REPORT-V11.md`. Design findings matter most: whether the realisation law is enough for a nested pair; whether J3's separation costs a lemma per atom shape or one per owner; what K6 needed. `doc/TRACE.md` section 99 is reserved.
