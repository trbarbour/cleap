# Step CA4A: one reusable proof about a generated function (23 December)

Source: `doc/REVIEW-CA3.md`, "How I would divide CA4", parts A and B and the generator mutation of part C, after Tim's message of 23 December that points to that review for the Agda work. Report `doc/reports/REPORT-CA4A.md`. All code is under `agda/`. Nothing in the Lean build changed. The rest of CA4 has not been started.

| Part | Requirement | Verified by |
| --- | --- | --- |
| `Meaning.Approximation`: `parts-exact`, `join-least`, `join-left`, `join-right` | A: approximation by structure, each part once, least joint demand; L15 | Agda, for all types and partial values |
| `Meaning.Decisions`: `demand-below`, `unique-derivation`, `quiet-once` | A: demands within the environment; at most one derivation for a fixed input and observation, among derivations that agree on the choices demanded by both; skipped arguments not compared; L15, L17 | Agda, for the whole source language; `still-two` for `0 ⁇ 0` |
| `Meaning.Narrow`: `narrow≅` | B: a component used where more has been evaluated | Agda; used by `caller` |
| `Link.Runs`: `Reach`, `shared-demand`, `elsewhere`, `observed` | B: requested partial result, any earlier decisions, sharing; L17 | Agda |
| `Link.Component`: `Component`, `Closed`, `called`, `bound` | B: inherited and own identities apart; composition | `Reuse`; `other-isn't-again` |
| `Link.Caller`: `caller` | B: a caller that observes a pair | `Reuse`: `withAgain`, `withOther`, `withDouble`, `twoOthers`, `sharedPair`, `orderedPair` |
| `Link.Double`: `double-component` | B: `double` with addition as its dependency | Agda; thirteen `AgreesFor` in `Reuse` |
| Controls in `Reuse` | The review's four arguments, partial demand, inherited choice, collision | `they-don't`, `premise-fails`, `collided`, and tests by `refl` |
| `check.sh`: `faulty_generator`; `test/refused/SharedSupply.agda` | C: a fault that the replay repeats; L24 | Each run: accepted by the replay, refuted by the meaning, and `Reuse` refused at `twoOthers` |
| `Coverage` | The review's note on coverage | `every-entry`, by `refl` |

## Decisions, and what was rejected

**Runs that stop at any depth, as the counterpart of the source judgement.** The observation of a whole number can't tell `suc failure` from `failure`, so it can't be the interface.

**The premises are on identities, not on places.** An interface that names the generator's supply paths would tie the proof to one way of allocating.

**Equal decisions on the choices of the argument, not equal lists of decisions.** For `double` the lists are equal. A component that chooses for itself puts its own decisions in between, so the interface asks only that each choice of the argument is decided alike.

**Correspondences between propositions where the end is fixed.** With the part and the final decisions given, there is at most one run, and for a source term without choices at most one derivation. Then two maps are enough. This is what the uniqueness of part A is used for.

**Uniqueness is stated by a relation on two derivations**, and not by a separate record of decisions, which would need its own notion of an occurrence.

**The faulty generator is a copy made by `check.sh`**, as for the indirect import. A second generator in the sources could drift from the first.

## Left open

A rule for recursion, environments with several variables and pairs, and the choice between a translation relation and `lower`, which is Tim's. The report recommends the relation.
