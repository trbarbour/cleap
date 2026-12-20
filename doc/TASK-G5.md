# Task brief: step G5 (a private witness beside a public input: positive evidence that keeps the input)

19 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-G3-NEG4-G4-V14-V15-P14-E8.md` (its section "Public inputs and private witnesses", and step 2 of its order), `doc/reports/REPORT-G4.md` (F1, F2), and `doc/DESIGN.md` D41, D34

## Goal and scope

Step G4's pair route proves coverage at the domain's own witness, because every reader of its fragment is complete at the valuation it is given (`Keeps`). A private unknown isn't: its reader is complete only up to an extension. This step admits the extension, with the quantifiers in the right order.

The example throughout: a public number `x`, a private free `y`, the result `y` under `x ≤ y`.

Parts, in stop order:

- **G5.0** What happens today for the example on the number route and on the pair route, pinned.
- **G5.1** The statement: for each public input and each source answer, a compatible realisation.
- **G5.2** The environment rule with an extension that keeps public agreement.
- **G5.3** The example, generated.
- **G5.4** The pair route: a private unknown beside the guard.

You may edit `Cleap/Bridge/GraphPair.lean`, `Cleap/Bridge/PairEnvJoint.lean` (additions; `env_core` and `env_at` keep their statements), `Cleap/Bridge/GraphGenPair.lean` and new test modules. `doc/TASK-G6.md` starts when this step has merged. `doc/TASK-R1.md` and `doc/TASK-A1.md` edit the negative modules.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** A change that adds generated declarations merges `main` and re-pins `Cleap/Bridge/AuditAll.lean` before review. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

On Lean 4.25.0, for `G x v := x ≤ v`: for each `x`, `v` with `G x v` there is `y` with `x ≤ y` and `y = v`; there is no single `y` with `∀ v, G 2 v → y = v`; and `1` is reachable if `x` may change to 1, though `¬ G 2 1`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| E1 | Quantifier order | Coverage: ∀ public input, ∀ source answer at it, ∃ a valuation that agrees with the input on the interface, is in the domain, and represents the answer. The witness may depend on the answer. |
| E2 | What an extension keeps | Agreement on the public interface; every observation an earlier reader made; membership of the domain at the end. An arbitrary final valuation from closed completeness isn't accepted. |
| E3 | The rule | A third form beside `env_core` and `env_at`: readers are complete up to an extension satisfying E2. `env_at` is its instance with the identity extension. `env_core`'s statement is unchanged. |
| E4 | Soundness | Unchanged in shape: every represented result at a valuation agreeing with the input is a source answer at that input. The private unknown is existential in the source graph. |
| E5 | Late rounds | The late-round and stopping guarantees are kept through the extension, as G4 kept them. |
| E6 | Fragment | One private number unknown, after the public binders, read by one atom and by the result. More is refused by name. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| B1 | E3, with `env_at` derived | Required for G5.2 |
| B2 | For the example: soundness and coverage over decoded values at each `x` | Required for G5.3 |
| B3 | For `let p := free; let y := free; atom!(p.1 ≤ y) &> (p.1, y)`-shaped, `p` public: the same | Required for G5.4 |

## Tests

| Id | Test |
| --- | --- |
| T1 | At `x = 2`: outputs 2 and 3 are both covered, by different valuations; a theorem that no one valuation of the domain at `x = 2` represents both. |
| T2 | A scratch statement of coverage with the witness chosen before the answer: unprovable; pin the failing goal or a refutation. |
| T3 | A mutant rule whose extension may change the public root: output 1 at input 2 becomes "covered"; the real rule's premise refuses the mutant. |
| T4 | G4's tutorial and tests, unchanged statements. |

## Acceptance criteria

1. Axioms: at most `propext`, `Quot.sound`.
2. `env_core` and `env_at` keep their statements.
3. Registration and injected-failure tests for anything the commands newly emit.

## Out of scope

Absence under a private binding (`doc/TASK-A1.md`). Several private unknowns. Mixed public inputs (`doc/TASK-G6.md` prepares them).

## What to report back

`doc/reports/REPORT-G5.md`. Design findings matter most: whether E2's three conditions are independent; whether the number route already had this and by what; what a second private unknown would add. `doc/TRACE.md` section 122 is reserved.
