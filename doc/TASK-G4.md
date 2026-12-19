# Task brief: step G4 (the milestone: a public product, with a positive and a negative request)

19 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-B8-V11-G2-NEG3-P13-S12-E7-V13.md` (its judgement and its last section), `doc/reports/REPORT-V11.md`, `doc/reports/REPORT-G2.md`, `doc/reports/REPORT-NEG3.md`, and `doc/DESIGN.md` D41, D43, D34

## Goal and scope

**Start this step when steps G3 and NEG4 have merged.**

Three results stand next to each other. G2 and G3 describe a relation at fixed number inputs. V11 returns a constrained pair, with a generated joint source theorem. NEG3 and NEG4 say what a negative answer proves. This step joins them on one query:

> `qa` with its pair public: `let p : N × N := free; atom!(1 ≤ p.1) &> p`, with `p` the input.

At input `(k, j)` the graph holds exactly for output `(k, j)` when `k ≥ 1`. The query is small enough to be a tutorial, and the acceptance test is Astra's.

Parts, in stop order:

- **G4.0** What refuses today, pinned.
- **G4.1** A public input of pair type: selection, realisation, the environment rule with public agreement.
- **G4.2** The positive graph: soundness and coverage at a fixed input pair.
- **G4.3** The independent-pair mutant.
- **G4.4** The negative side: an excluded output; absence at a failed guard.
- **G4.5** The display.
- **G4.6** Two named inputs and a reordered private binder. **Wanted, not required.**

You may edit the graph modules, `Cleap/Bridge/PairEnvJoint.lean` and its neighbours, the complement modules (additions) and new modules. If `doc/TASK-V14.md` hasn't merged, merge `main` before touching the pair source modules it edits.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** A change that adds generated declarations merges `main` and re-pins `Cleap/Bridge/AuditAll.lean` before review. Do not edit `doc/DESIGN.md`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| M1 | Public agreement | `env_core`'s conclusion chooses a final valuation. For the graph, the final valuation agrees with the initial one on the public environment, and the initial realisation respects the supplied input. Stated as a strengthening with the present theorem derived; discharged directly by the valuation-preserving cases. No private extension is admitted in this step. |
| M2 | The input | One root, of pair type, in the selection of step G3. The user's statement is over a decoded pair `(k, j)`. The partial-binding premise of G2 (A9) is discharged for a pair of numbers. |
| M3 | Positive claims | At input `(k, j)`: every represented result is `(k, j)`, and `k ≥ 1`; and for `k ≥ 1`, `(k, j)` is covered, with the input kept through the late-round and stopping statements. Hypotheses visible in the statements. |
| M4 | Closed claims | Derived from M3 by hiding the input, and equal in statement to step V11's (checked by dependencies as well). |
| M5 | The mutant | The program that returns a separately allocated pair under the same constraint. Its closed result set may equal `qa`'s; the public theorem fails, with a concrete off-diagonal input and output from a computed round. |
| M6 | An excluded output | At `(2, 7)`: `(2, 7)` is present and `(2, 8)` is excluded, though `(2, 8)` satisfies the guard. A theorem that the complement of the guard isn't the complement of the graph. |
| M7 | Absence | At `(0, 7)`: no output, derived from the failed guard by NEG4's rule. Reported as strong negative evidence only together with the name of that rule of the absence specification. |
| M8 | An open rule set | A version of the specification whose negative rules deliberately leave a gap (no rule for "wrong second field"). |
| M9 | The display | Tells three things apart, by type: an excluded observation (a direct refutation of the graph), a certified negative answer (evidence-valid, NEG4), an unanswered request (no rule; or a cut). T-tests below show one of each on this query. |
| M10 | Generated or by hand | The positive side is generated (commands, no proof about the query in the client). The negative side may be by hand in this step, through NEG4's interface; the report lists what a generated negative request would need. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| C1 | M1 | Required for G4.1 |
| C2 | M3, both statements | Required for G4.2 |
| C3 | M4 | Required for G4.2 |
| C4 | M5 | Required for G4.3 |
| C5 | M6 | Required for G4.4 |
| C6 | M7, with the rule named in the statement or the registration | Required for G4.4 |
| C7 | For M8: the negative run is sound and covers its rules; refutation completeness is false; `(2, 8)` at `(2, 7)` is excluded by a direct refutation and isn't a certified negative answer | Required for G4.5 |

## Tests

| Id | Test |
| --- | --- |
| T1 | G4.0's pins. |
| T2 | A client with the query, the commands and no proof about it: M3's claims and V11's closed ones. |
| T3 | C4, and the same mutant through the closed claims, where it is accepted. |
| T4 | The display for M8 at `(2, 7)` asked about `(2, 8)`, at `(0, 7)`, and at an input cut by budget: three different outcomes (M9). |
| T5 | Two named inputs with a private binder reordered between them (G4.6), if reached. |
| T6 | V11's, G2's and NEG3's tests, unchanged. |

## Acceptance criteria

1. Axioms: at most `propext`, `Quot.sound`; no classical axiom.
2. The audit and the registration fixtures cover what is generated.
3. A module of at most a page holds the query, its commands and the statements a user reads, importing no comparison proofs: the tutorial.

## Out of scope

A generated negative search. A private unknown beside the guard. The alias queries (`match` against a choice). Atoms of several terms, unless step V14 has merged.

## What to report back

`doc/reports/REPORT-G4.md`. Design findings matter most: whether public agreement is a property of each reader or of the fold; what the display needed that NEG4 didn't give; what a generated negative request needs first. `doc/TRACE.md` section 115 is reserved.
