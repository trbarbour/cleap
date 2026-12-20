# Task brief: step A2 (absence: a case split, projections through bindings, two private unknowns)

20 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-R1-A1-G5-G6-V16-P15-E9-U1.md` (its section on A1, the quantifier issue and proposal 5), `doc/reports/REPORT-A1.md`, and `doc/DESIGN.md` D43

## Goal and scope

Step A1's rule for a private binding (`AbsRuleA.letFree`) takes one subtree that is valid for every approximate value of the unknown, bottom included. That is right for a joint contradiction and too strong when the reason depends on the value. This step adds the certificate that depends on it, and extends the rules in the order the semantics asks.

Parts, in stop order:

- **A2.1** A finite case-split certificate under a private binding.
- **A2.2** Projections read through local bindings.
- **A2.3** Private choice.
- **A2.4** Two private unknowns: a contradiction of the joint store.
- **A2.5** Bounds: the four cases; refusal against falsity.

New rules in a new module beside `Cleap/Bridge/AbsRules.lean`, stated against `AbsRuleA` and `Cert` (new constructors are additions). `doc/TASK-R2.md` changes the checker's interface; the checker cases of this step are written against R2's table-aware interface if it has merged, and otherwise as a separate function that R2's search can call, with a note.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** Follow the integration rules of `doc/CHECKS.md` (20 December): `AuditAll` no longer pins totals, and a PR merges `main` only for a textual conflict or a need, not before review. Every command that emits a declaration has a registration test and an injected-failure test with a retry (step E9). Do not edit `doc/DESIGN.md`.

## What was checked before this brief

By reading at `6465d2f`: `AbsRuleA.letFree : (∀ u : Val b, AbsRuleA c (.cons u ρ) body) → AbsRuleA (.letFree c) ρ (.let_ .free body)`, one `c` for all `u`. A zero-branch certificate (`caseZero`) and a successor-branch certificate (`caseSucc`) are different constructors, so no single `c` serves a body that cases on the unknown.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| P1 | The case split | A certificate `letCases cz cs` for `let y := free; body` where `body` cases on `y`: a subtree for zero and a subtree for a successor (valid for every predecessor value, uniformly). The bottom case is justified in the rule's proof by inversion or by monotonicity, not by a third subtree the user sees. |
| P2 | Executable | The certificate is data, and the printed explanation is a function of it. No rule has a premise of the form "for every value there is some certificate" in `Prop`: that computes no tree. |
| P3 | Uniform stays | `letFree` stays as it is, as the special case, with a lemma from it to `letCases` where both apply. |
| P4 | Projections | A guard whose atom reads `p.1` or `p.2` through one or more `let` bindings, at any depth in the leading guard chain. NEG4's `guardProjAtom` becomes an instance. |
| P5 | Choice | A private choice is absent when both branches are, each with its subtree. Stated for a choice under a private binding as well as at the head. |
| P6 | Two unknowns | `let y := free; let z := free; guards; body` is absent when the guards' atoms are jointly unsatisfiable over `(y, z)`. The certificate carries a checked contradiction of the joint store (a small refutation: a chain of the atoms, with coefficients, that sums to a false bound). Independent intervals per variable are not accepted as the proof. |
| P7 | Unknown | Where the procedure finds no contradiction, the outcome is *no certificate found*. It is never "not absent" unless a result is exhibited. |
| P8 | A non-empty meet | `jointEmpty_complete` gives a witness for the translated leading atoms. It doesn't show the rest of the body succeeds; no reply uses it as evidence of a result. |
| P9 | Refusal against falsity | A known failed read of an outer operand may justify false. An unsupported translation (a foreign runtime ID, an unsupported shape) is a refusal, also when coefficients cancel. An atom independent of the private root is decided separately, before bounds are met. `srcLin_truth`'s demand for a numeral stays. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| J1 | P1's rule with its exclusion theorem over total observations, and invariance under public agreement | Required for A2.1 |
| J2 | P3's lemma | Required for A2.1 |
| J3 | P4, with `guardProjAtom` derived | Required for A2.2 |
| J4 | P5 | Required for A2.3 |
| J5 | P6: soundness of the checked contradiction | Required for A2.4 |

## Tests

| Id | Test |
| --- | --- |
| T1 | `let y := free; match y with | 0 => failed | n+1 => failed`: absent by `letCases`; no uniform `letFree` certificate exists for it (a theorem, or the checker's refusal pinned). |
| T2 | The same with one branch succeeding: not absent, result exhibited. |
| T3 | `y < z ∧ z ≤ y`: absent by P6. Each variable's own interval is the whole domain; a scratch checker that meets intervals independently finds nothing. |
| T4 | A satisfiable prefix followed by `failed`: absent by the body's rule, not by the atoms; and `jointEmpty_complete`'s witness exists (P8). |
| T5 | A satisfiable prefix followed by a body the rules don't cover: *no certificate found* (P7). |
| T6 | Bounds: an empty interval, a singleton at zero, a positive singleton whose complement has two pieces, `2 * y = 3`. |
| T7 | An unsupported operand whose coefficients cancel: refused, not false (P9). A known undecodable outer operand: false. |
| T8 | A1's tests, unchanged. |

## Acceptance criteria

1. No classical axiom; A1's and NEG4's axiom pins unchanged.
2. Every new certificate constructor has a printed form, pinned.
3. `doc/NEGATION.md` isn't edited; the report proposes its list of rules.

## Out of scope

A general linear solver. Disequality. A generated request for these rules beyond what R2's table already gives.

## What to report back

`doc/reports/REPORT-A2.md`. Design findings matter most: how the bottom case of P1 was justified; what the refutation format of P6 is and how far it reaches; which rule a third private unknown would need. The trace entry is `doc/trace/A2.md` (it replaces the reservation of TRACE section 135; `doc/CHECKS.md`, integration rules).
