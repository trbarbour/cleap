# Task brief: step V6 (a case whose branches recur; a recursive scrutinee, by hand)

18 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-B4-V4.md` (V4, P4), `doc/reports/REPORT-V4.md` (F11, F13, P4), and `doc/DESIGN.md` D34, D38, L15, L16, Q26

## Goal and scope

The generated pairing refuses a case whose branch recurs (`caseRec`: "V4 has no `CmpF.case`"). REPORT-V4 F13 prices the extension at one rule, a monotonicity lemma and about twelve emitter lines. Astra agrees for one stage and not for the other:

- **A scrutinee that doesn't depend on fuel, with recursive branches.** `Cmp.case` already protects the scrutinee's support across the chosen branch. The rule follows its proof.
- **Recursion in the scrutinee.** The prediction uses one fuel throughout. A scrutinee that succeeds at fuel `i` can expose a predecessor that is passed to a branch that succeeds at `j`. At a common larger fuel the predecessor term itself may have refined. Monotonicity of the branch in fuel alone doesn't cover that change.

The second point is an argument from the definitions and hasn't been run. So this step proves the first stage as a rule, and takes the second by hand, on one example, before any emitter is written for it.

Parts, in stop order:

- **V6.1** The rule for stage one, and its soundness companion if one is missing.
- **V6.2** `caseRec` by hand application of the rule; the branch that isn't used may fail.
- **V6.3** Stage two by hand: show the hazard, then a rule or what blocks it.
- **V6.4** The emitter's dispatch for stage one. **Only after step V5 has merged**; merge `main` first.

Four tasks run beside this one: `doc/TASK-V5.md` (which owns `Cleap/Meta/PairGen.lean` and `PairTarget.lean` until it merges), `doc/TASK-B5.md`, `doc/TASK-S7.md`, `doc/TASK-P5.md`.

You may add a module under `Cleap/Bridge/` for the rules and add tests. Don't change the statements of `CmpF`, `Cmp`, `Snd`, `LetCmp`, `Cmp.case` or `Cmp.caseC`; add rules beside them. Until V6.4, don't edit the generator.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| W1 | Stage one's rule | The scrutinee is paired in `Cmp`, at one target. The branches are paired in `CmpF`. Fuel is obtained for the branch that is used, and for no other. It is raised to at least one where narrowing needs it. The selected predecessor is kept under the final assignment, and the scrutinee's support is protected across the chosen branch, as in `Cmp.case`. |
| W2 | The unused branch | Owes nothing. Asking both branches to evaluate would change the language. |
| W3 | Monotonicity | Of the lifted case in its branches, as a reference-level lemma beside `recL_mono_all`. No lemma per query. |
| W4 | Stage two: the hazard first | Exhibit a term whose scrutinee is a recursion, where the predecessor exposed at fuel `i` is strictly below the one exposed at a larger fuel, and the selected branch demands the part that differs. A partial successor whose tail only the selected branch demands is the shape. State what a one-fuel prediction gets wrong on it, if anything. |
| W5 | Stage two: two candidate routes | Either a rule in the style of `LetCmp`: the constructor selected is stable from some fuel, and the predecessor at the smaller fuel approximates the one at the larger. Or factor the case through a shared `let` of the scrutinee, with a checked equivalence, and reuse `CmpF.letF`. Try the second first if the reader already reads a scrutinee that way. Deliver one proved rule with its example, or the precise obligation that blocks both. |
| W6 | The emitter | Stage one only, as a dispatch beside the present case rule. A recursive scrutinee stays refused by name until its rule exists. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| L1 | The rule of W1 | Required for V6.1 |
| L2 | Monotonicity of the lifted case in its branches | Required for V6.1 |
| L3 | `caseRec`: `CmpF` and `Snd` against its read source, by hand application of L1; then coverage by `covered_of_cmpF` | Required for V6.2 |
| L4 | A case whose zero branch fails and whose successor branch recurs: paired, and every observation comes from the successor branch | Required for V6.2 |
| L5 | The hazard of W4, as a theorem about two fuels | Required for V6.3 |
| L6 | Stage two's rule with one example paired, or a statement of the blocking obligation with the example that shows it is needed | Required for V6.3 |
| L7 | `caseRec.cmpF` and `caseRec.snd`, generated | Required for V6.4 |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| M1 | `#logic_pairing caseRec` before V6.4 | Still refused, by the same message |
| M2 | A case on a predecessor nested in a recursive branch | Paired by L1 with `Cmp.caseC` for the inner case, or refused by name |
| M3 | A case with a recursive scrutinee, after V6.4 | Refused, naming the scrutinee |
| M4 | The generated proofs of V6.4 | No hand lemma; axioms pinned |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit re-pinned.
- [ ] V6.1: L1, L2. V6.2: L3, L4, M1, M2. V6.3: L5, L6.
- [ ] V6.4: L7, M3, M4, after V5.
- [ ] `doc/TRACE.md` gains section 70. `doc/reports/REPORT-V6.md` is added.

## Out of scope

- An emitter for a recursive scrutinee.
- Matchers of other shapes than the one the case table reads (`caseFlat` stays refused).
- Allocation in recursive steps (Q25), and several fixed or changing parameters.

## What to report back

In `doc/reports/REPORT-V6.md`: the status of each criterion and theorem; **design findings** against D34, D38, Q26 and W1–W6, with evidence (this matters most). In particular: whether L5's hazard is real, and what it would have cost to miss; which of W5's routes worked and why; whether the reader should read a recursive scrutinee as a `let`; and the measured cost of V6.4 against F13's estimate. Don't edit `doc/DESIGN.md`; propose changes in the report.
