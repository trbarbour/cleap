# Task brief: step V3 (a `let` rule for a bound term that depends on fuel; observing a choice)

17 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-B2-P1-U1.md` §§2–3 and item 4 of its order, `doc/reports/REPORT-B2.md` (F3, F4), `doc/reports/REPORT-P1.md` (F11), and `doc/DESIGN.md` D34, D38, L15, L16, L24, Q25

## Goal and scope

Step B2 reads a call as a chain of `let`s. The completeness rule for `let` takes the bound term's completeness as `Cmp`: one target, with no fuel (`CmpF.let_` in `Cleap/Bridge/PairChecked.lean`, read on `main` at `468329d`). So a callee can't bind the result of a recursion. The brief's own example for B2, `f a b := a + 2 * b` written `add a (add b b)`, is read as `let t := add b b; add a t`, and `t`'s target depends on fuel. B2 used another example to avoid it.

"Take the larger fuel" is not a proof. Write the bound computation as `A i` and the body as `B j x`. Completeness gives a fuel `i` for the argument, and then a fuel `j` for the body over that argument: a result at `B j (A i)`. A run at fuel `k` evaluates `B k (A k)`. Monotonicity of the body in its own fuel reaches `B k (A i)` and stops.

Parts, in stop order:

- **V3.0** Pin the gap: `add a (add b b)` is read, and no existing rule pairs it.
- **V3.1** The refining `let` rule.
- **V3.2** `add a (add b b)` paired, and the two regressions.
- **V3.3** An argument with an atom: ignored, and demanded twice.
- **V3.4** The `(k, x)` query observed through its choice.

Two tasks run beside this one:

- `doc/TASK-S4.md` edits the search and store modules under `KicsLean/`, the generator, `Cleap/Bridge/T6Joint.lean` and `Cleap/Tests/RunGenerated.lean`;
- `doc/TASK-P2.md` edits `Cleap/Meta/Connect.lean` and the product typing.

You may add modules under `Cleap/Bridge/`, and edit `SumToOpen.lean` (V3.4 only) and `CallReading.lean` (tests only). Don't change the statements of `CmpF.let_`, `Snd.let_`, `CmpF.recNat`, `paired_ofF` or the rules of `sumTo`; add the new rule beside the cheaper one.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| Y1 | The rule | `CmpF` for `let e₁ e₂` from `CmpF` for `e₁` over a family `A`, and completeness of the body stated over the family: for every `i`, `CmpF` of `e₂` in the environment that binds the variable to `A i`, at the family `fun j => B j (A i)`. The conclusion is at the family `fun k => B k (A k)`. |
| Y2 | The comparison | The rule needs a result carried from `B j (A i)` to `B k (A k)` for every `k ≥ i, j`. Take it as a premise in the weakest form the proof uses (L24): a comparison on the chosen valuation is enough. Prove it from monotonicity in the argument and in the fuel where that is convenient, allowing for any decrement of fuel the lift makes. |
| Y3 | Support | The roots the bound term reads stay protected while the body extends the assignment, at every member of the family. A larger approximation must not capture a root the body allocated. Uniform disjoint support is the first sufficient condition. If it is too strong for a recursion that allocates (Q25), use separation of supplies and state which earlier observations stay stable; otherwise leave that case out and say so. |
| Y4 | Sharing and demand | The bound term is evaluated once in the source and shared in the target. The rule must not duplicate it, and must not force it when the body doesn't. |
| Y5 | Premises stay with rules | `NoAtom`, `DecOK` for demanded holes, support, freshness and typing are premises of the rules that use them. The call reading imposes none of them by itself. A unification rule with an atom in an operand has to account for the atoms the operands demand and their shared keys before `NoAtom` is dropped; that rule is out of scope here. |
| Y6 | Observing a choice | The ID of a choice selects an alternative; decoding it as a number doesn't give the value chosen. `kxT` is observed through the shared target expression for `k` and the result of the call, under one valuation. A local lemma from the chosen alternative to its payload is an acceptable route. No claim about a product-valued result is made. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| G1 | The refining `let` rule (Y1–Y3), with `CmpF.let_` recovered when the family is constant | Required |
| G2 | The matching soundness side, if `Snd.let_` doesn't already serve a family at every fuel; else a note that it does | Required |
| G3 | `add a (add b b)` at two distinguishable choices paired with its source term, from the rules and the reader's term | Required for V3.2 |
| G4 | A mutant that evaluates the bound recursion twice, with a choice inside it, is not paired | Required for V3.2 |
| G5 | A callee that ignores an argument carrying an atom pairs with no premise on that argument; one that demands it twice pairs only under the premises its own rules need | Required for V3.3 |
| G6 | The joint relation of `kx` over the chosen value and the result: exactly the five pairs, under one valuation | Required for V3.4 |
| G7 | G6 is unchanged when the two alternatives of the choice are exchanged | Required for V3.4 |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| R1 | **A later approximation exposes an extra choice.** A bound term whose target at a larger fuel has a choice the smaller one cut | The pairing holds, and the body sees one shared value |
| R2 | **A body that never forces its argument**, with a bound term that fails or doesn't end at any fuel | The source observes the body's value, and so does the target |
| R3 | The existing controls of `CallReading.lean`: exchange, duplication, ignored failure | Unchanged |
| R4 | The five-pair and independent-choice controls of `SumToOpen.lean` | Unchanged |
| R5 | `kx` with its alternatives exchanged | The same relation; a statement that read the branch number as the value would change |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit re-pinned; new modules on the migration list.
- [ ] V3.0: the gap pinned. V3.1: G1, G2. V3.2: G3, G4, R1, R2.
- [ ] V3.3: G5. V3.4: G6, G7, R5. R3 and R4 hold throughout.
- [ ] `doc/TRACE.md` gains section 54. `doc/reports/REPORT-V3.md` is added.

## Out of scope

- A recursion whose step allocates, and mutual recursion (Q25), beyond what Y3 has to say.
- A joint unification rule for operands with atoms.
- Registering any of these pairings as a capability.
- Product-valued results.

## What to report back

In `doc/reports/REPORT-V3.md`: the status of each criterion and theorem; **design findings** against D34, D38 and Y1–Y6, with evidence (this matters most). In particular: the weakest comparison the rule needs, and whether generated code gives it for free; whether uniform disjoint support holds for the recursions the lifter emits today; whether the cheaper `CmpF.let_` should stay as its own rule; and what the observation of a choice says about how a pair-valued result should be specified. Don't edit `doc/DESIGN.md`; propose changes in the report.
