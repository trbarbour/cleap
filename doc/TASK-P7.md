# Task brief: step P7 (a source theorem for a typed pair result)

18 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-V5-V6-B5-P5-S7.md` (P5, its last paragraph), `doc/reports/REPORT-P5.md` (F10, G7), and `doc/DESIGN.md` D34, D39, D41, L14, L15, L17, Q24

## Goal and scope

Step P5 proved, for three hand-written pair programs, that the joint instances of a run are the source's observations (`Cleap/Bridge/PairResultRun.lean`: two free bits give four pairs, a repeated hole and a repeated choice give the diagonal). Those theorems speak of one round at one budget, with an encoding written for the test.

This step states and proves the capability itself for a pair result: the source term observes exactly the encoded answers of the program under its typing context (`SourceLevel`). Astra's observation fixes the route: `SourceLevel` is about typed answers, so it doesn't logically need conservation of raw answers. That theorem is needed only for the route through raw answers, and comes last here, if at all.

It is by hand, before product syntax is widened.

Parts, in stop order:

- **P7.1** A compositional faithful encoding for pairs.
- **P7.2** `SourceLevel` for the three programs.
- **P7.3** The same for one generated pair query, against `source%`.
- **P7.4** What the three proofs share, as a lemma.
- **P7.5** (Optional) Conservation for a pair, by scoped repair under the enclosing scope.

Five tasks run beside or after this one: `doc/TASK-B6.md` (which owns `Cleap/Meta/Capability.lean`: don't edit it; report what registration would need), `doc/TASK-V7.md`, `doc/TASK-P6.md` (which changes instance assumptions in the search; whoever merges second re-bases), `doc/TASK-S8.md`, `doc/TASK-E3.md`.

You may add modules under `Cleap/Bridge/` and `Cleap/Std/`, extend `Ctors` and `Preserves` in `Cleap/Bridge/Faithful.lean` with a case for pairs (M1), and add tests. Don't change `SourceLevel`, `answers`, the fields or laws of the class `Faithful`, the `bit` and `nat` cases of `Ctors` and `Preserves`, or the product owner's instances.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| M1 | The encoding | `Faithful (β₁ × β₂) (.pair a b)` from the fields' instances, with every law of the class proved from theirs. No encoding is written per query. Today no such instance can exist: `Ctors β (.pair a b)` is `Empty`, and every instance must supply a value of it (read on `main` at `e3636c4`). So P7.1 first gives `Ctors` a case for pairs, the pair constructor over its two field types, and `Preserves` the matching law: the encoding of a constructed pair is the source pair of the fields' encodings. The `bit` and `nat` cases stay as they are, by `rfl`, so every existing instance and registration is unchanged. The registration check that compares `ctors` with the type's declared constructors (`checkFaithfulCtors`) lives in the capability module, which `doc/TASK-B6.md` owns: don't edit it; pin what it says for a pair type today, and report the case it needs. |
| M2 | The statement | `SourceLevel Γ e enc P` with the typed binding answers `answers Γ P`: for every fuel, coherent, well-typed valuation and value. Not one round, and not a budget. |
| M3 | The route | Directly against typed answers. Soundness from the typed search theorem or from the semantics; completeness from the source's observations by constructing the valuation. No raw-answer theorem is used in P7.1 to P7.4. |
| M4 | Three tests, kept as tests of the bridge | Two free bits, a repeated hole, a repeated choice. One symbolic answer can stand for four values or only for the diagonal, and the three tell those apart. |
| M5 | A generated query | One `@[logic]` declaration with a pair result (two free bits will do), with its generated lift, context and typing, against the term `source%` reads. Proved by hand. If the reader or the lift refuses it, pin the refusal and say what it needs. |
| M6 | Registration | Not in this step. The typing source reports a pair result as "not conserving", because the present route to `source` goes through raw answers. Report the exact statement and evidence a registration of the typed theorem would need, for the step that owns the capability record. |
| M7 | Partial pairs | `(zero, failed)` observes no total pair and has no typed answer; stated for one program. The first projection's own observation is a different specification (D41). |
| M8 | The raw route | If attempted: scoped repair lifted to hypotheses about the fields under the enclosing live scope. Two repair lemmas for closed terms can't assume the fields are closed. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| G1 | `Ctors` and `Preserves` with a case for pairs, the earlier cases unchanged by `rfl`; the pair encoding's laws, the fourth included, from the fields' | Required for P7.1 |
| G2 | `SourceLevel` for `twoFreeP`, `sharedP` and `choiceTwiceP`, with G1's encoding | Required for P7.2 |
| G3 | For `sharedP`: no off-diagonal pair is an answer at any fuel under any coherent, well-typed valuation | Required for P7.2 |
| G4 | `SourceLevel` for the generated query of M5, against `source%` | Required for P7.3 |
| G5 | A lemma that gives `SourceLevel` for a pair program from statements about its fields and their sharing, used to re-prove at least two of G2 | Required for P7.4 |
| G6 | A pair of a number and a pair of numbers: G1 composes, and one program's `SourceLevel` | Required for P7.4 |
| G7 | The partial pair of M7 | Required for P7.2 |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| C1 | The encodings of step P5's tests against G1's | Equal, by a stated lemma |
| C2 | A mutant of `sharedP` with two holes, against the diagonal source | `SourceLevel` fails, with a named off-diagonal pair |
| C3 | The typing source's report for M5's query, and `#logic_encoding` for its result type | Pinned as they are today |
| C5 | Every `Faithful` instance and every pinned `#logic_encoding` in the tree, after `Ctors` gains its case | Unchanged |
| C4 | Axioms of G2 and G4 | No classical axiom beyond those of the typed search; pinned |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit re-pinned.
- [ ] P7.1: G1, C1, C5. P7.2: G2, G3, G7, C2. P7.3: G4, C3.
- [ ] P7.4: G5, G6, C4.
- [ ] `doc/TRACE.md` gains section 77. `doc/reports/REPORT-P7.md` is added.

## Out of scope

- A pairing generator for pair results, and `Snd` or `CmpF` at a product type.
- Certification, coverage and the branch search for a pair program (`doc/TASK-P6.md`).
- Atoms on fields (`doc/TASK-S8.md`).
- Sums (Q21).

## What to report back

In `doc/reports/REPORT-P7.md`: the status of each criterion and theorem; **design findings** against D34, D39, D41, Q24 and M1–M8, with evidence (this matters most). In particular: what G5's hypotheses are, and whether they are what a generator could emit; whether completeness needed anything beyond constructing a valuation; what M6's registration needs; and whether the raw route is worth building at all for products. Don't edit `doc/DESIGN.md`; propose changes in the report.
