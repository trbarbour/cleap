# Task brief: step P5 (a pair result: the owner's instances on a split interface)

18 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-B4-V4.md` (P4), `doc/reports/REPORT-P4.md` (F2 to F4, F9, F10, proposals 1 and 4), and `doc/DESIGN.md` D28, D39, D41, D42, L14, L16, L17, Q24

## Goal and scope

Step P4 proved the two obligations of a pair result, by hand and beside the classes: one step of simulation (`Cleap/Std/ProdStep.lean`: untyped, at a scope, with `HoleComplete` for field types), and a common model (`Cleap/Std/ProdModel.lean`: typed, under a compatible map, as the one completion `smodel Γ D`). It also proved that the old interface can't hold them: `Completes.has_instance` quantifies over every well-scoped map, and a good, typed pair of a number root and a pair root meets a well-scoped map that aliases the two. No goodness of the term excludes a map.

So the interface is split (Q24). This step builds it and gives the product owner its instances. P4 left the instances out on purpose; here they are the work.

Parts, in stop order:

- **P5.0** Find what needs `has_instance`.
- **P5.1** The typed obligation as an interface, with scalars as instances.
- **P5.2** The owner's instances for `Prod.L`.
- **P5.3** The search on a pair program; nested pairs.
- **P5.4** One pair-result query from run to joint relation.
- **P5.5** (Optional) The transport experiment.

Four tasks run beside this one: `doc/TASK-V5.md`, `doc/TASK-V6.md`, `doc/TASK-B5.md`, `doc/TASK-S7.md` (which edits the branch search; add modules beside it and don't edit it).

You may edit `Cleap/Std/`, add modules under `KicsLean/` for the typed interface and its scalar instances, and add tests. Don't remove or change `Completes`, `Agrees`, `Semantics`, `Normalize` or `TermTyping`; add beside them. Where a theorem of the search needs the typed form, restate it in a new module and leave the present one.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| W1 | Simulation | Stays untyped, at a scope (`ScopedComplete`). `HoleComplete` becomes an interface a field type provides: a hole resolves to a value where the valuation decodes it. It is proved once per scalar type in the runtime, and isn't generated. |
| W2 | Existence of an instance | Typed: for a context, a compatible well-scoped map and a typed term that the probe returns as a value, an instance under `smodel Γ D`. Root types come from the generated context (D39); compatibility is an invariant the search keeps (`searchAt_compatible`). |
| W3 | Scalars | Keep the untyped form, and get the typed one from `TermTyping` as an instance. One interface for every type, so a pair of scalars composes with no case split on the field type. |
| W4 | Which theorems move | P5.0 lists every theorem of the search and its clients that uses `has_instance`, and says for each whether its conclusion survives with the typed form and a typed program. Restate those a pair result needs. Don't restate the rest. |
| W5 | The owner's rules first | `Semantics` from the joint meaning and the pair decoder; `TermTyping` from the owner's table and the five lemmas P4 proved; `ScopedComplete` from `Good` and `simulate`, with agreement and well-scoped children. Written or generated in the owner; say which. A transport from the reference `Pair.L` is P5.5, and is extracted for reuse only once it is shown to preserve probes, field types and decoding. |
| W6 | Nested pairs | Tested before anything is generalised: a number beside a pair of numbers composes through the instances, with no meaning written field by field. |
| W7 | What a common model is not | A model of the decisions. It need not satisfy arithmetic constraints, which stay with the store. A pair result with atoms is out of scope. |
| W8 | Order and partial pairs | Left then right, as the generated probe does. `(zero, failed)` has no total instance; a consumer that selects the left field still gets zero. Nothing here swaps the order where a field fails or diverges. |
| W9 | Alternatives | `LawfulAlts` for pairs comes with the instances if the bound of step P3 gives it directly; otherwise it stays open, and the report says what is missing. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| G1 | The list of W4, as a table in the report, with one theorem restated per row that a pair result needs | Required for P5.0 |
| G2 | The typed interface; instances for the lifted numbers and bits; agreement with the untyped form where both hold | Required for P5.1 |
| G3 | `Semantics`, `TermTyping` and `ScopedComplete` for `Prod.L α β` over field types that have them, and the typed existence of an instance | Required for P5.2 |
| G4 | The counterexample kept: for the good, typed pair of a number root and a pair root, the untyped obligation fails and the typed one holds | Required, pinned |
| G5 | Every answer of the search on a typed pair program has a compatible map; soundness of the search for it: each answer's instance is a joint value of the program under one valuation | Required for P5.3 |
| G6 | The same for a number beside a pair of numbers, through the instances | Required for P5.3 |
| G7 | For one query whose result is a pair of two free bits, or of one choice used twice: the joint instances of the run's answers are the four pairs, or the diagonal, as step P3's source tests say | Required for P5.4 |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| I1 | The raw pair with a number hole and a pair hole at one root | Rejected by typing under either root type, as in step P4 |
| I2 | A fresh pair hole as a field | Its default has the pair's shape |
| I3 | One scalar hole in both fields | Every instance on the diagonal |
| I4 | Two fields guarded by `x = 0` and `x = 1` for one bit | No answer has a joint instance |
| I5 | Steps P3 and P4's pinned tests | Unchanged |
| I6 | The owner check (`checkLiftOwner`) with the new instances | One owner; a second derivation still refused |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit re-pinned.
- [ ] P5.0: G1. P5.1: G2. P5.2: G3, G4, I1 to I3, I6.
- [ ] P5.3: G5, G6, I4, I5. P5.4: G7.
- [ ] No present class or theorem of the runtime changed its statement.
- [ ] `doc/TRACE.md` gains section 72. `doc/reports/REPORT-P5.md` is added.

## Out of scope

- A number field of a pair in an atom, and admission of a field by type (the joint step with `doc/TASK-S7.md`).
- `source`, the pairing and coverage for a pair result.
- Sums (Q21), and connecting products in full.

## What to report back

In `doc/reports/REPORT-P5.md`: the status of each criterion and theorem; **design findings** against Q24, D41, D42 and W1–W9, with evidence (this matters most). In particular: the table of W4, and whether the untyped obligation should be retired for every type; whether the instances were written or generated, and what a second owner would repeat; whether transport worked for a type with parameters; and what `source` for a pair result would need next. Don't edit `doc/DESIGN.md`; propose changes in the report.
