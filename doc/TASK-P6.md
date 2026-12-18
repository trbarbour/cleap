# Task brief: step P6 (the branch search and the claims off unconditional instantiation)

18 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-V5-V6-B5-P5-S7.md` (P5, proposals 1 to 7), `doc/reports/REPORT-P5.md` (the table of W4, F1, F2, F5, F6, proposals 2, 3, 5, 7), and `doc/DESIGN.md` D39, D41, D42, L14, L16, L17, Q24

## Goal and scope

Step P5 built the split interface: scoped simulation (`Simulates`, with three facts about a field's holes) and typing (`TermTyping`), with the product owner's instances on them. The split stops at the binding search. Read on `main` at `e3636c4`:

- `BranchTerm` (`KicsLean/Branch.lean`) takes `[Agrees α β] [Completes α β]` and uses the goodness of `Completes` for erasure and realisation.
- `LawfulAlts` (`KicsLean/AltBound.lean`) takes the same two, though its law `need_le` uses neither.
- The claim statements (`Cleap/Bridge/Statement.lean`) and the generator (`instLawfulAlts` in `Cleap/Meta/Connect.lean`) carry those assumptions.
- `Completes` can't be instantiated for a pair (step P4's counterexample). So no pair program can reach the branch search, certification or coverage, whatever its instances.

Removing a parameter at the outer class doesn't remove the dependency below it. This step follows it through the stack.

Parts, in stop order:

- **P6.0** The census.
- **P6.1** The bound law on what it needs.
- **P6.2** The branch interface on scoped simulation and typing.
- **P6.3** Statements and generator, in the same change.
- **P6.4** A generic client with no `Completes` instance.
- **P6.5** The typed existence as a lemma; one owner module.

Five tasks run beside or after this one: `doc/TASK-B6.md` (the claims commands; it adds statements to `Statement.lean` and doesn't change binder lists, which this step does), `doc/TASK-V7.md` (the pairing emitters), `doc/TASK-P7.md` and `doc/TASK-S8.md` (new modules; they use the present interfaces and are re-based by whoever merges second), `doc/TASK-E3.md` (starts when this step, B6 and V7 have merged).

You may edit the branch, search and bound modules under `KicsLean/`, `KicsLean/SplitComplete.lean`, `Cleap/Bridge/Statement.lean` (instance binders only), `Cleap/Meta/Connect.lean` (the emitted instances), `Cleap/Std/`, and tests. Don't weaken `Prod.L`'s goodness to manufacture a `Completes` instance. Don't remove `Completes`: it stays, as a stronger untyped result where it is proved.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** P6.2 and P6.3 are one change: don't merge a state in which the search and the statements assume different interfaces.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| J1 | The target | Scoped simulation and typing, for every result type. `Completes` is a derived convenience for the flat types, which are the types that have `Conserves`. Nothing public takes it as an assumption after this step unless its conclusion is the untyped one. |
| J2 | The census first | Every use of `Completes` and of `Agrees` below a claim: which field it uses (goodness, a simulation step, agreement, well-scoped children, existence of an instance), and whether the typed form with a compatible map serves. One table, in the report, before any edit. |
| J3 | The bound law | Extracted over the probe operations it reads, with no semantic class as a parameter. The generator's emitted instance changes with it. |
| J4 | Erasure and realisation | Moved to scoped simulation where they need a step, and to typed existence under a compatible map where they need an instance. The search keeps compatibility (`searchAt_compatible` and its branch form). |
| J5 | Two tasks, kept apart | Conservation repairs a successful valuation. Unconditional instantiation constructs one for an allowed map. A list of types that have both doesn't make them one property; no theorem of this step passes from one to the other. |
| J6 | Scalars | Lose nothing. Each scalar type gets the new instances from what it has, and every registered claim keeps its statement up to the instance binders. |
| J7 | The typed existence | A lemma from typing (`wellTyped_has_instance` and its corollary). The class `TypedInstance` and its one instance go; its useful theorem stays under a name. |
| J8 | One owner module | A client sees the product's instances wherever it sees the lift: one public module exports both, over an internal module of definitions that the instances are built from. The owner check covers the instances too. The hand-written product implementation stays as the reference. |
| J9 | What this step doesn't claim | A branch search for pair programs. The generic client of P6.4 shows the assumptions are gone. `BranchTerm` for `Prod.L` is attempted only if P6.4 is done and it is short; atoms on a pair's fields are `doc/TASK-S8.md`. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| G1 | The census of J2, as a table | Required for P6.0 |
| G2 | The bound law without semantic parameters; the generated instances for the lifted numbers and bits | Required for P6.1 |
| G3 | Soundness of the branch search, witnessed labels, `searchIStages_cert` and the run theorems, over the new assumptions | Required for P6.2 |
| G4 | `Certified.of_good_typed`, `SourceSound.of_semA`, `covered_of_cmpF` and `Correct.of_claims` over the new assumptions; every registered claim re-checked | Required for P6.3 |
| G5 | In a section with `Simulates`, `TermTyping` and the branch interface for an abstract type and no `Completes` in scope: certification from goodness and typing | Required for P6.4 |
| G6 | The counterexample of step P4 kept: the untyped existence fails for the good, typed pair, and the typed lemma holds | Required, pinned |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| I1 | Every `#logic_record` pinned in the tree | Unchanged, or each change listed |
| I2 | The audit of generated proofs | Re-pinned; the count's change explained |
| I3 | A module that imports the owner module only | The lift and its instances both in scope; a second derivation refused |
| I4 | A module that imports the internal definitions only | Flagged by the owner check, or documented as internal; say which |
| I5 | Steps P3, P4 and P5's pinned tests | Unchanged |
| I6 | A search for `Completes` in the assumptions of public theorems | Only where the conclusion is the untyped result; listed |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit re-pinned.
- [ ] P6.0: G1. P6.1: G2. P6.2 and P6.3 together: G3, G4, I1, I2.
- [ ] P6.4: G5, G6, I6. P6.5: I3 to I5.
- [ ] `doc/TRACE.md` gains section 76. `doc/reports/REPORT-P6.md` is added.

## Out of scope

- A transport with parameters; a second owner (D42). Report what the template of step P5 would repeat.
- `Conserves` for a pair, and the route through raw answers (`doc/TASK-P7.md`).
- Atoms on fields of a pair (`doc/TASK-S8.md`).
- Sums (Q21).

## What to report back

In `doc/reports/REPORT-P6.md`: the status of each criterion and theorem; **design findings** against Q24, D39, D41, D42 and J1–J9, with evidence (this matters most). In particular: the census, and which uses truly needed the untyped form; what erasure and realisation needed of a compatible map; whether any registered claim lost or gained an assumption; what `BranchTerm` for `Prod.L` would still need; and whether the generator should now target the split interface for every type. Don't edit `doc/DESIGN.md`; propose changes in the report.
