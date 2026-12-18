# Task brief: step E3 (a library a client can import with no example in scope)

18 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-V5-V6-B5-P5-S7.md` (V5, P1), `doc/reports/REPORT-V5.md` (F1, F2, P1), and `doc/DESIGN.md` D32, D42, L13, L16, L22

## Goal and scope

**Steps B6, V7 and P6 have merged, so this step starts now** (revised on 18 December after `doc/REVIEW-P7-S8-V7-P6.md`). It moves modules, and the repair in PR 153 shows what parallel moves cost. The steps that run beside it are written to stay clear: `doc/TASK-S9.md` and `doc/TASK-P8.md` work under `KicsLean/` and `Cleap/Std/`, and `doc/TASK-P9.md` and `doc/TASK-V8.md` add new modules only. **Don't move or split anything under `KicsLean/` or `Cleap/Std/` in this step.** `doc/TASK-B7.md` starts when this step has merged.

Step V5's fresh client imports `Cleap.Meta.PairGen` and nothing else, and with it come fifteen modules that define closed queries, and four registrations (`Cleap/Bridge/PairRouteClient.lean` pins the list). The edges responsible, from REPORT-V5 F1: `PairComplete → AtomPaired → Tests.AtomSurface`, `PairRecGen → V2Regressions`, and `PairLetF → PairChecked → CheckedPaired`. The generator's closure also holds twelve modules of the test tree.

Two more things belong to the same boundary, from steps P7 and B6. The lifted bits are derived twice, so the two families of tests can't be imported together ("environment already contains `Bool.L.recOn`", REPORT-P7 F8), and the audit of generated code is pinned in two halves. And step V5's and step V7's clients have never been checked in one environment.

The cost is more than build time. A client can benefit by accident from an instance or a registration that an example brought into scope, and a claim's evidence then depends on what happened to be imported.

Parts, in stop order:

- **E3.0** Pin the closure as it is when the step starts.
- **E3.1** The foundations below the examples.
- **E3.2** The pairing theory on the foundations only.
- **E3.3** The ratchet at zero.
- **E3.4** The client in isolation and in company.

You may move declarations and modules under `Cleap/` and `KicsLean/`, split modules, and edit imports and tests. Don't change any statement.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above**; each part leaves `main` building.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| H1 | What is library | The lifted number type and its instances, the registered encoding, atom support, the source language and reader, the pairing rules and their lemmas, the bridges, the claims and the generators. What is an example: a closed `@[logic]` declaration, a registration, and a theorem about one. |
| H2 | Direction of imports | Examples and regressions import the library. No library module imports an example or the test tree. |
| H3 | Names | Declarations keep their fully qualified names in this step, even where a namespace then no longer matches its module's path. The report lists those. A rename is a separate, mechanical step. |
| H4 | A lemma an example proved that the library needs | Moves to the library if its statement mentions no query. If it mentions one, the library's use of it is the fault: restate it without the query, or report it. |
| H5 | Functions the rules mention | A library function a rule's statement names (the addition the tests share, for one) moves with its lift and reference form. A function only examples call stays with them. |
| H6 | The measure | The ratchet of `PairRouteClient.lean`: modules in the generator's closure that define a closed query, and registrations in scope. Target: none and none. And no module of the test tree in the closure. |
| H8 | One derivation of the lifted bits | The second derivation goes: one owner, as for products (D42). Every module that had its own imports the owner's. Declarations of the removed derivation that tests name keep working through the owner's, or the tests are re-pointed; list which. |
| H9 | Status notes | Where a module's introduction or a report's pinned text says a registration is refused and it is now accepted (`Cleap/Bridge/PairSourceGen.lean` for the pair encoding), correct the note in the module. Reports aren't edited. |
| H7 | Order of the moves | From the bottom of the import graph up, one edge of F1 at a time, with the whole tree built after each. |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| C1 | The ratchet | The empty list and zero registrations |
| C2 | The generator's closure | No module under `Cleap/Tests/`, and none that defines a closed query |
| C3 | Step V5's client and step V7's client, each in a module that imports the library only | The same generated theorems, with the same types as before the step |
| C4 | The same clients with unrelated examples imported beside them | Claim types, the instances selected and the axiom profiles equal to C3's |
| C7 | One module that imports both families of tests and both clients | Builds; one audit of generated code over all of it, pinned once |
| C8 | A second `deriving Lifted` for the bits anywhere | Refused by the owner check, naming the owner |
| C5 | Every pinned record, audit count and axiom list in the tree | Unchanged, or each change listed with its cause |
| C6 | The owner check and the migration list | Updated for the moved modules |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit re-pinned.
- [ ] E3.0: the closure pinned. E3.1 and E3.2: the three edges of F1 removed. E3.3: C1, C2.
- [ ] E3.4: C3 to C8.
- [ ] No statement changed; no declaration renamed.
- [ ] `doc/TRACE.md` gains section 79. `doc/reports/REPORT-E3.md` is added.

## Out of scope

- Renaming namespaces to match paths.
- Any new rule, emitter or claim.
- Splitting the runtime (`KicsLean/`) into packages.

## What to report back

In `doc/reports/REPORT-E3.md`: the status of each criterion; **design findings** against D32, D42 and H1–H7, with evidence (this matters most). In particular: which lemmas turned out to mention a query and what was done; what C4 found, if anything differed; how the library's build cost changed for a client; the list of names whose namespace no longer matches; and what layering rule would keep the boundary from eroding. Don't edit `doc/DESIGN.md`; propose changes in the report.
