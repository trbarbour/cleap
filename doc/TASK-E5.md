# Task brief: step E5 (the boundary's remaining faults; instances on owned lifts; what a generator records)

19 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-NEG1-B7-P8-P9-V8-S9-E4.md` (its sections on B7 and on E3 after E4), `doc/reports/REPORT-E4.md` (F1, F8, F9, F11, proposals P2, P3, P5), `doc/reports/REPORT-P8.md` (F8, proposal 5), `doc/reports/REPORT-B7.md` (F6, F7, proposal 4), and `doc/DESIGN.md` D29, D32, D42, L13, L16, L22

## Goal and scope

Step E4 built the inventory of modules, the import table and the audit's coverage by name, and that coverage check found 55 production modules the hand list had missed. Astra accepts it and lists what it doesn't yet show. Read on `main` at `98c5ab6`:

- **Registration isn't checked.** Coverage compares the names two generation extensions record with the names the audit loads. A generator that emits a declaration and records it in neither is invisible to both sides.
- **An instance no claim selects isn't checked.** The owner check of step B7 runs on the instances a generated query's claims select (`checkSelectedInstances`). A runtime instance on an owned lift declared outside the owner, selected by no present claim, isn't flagged (REPORT-P8 F8). It can still change another client's search.
- **Classification follows imports, not purpose.** Eleven bridge modules are examples only because they import one and use nothing of it (`Audit/Inventory.lean`). `Cleap.Source.Examples` is library because two of its declarations are used. And not depending on an example doesn't make a module reusable.
- **The role table is incomplete.** Two families of statements are still read by position: the view facts and the raw route's typing argument (REPORT-B7, proposal 4).

Parts, in stop order:

- **E5.1** What a generator emits against what it records.
- **E5.2** A scan for instances on owned lifts.
- **E5.3** Classification by purpose.
- **E5.4** The role table finished.
- **E5.5** Audit jobs derived from the inventory, if a split is needed.

Six tasks run beside or after this one. Each adds modules; whoever merges second adds the inventory's entries and re-pins the audit. `doc/TASK-V9.md` and `doc/TASK-V10.md` add generator code: E5.1's test applies to it once merged, and this step doesn't edit their modules. `doc/TASK-P10.md` adds instances to the product owner's set; E5.2 reads that set as it stands on `main`.

You may edit `Audit/`, `scripts/`, `Cleap/Meta/Inventory.lean`, `Audit.lean` and `Capability.lean` (the owner scan and the decoder's table), `Cleap/Source/Examples.lean` and a new source module beside it, the import lines of the eleven modules, `doc/CHECKS.md`, and tests. Don't change a statement or rename a declaration.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| J1 | Two omissions, two tests | Omission from an audit job (step E4 tests it), and omission from registration. For the second: run a generator in a controlled invocation, take the declarations the environment gained, subtract what the invocation recorded and what Lean itself adds as auxiliaries, by a stated rule, and require the remainder to be empty. Completeness of registration is never inferred from coverage of registered names. |
| J2 | Lean's auxiliaries | Accounted for explicitly: matchers, equation lemmas, `brecOn` and the like, identified by a rule that is written down and tested, not by a pattern that happens to pass. An auxiliary of a generated declaration is audited through its parent, as today. |
| J3 | Which generators | Every command and attribute that emits declarations: the lifter, the connection, goodness, bounds, keys, legality, typing, the pairing, the claims. One fixture per generator. A generator added later without a fixture fails a check that enumerates them. |
| J4 | The scan | Independent of claims. For each owned lift, every global instance of a runtime class whose head is that lift is listed with its defining module, and that module must be in the owner's stated set, `Cleap.Std.ProdBranch` included. A local or scoped instance in a test is told apart from an exported one. |
| J5 | Why a scan | A competing instance of low priority may be selected by no present claim and still be selected in another client. An import check can't see it; the selected-instance check sees only what today's claims select. Both stay. |
| J6 | Clashing environments | Where two clients can't be imported together, the scan runs in each environment separately and the union is reported. |
| J7 | Purpose | A module's category is what it is for. A conflict test, a census, or a pin is a leaf, and stays an example or fixture even when it imports only library modules. Reclassifying one of the eleven as reusable needs its declarations, instances, attributes and commands inspected, and a reason. Dropping an unused import is done for all eleven; reclassification only where the reason holds. |
| J8 | `Cleap.Source.Examples` | The two declarations the library uses move to a source module named for what it holds. The rest becomes an example. Clients are checked in isolation and together after the move (step E3's census). |
| J9 | An excepted edge | None exists now. If one is added, the check also reports the contents of its importers (REPORT-E4 F11). |
| J10 | The role table | The view facts and the raw route's typing proof join it, at version 1 of each new family. The proposition is still rebuilt and compared definitionally. Tests: a renamed role, two roles of the same type interchanged, an unknown version. The check that the bound proof's probe is the search's stays a policy about provenance, apart from the definitional comparison. |
| J11 | Jobs | Derived from the inventory at the first split, with expected names computed independently of the jobs, the union checked, and a budget of time and memory per job stated. If one job still fits the budget, say so and leave it. |
| J12 | Lake targets | Split along the inventory only if the lakefile can read the inventory. A second hand list is not added. |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| C1 | A fixture generator that emits two declarations and records one | Fails, naming the unrecorded one |
| C2 | Each real generator, on its fixture | Empty remainder; the auxiliaries listed with the rule that explains each |
| C3 | A generator with no fixture (a fixture list with one entry removed) | Fails, naming the generator |
| C4 | An unused instance of a runtime class for `Prod.L`, exported from a module outside the owner's set | Flagged, naming the instance and module |
| C5 | The same instance, local to a test section | Not flagged; reported as local |
| C6 | The scan on `main` | No finding, or each finding listed |
| C7 | Each of the eleven modules after its import is dropped | Builds; its category and the reason listed |
| C8 | After J8: the census of both clients | Equal to before the move |
| C9 | J10's three tests | A renamed role and an unknown version refused by name; interchanged roles refused or shown harmless, with the reason |
| C10 | `scripts/test-checks.sh` | Runs C1, C3, C4 from fixtures |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes, with the new checks added; axioms pinned; the audit re-pinned after merging `main`.
- [ ] E5.1: C1 to C3. E5.2: C4 to C6. E5.3: C7, C8.
- [ ] E5.4: C9. E5.5: J11's finding. C10.
- [ ] No statement changed; no declaration renamed.
- [ ] `doc/TRACE.md` gains section 95. `doc/reports/REPORT-E5.md` is added.

## Out of scope

- Renaming namespaces to match modules. It follows this step, as a change of its own: a map from old to new names; the generator's literal names, generated names and owner metadata changed together; client types, selected instances, axioms and claims compared under the map; one transition for aliases, with fully qualified old references tested. An export alone doesn't migrate stored names.
- Migrating the binding search off the untyped class (its census is on `main`; a later step takes it in the census's order).
- Whether a runtime decision computes the intended relation. Neither an inventory of axioms nor structural recursion shows it, and this step doesn't claim it.

## What to report back

In `doc/reports/REPORT-E5.md`: the status of each criterion; **design findings** against D29, D32, D42 and J1–J12, with evidence (this matters most). In particular: what E5.1 found unrecorded, if anything, and the rule for auxiliaries; what the scan found; which of the eleven are reusable and why; whether interchanged roles can be detected at all; and what the rename needs that this step now provides. Don't edit `doc/DESIGN.md`; propose changes in the report.
