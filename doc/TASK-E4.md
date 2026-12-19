# Task brief: step E4 (one inventory of modules; an audit that notices what it wasn't shown)

18 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-P7-S8-V7-P6.md` (its section on E3, and item 1 of the revised sequence), `doc/reports/REPORT-E3.md` (F5, F8, F10, F11, proposals P1, P2, P4, P5), and `doc/DESIGN.md` D29, D32, L13, L15, L16, L22

## Goal and scope

Step E3 built the client boundary: the generator's closure holds no closed query, no registration and no module of the bridge's test tree, and one audit covers both families of tests and both fresh clients. It also found that the clients' generated claims had never been audited. All 24 failed the structural check, through four library lemmas (REPORT-E3 F11).

That audit can't notice the same thing happening again. Read on `main` at `942cfbc`: `Cleap/Bridge/AuditAll.lean` audits what its import list brings in, and the list is written by hand. A new module with generated claims that nobody adds to the list is simply not audited, and the audit stays green.

Three more facts from the same reading. The record of a claim decides what is "library" by module path (`libraryRoots`, `Cleap/Meta/Capability.lean`), so moving `toRef_hom` to `Cleap/Std/` removed it from one record while a lemma of the same kind in `Cleap/Bridge/PairCase.lean` is still listed. The audit's structural check follows modules under `Cleap` outside `Cleap.Tests` (`Cleap/Meta/Audit.lean`), a prefix that includes the bridge's examples and excludes ordinary helpers under `KicsLean`. And `KicsLean/OpenAnswer.lean`, a runtime module, imports `KicsLean/ReferenceMilestone.lean`, an example, for one numeral function, so `KicsLean.Tests` is still in the generator's closure.

Astra's ordering: make omission detectable first. It matters more than a larger heartbeat allowance.

Parts, in stop order:

- **E4.1** The inventory of modules.
- **E4.2** The import check on it.
- **E4.3** The audit's inventory.
- **E4.4** Two policies made explicit. **The part that edits `Cleap/Meta/Capability.lean` starts when step B7 has merged.**
- **E4.5** The runtime's numeral. **Starts when steps S9 and P8 have merged.**

Six tasks run beside this one: `doc/TASK-B7.md` (under way; it owns `Cleap/Meta/Capability.lean` and the claims section of `PairGen.lean` until it merges), `doc/TASK-S9.md` and `doc/TASK-P8.md` (which edit `KicsLean/` and `Cleap/Std/`), `doc/TASK-P9.md` and `doc/TASK-V8.md` (new modules under `Cleap/Bridge/`), `doc/TASK-NEG1.md` (one new module under `KicsLean/`). Each adds modules. This step classifies them; whoever merges second adds the entry.

You may add the inventory and scripts, edit `scripts/`, `lakefile.toml`, `Cleap/Meta/Audit.lean`, `Cleap/Bridge/AuditAll.lean`, `Cleap/Bridge/PairRouteClient.lean`, `doc/CHECKS.md`, and tests; and, in the gated parts, `Cleap/Meta/Capability.lean` (`libraryRoots` only) and `KicsLean/OpenAnswer.lean` with a new runtime module for the numeral. Don't change a statement, and don't rename a declaration.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| H1 | One inventory | A versioned list, in the repository, that gives every module of the project one category: runtime, source, generator, reusable bridge, example, or fixture. Every check that needs to know reads it: the import check, the ratchet of `PairRouteClient.lean`, the audit, and (E4.4) the claims record. |
| H2 | Unclassified is an error | A project module that is in no category fails the check. So does a category for a module that doesn't exist. |
| H3 | Import rules | Stated per pair of categories, as a table in the inventory. Examples and fixtures import anything; nothing but examples and fixtures imports them. The source semantics keeps its stronger rule, as `scripts/check-source-deps.sh` enforces it today: it imports no implementation. A rule "library may import library" alone would let the source semantics import the implementation it is meant to judge; the table must not allow it. |
| H13 | One pinned exception until E4.5 | Today `KicsLean/OpenAnswer.lean`, a runtime module, imports `KicsLean/ReferenceMilestone.lean`, an example, and the move that removes the edge is E4.5, which waits for steps S9 and P8. So E4.2 can't pass on the tree as it is. The inventory carries a list of excepted edges, each with its reason and the part that removes it; that edge is its only entry. The check fails on any forbidden edge that isn't listed and on any listed edge that no longer exists. E4.5 removes the entry with the edge. No module is reclassified to make the check pass. |
| H4 | Build targets | Where a category boundary cuts a Lake library in two (the bridge's pairing theory and its examples are one glob today), split the target if that is cheap; otherwise leave it and say what the split would take. The inventory is the authority either way. |
| H5 | Classification by content | A module is classified by what it declares. A closed `@[logic]` declaration, a registration, or a theorem about one makes it an example. Moving a dependency to a module with a less conspicuous name satisfies a prefix check and establishes nothing; the report lists every module with "Example", "Test" or "Milestone" in its name that is classified as library, with the reason. |
| H6 | The audit's inventory | Enumerate production modules from the build targets. For each, collect the generated declarations and generated proofs it contributes. Compare that set, **by name**, with the union the audit actually visited. A missing name fails, even when the totals agree. |
| H7 | Negative fixtures | Excluded from the production audit by explicit module, listed in the inventory as fixtures, and run in a job of their own with their expected failures. A fixture is never excluded by a pattern. |
| H8 | Cost | If one audit of everything exceeds the budget, split it into bounded jobs whose union is checked by H6. Keep the combined module of step E3 (both families and both clients in one environment) as the test of coexistence. State the budget. |
| H9 | Two policies, not one flag | Which dependencies a claim's record lists as evidence, and where the audit's structural walk stops, are different questions. Each reads the inventory and has its own rule, written down. Whether a declaration is generated doesn't depend on its module's category. The transitive walk for axioms doesn't depend on either. |
| H10 | Before the structural boundary changes | Compare the declarations visited under the old rule and the new, and report every dependency the new rule would no longer visit. Change it only with that list in the report. |
| H11 | The numeral | The helper moves to a runtime module with no example in its imports (the patch saved by step E3 is the starting point). Then the check asserts that neither test tree is in the generator's closure. |
| H12 | Expected types | The comparison of the two clients (`Cleap/Bridge/E3Census.lean`) stays. Beside it, the public claims of each client get explicit expected types, since both sides of a comparison can change together. A smaller test in one module compares public claim types and selected instances, allowing private helpers such as matchers to differ. |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| C1 | A new module added to no category | The check fails, naming it |
| C2 | A reusable-bridge module made to import an example | Fails, naming the edge |
| C3 | A source module made to import a runtime module | Fails, by the stronger rule |
| C12 | The excepted edge of H13: present before E4.5; a second runtime module made to import the same example; the entry kept after the edge is gone | Passes; fails, naming the new edge; fails, naming the stale entry |
| C4 | A module with one generated claim, omitted from the audit | The audit fails, naming the claim |
| C5 | Two modules swapped so that the totals agree and one name is missing | Fails on the name |
| C6 | The fixtures' job | Each fixture fails as expected; none is in the production audit |
| C7 | `toRef_hom` moved between two library modules (in a scratch copy, or by a test of the rule) | The record of `e12.sound` is unchanged |
| C8 | The structural walk under the old and the new boundary | The difference is the list in the report, and no other |
| C9 | After E4.5: the generator's closure | No module of `Cleap.Tests` and none of `KicsLean.Tests` |
| C10 | Expected types of the public claims of both clients | Stated and checked |
| C11 | `scripts/test-checks.sh` | Runs C1 to C6 from fixtures, as it runs the other checks' negative cases |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes, with the new checks added to it; axioms pinned; the audit re-pinned.
- [ ] E4.1 and E4.2: the inventory, the table, C1 to C3, C11, C12. E4.3: C4 to C6, the budget stated.
- [ ] E4.4: C7, C8, C10; the `Capability.lean` part after B7. E4.5: C9, after S9 and P8.
- [ ] No statement changed; no declaration renamed.
- [ ] `doc/TRACE.md` gains section 86. `doc/reports/REPORT-E4.md` is added.

## Out of scope

- Renaming namespaces to match their modules. It is a change of its own, after the boundary checks: with an explicit map from old to new names, the generator's literal names and persistent keys changed in the same commit, a downstream client that checks the old spellings, and the census run against the map. An `export` alone isn't assumed to keep the names metaprograms see.
- Owners for the lifted lists and options, which only examples use.
- A general theorem that elaboration is independent of imports. The census is evidence about two clients.

## What to report back

In `doc/reports/REPORT-E4.md`: the status of each criterion; **design findings** against D29, D32 and H1–H13, with evidence (this matters most). In particular: what the audit's inventory found that the hand list had missed, if anything; the modules whose category was not obvious, and why each went where it did; H10's list; whether the Lake targets could follow the inventory; and what the rename needs that this step now provides. Don't edit `doc/DESIGN.md`; propose changes in the report.
