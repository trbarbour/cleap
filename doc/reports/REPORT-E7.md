# Report: step E7 (the audit after E6: fixtures, one instance, two providers, uniform groups)

19 December 2026 · brief: `doc/TASK-E7.md` · review: `doc/REVIEW-S11-V12-G1-P12-E6.md` (E6) · design: `doc/DESIGN.md` D29, D42, L13 · code: `Cleap/Std/ProdGen.lean` (instance removed), `Cleap/Tests/E7GateBypass.lean` (new fixture), `Cleap/Tests/CapsuleCount.lean`, `Cleap/Bridge/AuditGates.lean`, `Audit/Coverage.lean`, `Cleap/Std/Contract.lean` and `Audit/Contract.lean` (C7, C8), `Audit/Types.lean` (M4, M5), `Cleap/Meta/Capability.lean` (record removed), `Cleap/Meta/Audit.lean` (comments) · tests: `Cleap/Tests/E7Shape.lean`, `E7ShapeInst.lean`, `E7ShapeGen.lean` (T1, T5), `scripts/test-checks.sh` §7 and §8 (T2), `#guard`s in `Audit/Contract.lean` (T3) and `Audit/Types.lean` (T4, M5) · trace: `doc/TRACE.md` §111

**Status: complete.** All six parts are done, with every test of the brief. No statement changed and nothing was renamed. No generator emits anything new, so no pin of generated code moved.

**Counts** (M9), at this branch's head, which is `main` at `92b4adb` plus this step. They come from `lake exe coverage` and from the pins in `Cleap/Bridge/AuditAll.lean` and `Cleap/Bridge/AuditGates.lean`:

```
decl 2158 expected / 2158 examined / 2158 met, proof 7440 expected / 7440 examined / 7440 met,
gate 6 expected / 6 examined / 6 met (by the job's pinned output), type 72 expected / 72 examined / 72 met
```

The gate job pins 6 gates and no bypass. The type audit pins 72 types in 70 groups, 44 of them groups of inductive predicates.

> **M6, the record of selected instances: removed.** No check, reader or client read `selectedInstExt` (REPORT-E6 F9). Keeping it would have needed a drift check that re-synthesises the six claim instances in a combined client. Y7's check already does exactly that at every generation and registration. What an elaborated claim actually used is in its statement: the claim's type names the instances, and the kernel checked the proof against those. A flat list of constants could not say which instance filled which role, and a record by role would duplicate what the statement already holds. If provenance by role is ever needed, read it off the claim's type. No new record is required.
>
> **M3 found nothing.** Neither owner has two providers for an overlapping head once the duplicate `TypedShape` is gone. The contracts need no declared specialisation.
>
> **M5: no auxiliary needed the pin.** In the 44 predicate groups every constant is a proof or a predicate family. Every recursor, `casesOn` and `recOn` eliminates into `Prop` only. The pinned line reads `0 of their constants can compute data`. A fixture with large elimination shows that the line would list them.

## 1. Criteria, tests and checks

| Item | Status | Evidence |
| --- | --- | --- |
| E7.1, M1 | Done | `Cleap.Std.ProdGen.instTypedShape` is removed. The one instance is `Cleap.Std.ProdInst.instTypedShape`, beside `TermTyping`. `ProdGen`'s docstring says where the instance lives |
| T1 | Done | `Cleap/Tests/E7ShapeInst.lean` imports only `ProdInst`. `E7ShapeGen.lean` imports only `ProdGen`, which reaches `ProdInst` through its own imports. `E7Shape.lean` imports both. In each, `#synth TypedShape (Prod.L α β) (α' × β')` gives `Cleap.Std.ProdInst.instTypedShape` (pinned). `E7Shape` also lists every instance of the class whose head is the product, and finds exactly that one |
| E7.2, M2 | Done | The three deliberate bypasses moved to `Cleap/Tests/E7GateBypass.lean`, which is listed in `fixtureModules` and imported only by `CleapTests` (loaded on its own). `CapsuleCount`, `Cleap.Tests.Audit`, `E5Registration` and `AuditGates` now pin `made without it: []`. With the ordinary jobs, `lake exe coverage` fails on **any** bypass: in the main environment, in a module loaded on its own, or in a gate job's report, pinned or not. With `--job` (a test configuration), E6's rule still applies |
| T2 | Done | The fixture's own `#count_gate_audit` reports all three (pinned: detection fires). `scripts/test-checks.sh` §8 runs `lake exe coverage --expect Cleap.Tests.E7GateBypass`, which puts the bypasses where the ordinary jobs are held to them. It exits 1 and names each with `E7: … the ordinary audit jobs allow no bypass`. That is the "bypass added to a production test module" case without editing a production module in CI. E6's late-bypass test (§7) still passes |
| E7.3, M3 | Done | C7 in `Audit/Contract.lean`: two of the owner's instances of one class of a row whose normalised heads unify (`headsOverlap`: binders opened as metavariables, unified at instance transparency) fail, unless the row declares one a `Specialisation` of the other, with a reason (`Cleap/Std/Contract.lean`). C8: a declared specialisation that names a missing instance, instances of different classes, or heads that don't overlap is stale. Hypotheses are taken to overlap always. Instance arguments are positive requirements, and Lean can't state that two exclude each other, so some context supplies both |
| T3 | Done | `#guard`s on `contractViolations`. Two providers fail with C7. The same pair declared as a specialisation passes. A stale declaration fails with C8. A class in two rows still fails with C6. `headsOverlap` is tested on real instances: general against special overlaps whatever its hypotheses; `List` against `Option` doesn't; renamed variables do |
| E7.4, M4 | Done | `uniformClass` in `Audit/Types.lean`: `groupOf` classifies every member and fails with T6, naming the first member whose classification differs from the first member's. **Where the guarantee comes from:** Lean's kernel. Every type of one mutual declaration must live in the same universe, so either all members end in `Prop` or none does. The lifter relies on nothing more. The check stays, as the brief asks |
| T4 | Done | On the check: `uniformClass [(P, Prop), (Q, Type)]` fails, naming `Q` (`#guard`). On the fixture: the group with one member in `Prop` and one in `Type` is refused by the kernel (`(kernel) mutually inductive types must live in the same universe`, pinned), with the environment restored |
| M5 | Done | `proofLike`: a constant whose type is a proposition, or whose applications are propositions. In a predicate group such a constant may have the proof profile. Every other constant of a predicate group can compute data. Each is counted in a second pinned line, and named with its profile when that profile isn't `none`. Types in `Type` and their auxiliaries keep the strict profile, as before. Fixture `Audit.Types.E7Large` (a `Prop` with one constructor, so large elimination): `3 of their constants can compute data` (its `rec`, `casesOn`, `recOn`), all at `none` |
| E7.5, M6 | Done: removed | `selectedInstExt` and its one write are gone from `Cleap/Meta/Capability.lean`. Y7's check is unchanged, still returns the selected declarations, and its doc says why nothing is kept |
| T5 | Done | `Cleap/Tests/E7Shape.lean` fails if `Cleap.Meta.selectedInstExt` is declared. A text search of the tree finds no other mention |
| E7.6, M7 | Done | Comments on `scopeKey`, `ScopeMemo` and `structuralViolationsM` now say this. A 64-bit key doesn't keep scopes apart. What does is a fresh memo per run, for one environment, generated set and inventory (`auditNames`, `structMismatches`). Nothing is shared across runs |
| M8 | Done | `countsLine`: per kind, `expected / examined / met`. For `gate`, the third column says `(by the job's pinned output)`. Tested by a `#guard` |
| T6 | Done | §3 |
| Acceptance 1 | Met | `Audit/ExceptionData.lean` is unchanged (empty). R9: 2 deliberate uses, 0 roots. The ordinary job's bypass list is empty, and coverage enforces it |
| Acceptance 2 | Met | The contract rows name classes, operations and facts, never instances. No row named the removed instance, and the product's typing row now has 2 instances (pinned in `Cleap/Bridge/E6Tests.lean`) |
| Acceptance 3 | Met | `paths-ignore` in `.github/workflows/ci.yml` is unchanged, so a docs-only change still skips CI |
| Checks | Done | `lake build --wfail`, `lake test`, `check-forbidden`, `check-classical`, `check-compat`, `check-source-deps` (and self-test), `check-owner-imports` (and self-test), `test-checks`, `gen-e3-company --check`, `lake exe inventory`, `lake exe coverage` |

## 2. Findings

**F1. Removing one instance moved the owner scan's pins.** `Cleap/Bridge/E5OwnerScan.lean` (62 to 61, 61 to 60), `Cleap/Tests/E5RogueInstance.lean` (29 to 28), the owner-scan line of `Cleap/Bridge/E5Registration.lean` (61 to 60) and the contract report in `Cleap/Bridge/E6Tests.lean` (26 to 25 instances; typing 3 to 2). These files are outside the brief's list. Only pinned counts changed in them.

**F2. A kernel error can leave its names behind as axioms.** T4's fixture first ran `addDecl` without restoring the environment. The build passed, but `lake test` then found `Audit.Types.E7P` as an axiom declared outside the fixture list. On a kernel error, Lean 4.25 can keep the declaration's names as axioms, for error recovery. The test now restores the environment. A metaprogram that catches a kernel error and carries on can leave an axiom in a module, and only the audit's axiom rule would notice it.

**F3. Files outside the brief's list.** Besides F1:
- `Cleap/Tests/Audit.lean` and `Cleap/Bridge/E5Registration.lean`: the bypass list in their pinned gate audits is now `[]`.
- `Cleap/Bridge/AuditAll.lean`, `Cleap/Tests/E6GateJob.lean`, `E6GateJobGated.lean`: the type audit's second line (M5).
- `Audit/Inventory.lean`: the fixture and three test modules.
- `CleapTests.lean`, and `Cleap/Bridge/E3CompanyV5.lean`, `E3CompanyV7.lean`: regenerated by `scripts/gen-e3-company.py`, which follows the test root.
- `scripts/test-checks.sh` and `doc/CHECKS.md`.

The tests went into three small modules rather than one fixture, because T1 needs three import shapes.

**F4. Two-provider check, limits.** C7 sees only the owner's instances, the ones the owner scan reports. The owner scan already flags any instance on an owned lift from outside the owner, so a competing provider from outside is J4's case, not C7's. C7 compares heads only, at instance transparency. Two heads that agree only after unfolding a non-reducible definition would not be caught. None exists today.

## 3. Time and memory (T6)

Measured on the same machine (4 cores, nothing else running), each command on its own after `lake build`. `main` at `92b4adb` against this branch. Wall time, and the peak resident memory of the largest process.

| What | Before (`main`) | After |
| --- | --- | --- |
| `Cleap.Bridge.AuditAll` (`#audit_generated`, `#audit_types`) | 64.2 s, 1,451 MB | 64.6 s, 1,446 MB |
| `Cleap.Bridge.AuditGates` | 5.5 s, 1,453 MB | 5.7 s, 1,451 MB |
| `lake exe coverage` | 38.8 s, 1,431 MB | 41.8 s, 1,413 MB |
| `lake exe audit` (`lake test`) | 5.6 s, 1,437 MB | 5.8 s, 1,438 MB |

No material change. The type audit's classification and M5's test add nothing visible. Coverage takes about 3 s more, which is within noise for a check that loads 33 environments in child processes. Running the checks inside the coverage process (out of scope) would cost about AuditAll's 65 s. That is cheap enough to propose if the record's trust ever has to shrink, but nothing here needs it.

## 4. Proposals for `doc/DESIGN.md`

1. D29: the three states, as printed. A verdict for a gate rests on the job's pin. The ordinary jobs allow no count-gate bypass; deliberate ones are a fixture's.
2. D42: C7 and C8. Two providers for one head within a row must be declared as a specialisation, with its reason. Hypotheses always count as overlapping.
3. L13, with M5: a predicate group's constants that can compute data are counted and pinned. Today there are none. The kernel makes a group's classification uniform; the audit checks it anyway.
4. Retire `selectedInstExt` from the design text (B7, Y7): the selection is checked, not kept, and the claim's statement records what was used.
