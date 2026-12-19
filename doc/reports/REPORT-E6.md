# Report: step E6 (what the gate actually checked; generated types; the owner's capability contract)

19 December 2026 · brief: `doc/TASK-E6.md` · design: `doc/DESIGN.md` D29, D42, L13 · code: `Cleap/Meta/Ext.lean` (`AuditKind`, `auditRunExt`, `generatedTypeExt`), `Cleap/Meta/Audit.lean` (records what `#audit_generated` checked; the scope memo keyed by the scope), `Cleap/Meta/CountGate.lean` (records what `#count_gate_audit` checked), `Audit/Types.lean` (`#audit_types`), `Audit/Contract.lean` and `Cleap/Std/Contract.lean` (the owners' contracts), `Audit/Coverage.lean` (expected against checked), `Audit/Inventory.lean` and `Audit/InventoryMain.lean` (the jobs; who may write the record), `Audit/Registration.lean` (the types' clause against the record), `Cleap/Meta/Types.lean`, `Cleap/Meta/Connect.lean` (the lifter records its types) · jobs: `Cleap/Bridge/AuditAll.lean` (now also `#audit_types`), `Cleap/Bridge/AuditGates.lean` (new) · tests: `Cleap/Bridge/E6Tests.lean` (T4, T5), fixtures `Cleap/Tests/E6GateFixture.lean`, `E6GateJob.lean`, `E6GateJobGated.lean` (T2), `scripts/test-checks.sh` §4 and §7 (T1–T3) · trace: `doc/TRACE.md` §104

**Status: complete.** E6.1, E6.2 and E6.3 are done, with every test of the brief. On `main` after this step, `lake exe coverage` reports, per audit kind, `decl 2115 expected / 2115 checked, proof 7006 / 7006, gate 6 / 6, type 72 / 72`. The exception list is still empty. No statement changed and nothing was renamed. No pin of generated code moved, because no generator now emits anything new. The generators record more, and two audit commands are new.

> **Headline 1 (D29).** Coverage is now a comparison of pairs (audit kind, declaration name). *Expected* is what the four recording extensions hold over the whole inventory. *Checked* is what an audit command reports having checked, in the job's own module. Before this step the six count gates were counted as visited because `AuditAll` *imported* their modules. Only `Cleap.Tests.CapsuleCount` ever ran the gate audit, and that module is not a job. Now the gate audit is a job of its own, and dropping it fails coverage, which names all six gates (T1).
>
> **Headline 2 (D29, L13).** Generated inductive types are recorded and checked directly: 72 types in 70 mutual groups, with 507 constructors, 72 recursors and 1,634 of Lean's auxiliaries. All are safe and total. An inductive *predicate* is not free of axioms: its constructors mention instances whose proofs use `propext` and `Quot.sound` (F4).
>
> **Headline 3 (D42).** The product's contract has 13 rows and the bits' contract has 14. Every one of the owners' instances has its row, and every row has its instances. The table shows that the product exports two `TypedShape` instances (F7).

## 1. Criteria, tests and checks

| Item | Status | Evidence |
| --- | --- | --- |
| E6.1, Q1 | Done | `AuditKind` (`decl`, `proof`, `gate`, `type`), one per recording extension. `#audit_generated` records `decl` and `proof` pairs after every check has passed. `#count_gate_audit` records a `gate` pair for every gate declared in its environment. `#audit_types` records `type` pairs. `lake exe coverage` compares the two sets by pair and prints both differences (`coverageDiff`, tested in `Audit/InventoryTests.lean`) |
| E6.1, Q2 | Done | `checkedBy` reads `auditRunExt.getModuleEntries` of the job's own module only. Records written by a module the job merely imports count for nothing |
| E6.1, the single gate audit over the main environment (review of E5) | Done | Job `Cleap.Bridge.AuditGates` (it imports `AuditAll` and runs `#count_gate_audit`, pinned). Coverage also scans the main environment, and each module loaded on its own, for gate bypasses (`gateBypasses`). Each bypass must be among those a run of the gate audit in a job's own module reported when it ran (`auditBypassExt`, a snapshot taken by `#count_gate_audit`), which that job's pin lists. A bypass declared after the audit command doesn't count (fixture `Cleap.Tests.E6GateJobLate`, `test-checks.sh` §7; found by Codex on PR 202). So the audit's reach is the main environment, not only the job's imports |
| E6.1, separate modules | Done | A module loaded on its own must record nothing, of any kind (it used to be checked for the two old extensions only) |
| T1 | Done | `lake exe coverage --job Cleap.Bridge.AuditAll` (gate job omitted; the same gated modules imported) exits 1. It names the 6 gates and the 3 unpinned bypasses, and reports `gate 6 expected / 0 checked` (`test-checks.sh` §7) |
| T2 | Done | `--expect Cleap.Tests.E6GateFixture --job Cleap.Tests.E6GateJob` exits 1, naming `e6g.countGate`. The control job, which also runs the gate audit, passes. `--expect` is the test configuration: it takes the expected pairs from the named modules |
| E6.2, Q3 | Done | `generatedTypeExt`. The lifter records `T.L` before it emits the functions that use it, and records `SW`, `TY`, `AW`, `Legal` and `Approx` beside their lemmas, inside the blocks that roll back on failure. `#audit_types` (`Audit/Types.lean`) checks, for the group of each recorded type: (T1) the whole group is recorded; (T2) every constructor and every recursor is present; (T3) the auxiliaries, found by E5's rule (`auxKind?`) and reached through a clause chain that ends at a member or a constructor; (T4) safety (not `unsafe`, partial, `implemented_by` or `extern`); (T5) axioms. Pinned in `AuditAll` |
| Fixtures independent of the records (review of E5) | Done | The registration check keeps its own types' clause. A type the clause admits that `generatedTypeExt` did not gain fails (`TYPE NOT RECORDED`). `generatedTypeExt` is not a row of the recording table, so no fixture pin moved |
| T3 | Done | `test-checks.sh` §7. A generator that emits a lifted inductive and doesn't record it fails registration, naming `E6T3a`. A generator that records a type whose constructor is `unsafe` fails `#audit_type_decls`, naming `E6T3b.mk`. Both run as scratch files, because the text check refuses that keyword in the tree |
| Q4 | Done | `ScopeMemo` is now keyed by `scopeKey generated lib`, a hash of the generated names and of the inventory's library modules. A stored result is read only under its own key, and storing under a new key drops the old results. Facts about a constant (`StructMemo`) are still cached across roots and scopes |
| T4 | Done | `#guard` lines on the memo itself (`Cleap/Meta/Audit.lean`). In `E6Tests`, scope A (with `Nat.gcd`) and then scope B (without it) share one memo. B's result is `[]`, the same as the reference walk, while A's is `[Nat.gcd._unary]` |
| E6.3, Q5 | Done | `Cleap/Std/Contract.lean` (data). Each row gives a capability, its classes, its operations (fields of those classes), the hypotheses an instance may place on the field types, and the owner's facts. `Audit/Contract.lean` checks C1 (a row class with no instance), C2 (an instance with no row), C3 (a hypothesis not in its row), C4 (an operation that is no field), C5 (an undeclared fact) and C6 (a class in two rows). `#owner_contract` requires every owner module to be imported and every owned lift to have a contract |
| Q6 | Done, two demand rows | The product's rows: terms, lifting, meaning, typing, order, scope, branching, demand bound, *demand bound, scoped*, generator facts, projections, legality, joint meaning. P12 has not merged, so the demand bound is two rows, as the brief says. When P12 folds `DemandBound.Scoped` into `DemandBound`, C1 will fail on the second row until it is removed |
| Q7 | Done | The owner scan (E5.2) and the check on selected instances (B7) are unchanged. The contract check reads the owner scan's unflagged findings |
| T5 | Done | `E6Tests`. Without the legality row: two C2 failures (`Prod.L.instLegalShape`, `ProdLegal.instLegalProbe`). With the owner's `instLegalProbe` dropped: one C1 failure (`LegalProbe`) |
| Reference test (Q5) | Done | `#owner_contract_reference prod Pt.L`. The derived `Pt` (two numbers) supplies only the terms and lifting rows. A report, not a failure (F8) |
| T6 | Done | §3 |
| Acceptance 1 | Met | `coverage: decl 2115 expected / 2115 checked, proof 7006 expected / 7006 checked, gate 6 expected / 6 checked, type 72 expected / 72 checked` |
| Acceptance 2 | Met | `Audit/ExceptionData.lean` is unchanged (empty). R9: 2 deliberate uses, 0 roots |
| Acceptance 3 | Met | CI already runs `lake exe coverage` (now by pair), `lake exe inventory` (now also the writer check), `test-checks.sh` (T1–T3) and the build (T4, T5, the two jobs, the contract check). `paths-ignore` is unchanged, so a docs-only change still skips CI |
| Checks | Done | `lake build --wfail`, `lake test`, `check-forbidden`, `check-classical`, `check-compat`, `check-source-deps`, `check-owner-imports`, `test-checks`, `lake exe inventory`, `lake exe coverage` |

## 2. Design findings

**F1. Can *checked* be produced without trusting the job that reports it? No, not as built, and not cheaply.** A pair is checked because the audit command, run in the job, wrote it to the job's `.olean`. That rests on three things.

- The commands' own code writes a `decl`, `proof` or `type` pair only after every check passed. A `gate` pair is written whatever the outcome, because the gate audit's verdict is its pin.
- Nothing else writes the record. `lake exe inventory` refuses any module outside five named ones whose source names the extension or its writer (tested on a forged module in a scratch tree). That is a check on text. A metaprogram that reaches the extension by a computed name would evade it, as would one that registers a lookalike. A reviewer would see it, and no check would.
- Lake rebuilt the job when an input changed.

There are two ways to stop trusting the job. Coverage could run the checks itself, which makes it the audit job: about 70 s more in its process, and the reported pairs become computed pairs. Or each check could produce a certificate the kernel verifies, which is not available, because checks 1 to 3 are metaprograms. I recommend keeping the record. If the trust has to shrink, fold the audit into the coverage executable rather than adding certificates.

**F2. Importing was taken for checking, for the gates.** E4's coverage counted every generated name the job *loaded* as visited. For `generatedExt` and `generatedProofExt` that was right in practice, because the one job ran `#audit_generated` over everything it loaded. For the gates it was not. The six gates' audit ran only in `Cleap.Tests.CapsuleCount` and inside E5's registration fixture, and neither is a job. With Q2, the job's own record is the only evidence, and coverage now says so for each kind.

**F3. The gate audit's reach, and its fixtures.** `#count_gate_audit` scans the constants of its environment, so a job audits bypasses only where it imports. Coverage now runs the bypass scan over the main environment too, and requires each bypass found there to be in a gate job's environment, where that job's pin lists it. Three deliberate bypasses (`bypassFixture`, `consumeFixture`, `transportFixture`) live in a production test module, `Cleap.Tests.CapsuleCount`, so they are pinned twice. **Proposal:** move them to a fixture module. Then the main environment has no bypass at all, and the pin in `AuditGates` becomes an empty list.

**F4. Types: inductive predicates use the proof axioms through their indices (L13).** The type audit requires profile `none` for a type, its constructors and recursors, and the auxiliary definitions of a group of types in `Type`. All 13 lifted types pass. The lifter's predicates (`SW`, `TY`, `AW`, `Legal`, `Approx`) do not. For example, `Bool.L.TY.hole` mentions `KicsLean.instTermTypingLBool`, whose field `probe_ok` is proved with `propext` and `Quot.sound` (`… → checkConstraint_compatible → eq_false → propext`). An inductive predicate's constructors state facts about instances, so the instances' proofs are reached. For a group of predicates, and for every auxiliary theorem, the audit therefore allows the proof axioms, which is L13's rule for proofs. The pinned profile is 1,770 `none` and 515 `propext + Quot.sound`. **Proposal (L13):** say that "generated computation uses no axioms" covers types in `Type`, and that a generated predicate is a proof object with the proof profile.

**F5. Generated types and the registration rule.** Recording the types didn't move any fixture: the types' clause admits exactly the types the lifter now records, in every lifter fixture. That two-way check stays the test of the clause. No other generator emits an inductive type today (searched: the six emission sites are in `Types.lean` and `Connect.lean`).

**F6. The memo key is a hash.** Q4 asks for the inventory's hash. A 64-bit collision between two scopes would let one scope's result be read in the other. Using the set itself as the key would rule that out, at the cost of comparing about 9,200 names per lookup, or once per run with an identity check. Today one run uses one scope, so nothing is reused at all. The key makes the rule hold by construction if that changes.

**F7. Capabilities of the product that had no natural row (D42).**

- **Typing has two `TypedShape` instances** for `Prod.L`: `Cleap.Std.ProdGen.instTypedShape` and `Cleap.Std.ProdInst.instTypedShape`, with the same hypotheses. Both are global, so which one a client selects depends on priority and order of declaration (not checked here), and the other is dead weight or a silent alternative. **Proposal:** keep one (P12 or the next owner step).
- **Projections** have no class. `fstP` and `sndP` are definitions, and their meaning is the facts of `ProdProjSem`, so the row is facts only. The check can say they exist, not what they mean.
- **The bits have capabilities the product lacks:** `Unify`, `Known`, `Embed`, `KnownSW`, `EmbedSW`, `Completes`, `Conserves`, `ConservesScoped`, `MonoSem`, `KnownMono` and `LawfulProbe`, all from the connection to a reference type. The product isn't transported from a reference, so those rows are absent, not missing. Two of them have no row of Q6's: unification and conservation (rows of the bits' contract only).
- **The hypotheses on fields show the two-class demand bound.** `instDemandBound` takes both `DemandBound` and `DemandBound.Scoped` of each field, and so does `instDemandScoped`. That is P12's subject.

**F8. The reference lift is mostly a gap.** `Pt` (two `N` fields, `deriving Lifted`) has no reference type, so it is never connected. Its lift has only `NonDet`, `Normalize` and `Lifted`, so it supplies two of the product's 13 rows. A derived lift of a structure gets no runtime capabilities beyond terms. That is the case for an owner of structures, and for the transport (D42) that a later step generalises.

**F9. Recorded, and read by no check.** `selectedInstExt` (step B7: the declarations each query's claim instances were built from) is written and never read. The check on selected instances runs at registration and keeps no use for the record. Every other extension a generator writes is read by a check, a reader or the registration rule. `skeletonExt` and `liftedTypeExt` are read only by the registration rule and the generators, not by the audit.

**F10. Files outside the brief's list.** The brief lists `Audit/`, the recording part of `CountGate.lean`, the recording table of `Capability.lean`, the CI workflow and a contract module. The step also needed:

- `Cleap/Meta/Ext.lean`: the extensions;
- `Cleap/Meta/Audit.lean`: recording, and Q4;
- `Cleap/Meta/Types.lean` and `Cleap/Meta/Connect.lean`: the lifter's recording calls only, with no change to what is emitted;
- `Cleap/Meta/Inventory.lean`: the contract module's category;
- `lakefile.toml`, `CleapTests.lean`, `scripts/test-checks.sh` and the import list of `Cleap/Bridge/E5Registration.lean`: the registration check requires every generator module to be imported.

`Capability.lean` was not edited. The contract is data in `Cleap/Std/`, and its check lives in `Audit/`, so the generator never reads the contract.

## 3. Time and memory (T6)

Measured on the same machine (4 cores), each command on its own, after `lake build`. Wall time, and the peak resident memory of the largest process.

| What | Before (`main`, 9db7e29) | After |
| --- | --- | --- |
| `Cleap.Bridge.AuditAll` (`#audit_generated`; after: also `#audit_types`) | 58.9 s, 1,412 MB | 67.3 s, 1,418 MB |
| `Cleap.Bridge.AuditGates` (new) | — | 6.2 s, 1,437 MB (mostly loading `AuditAll`'s environment) |
| `lake exe coverage` | 23.8 s, 1,413 MB | 43.4 s, 1,422 MB |
| `lake exe audit` (`lake test`) | 6.1 s, 1,427 MB | 6.8 s, 1,427 MB |

`AuditAll` takes about 8 s more: the type audit itself, and loading `Audit.Types` and the registration rule it uses, inside the same heartbeat budget. The coverage check takes about 20 s more: it now runs the count gate's bypass scan (a walk over every constant) in each of the 33 environments it loads, the main one, 30 loaded on their own and the two jobs. Memory is unchanged, at about 1.4 GB for every process. The whole audit in CI goes from about 89 s to about 123 s on this machine, against the 5-minute budget for the job.

## 4. Proposals for `doc/DESIGN.md`

1. D29: coverage is by pair of audit kind and declaration name, with *checked* read from the job's own module. The record is trusted as the audit command's report, and only the audit's modules may write it (F1, F2). Add the gate job, and the bypass scan over the main environment (F3).
2. D29: `generatedTypeExt` and the type audit. The registration rule's types' clause stays independent and is compared with the record (F5).
3. L13: generated predicates have the proof profile; types in `Type` have none (F4).
4. D42: the contract table and C1–C6. The product's two `TypedShape` instances (F7). Unification and conservation are capabilities of a lift connected to a reference type.
5. Move the gate audit's three bypass fixtures into a fixture module (F3).
6. Either read `selectedInstExt` in a check or stop recording it (F9).
