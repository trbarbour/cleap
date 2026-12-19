# Report: step E8 (a failed generator leaves nothing; the claims command in three phases; exceptions with evidence)

19 December 2026 · brief: `doc/TASK-E8.md` · design: `doc/DESIGN.md` D29, D41, D42 · code: `Cleap/Meta/Atomic.lean` (new: the shared wrapper), every generator's entry point in `Cleap/Meta/` and `Cleap/Bridge/GraphGen.lean` (wrapped; hand rollbacks removed), `Cleap/Meta/PairGen.lean` (the claims command in three phases), `Cleap/Meta/Capability.lean` (`statementDiff`, `statementDiffLines`), `Cleap/Std/Contract.lean` and `Audit/Contract.lean` (C9), `KicsLean/BranchDelivery.lean` (`keptP`) · tests: `Cleap/Bridge/E8Rollback.lean` (the rollback check and E8.1's list), `Cleap/Bridge/E5Registration.lean` (T1, eleven generators), `Cleap/Bridge/E8Tests.lean` (T1 for the pair-source emitter and the completeness check; T2; T3), `Cleap/Bridge/B8Diamond.lean` (T4), `Cleap/Bridge/E8SpecProviders.lean`, `E8SpecClient.lean`, `E8SpecTests.lean` (T5), `AuditFixtures/Recovered.lean` (T6), `scripts/test-checks.sh` §9 · trace: `doc/TRACE.md` §119

**Status: complete.** All six parts are done, with every test of the brief. No statement changed and nothing was renamed. No generator emits anything new on success, so the pins of generated code did not move (`Cleap/Bridge/AuditAll.lean` unchanged). The only pins that moved are messages (the new "differs in" detail, the claims command's new absence lines) and one count (`E4Boundary`: one more declaration visited, `keptP`).

**Counts**, at this branch's head (`main` at `c1859ae` plus this step), from `lake exe coverage`:

```
decl 2356 expected / 2356 examined / 2356 met, proof 8111 expected / 8111 examined / 8111 met,
gate 6 expected / 6 examined / 6 met (by the job's pinned output), type 72 expected / 72 examined / 72 met
```

## 1. Criteria, tests and checks

| Item | Status | Evidence |
| --- | --- | --- |
| E8.1 | Done | §2. `Cleap.Bridge.E8Rollback.multiDeclarationGenerators`, 13 entry points |
| E8.2, H1, H2 | Done | `Cleap/Meta/Atomic.lean`: `atomically` (whole command), `attempt` (one unit that may fail alone, H3), `dryRun` (check, emits nothing), `restoringEnv` (temporary stubs). Each restores the `Environment` value, which holds the constants and the state of every environment extension, so declarations, recovery axioms, claim slots, origin records and audit records all go together. Asynchronous elaboration is off inside, so a kernel error is raised inside the wrapper, not after the command. Every generator's entry point is wrapped (§2). No generator calls `setEnv`; `scripts/test-checks.sh` §9 fails if any module of `Cleap/Meta/` or `GraphGen` other than `Atomic` does |
| T1 | Done | `#e8_rollback kind entry in cmd`: runs `cmd` with `cleap.test.injectFailure`, which makes the outermost `atomically` add a kernel-rejected theorem of `False` **after** the generator's own last declaration and registration. It then checks that the injected failure fired, that the module would export nothing new (no constant, the injected name absent, every persistent extension's export count unchanged), and runs `cmd` again under the same names (it must succeed, adding declarations). Pinned for all 13: eleven in `E5Registration` (each just before the registration fixture that is the retry), the pair-source emitter in `E8Tests`. `#e8_rollback_complete` fails on any generator of the list without a passing check (pinned: all 13) |
| E8.3, H3, H4 | Done | `#logic_derive_claims` now plans each claim (`ClaimPlan`: reused, add, absent) in **resolution**; then each `add` is **validated** by elaborating it in a dry run; a validation failure throws, and the request's `atomically` rolls back everything. **Emission** then commits each claim alone with `attempt`; a claim that fails after validation is rolled back alone and reported (`absent (validated, but its emission failed and was rolled back, alone: …)`), and a claim that needs it is absent (`absent (needs n, whose emission failed)`). A missing schedule fact removes the claims that need it and no others (resolution, as before). `set_option maxHeartbeats 400000` is gone: the split into `resolveClaim`, `resolveCoverage`, `deriveClaims` elaborates under the default |
| T2 | Done | `E8Tests`. A name held by a hand theorem: the collision error, and `#e8_gains` shows nothing gained. Failure injected at `e5s.sound` (after `certified` was committed): `certified` and `covered` added, `sound` absent with the injected reason, `correct` absent because it needs `sound`; gained exactly `certified`, `covered`, `natOnly` and their registrations. Injected at `e5s.covered`: `natOnly`, emitted in the same unit, goes with it |
| T3 | Done | `E8Tests`: a schedule with resource growth only. `certified` and `sound` added; coverage absent (no `LeafProgress`); `correct_at` absent; gained exactly the two claims and their registrations |
| E8.4, H6 | Done | `statementDiff got want roles?` (`Capability.lean`): when both statements apply one head to the same number of arguments, each role whose arguments are not definitionally equal is named, with the differing arguments in the registered theorem's type beside the rebuilt ones, printed plainly, then with `pp.explicit`, then `pp.all`, until they differ in print. Roles: `SourceLevelA`'s (context, reading, program, encoding, instances) for joint sources, the head's binder names otherwise. Used by registration refusals (`logic_capability`, view laws, specification claims) and by the claims command's reuse check. Diagnostic only: acceptance still compares whole statements |
| H7 | Done | Where a differing role is an encoding or an instance, the message adds: a transport theorem from the checked statement to this one is the way across; nothing is transported automatically |
| T4 | Done | `B8Diamond`: the stale registration's message shows `@Faithful.enc … (@instFaithfulProd …)` beside `… faithfulW` and the transport sentence |
| E8.5, H8 | Done | `Specialisation` gains `client`, `combined`, `agreement`. C9 (`Audit/Contract.lean`): the pure part fails an exception naming one instance twice, with no reason, no minimal client, or no combined test. Against the environment (`specialisationEvidence`): the client exists and its value is the intended provider (instance resolution ran when the client was elaborated; the check reads which instance it chose), the client's module imports nothing of the project beyond the providers' modules, the combined test exists, selects the intended provider, and lies in a module of its own that imports the client's; where the providers' data fields differ at the special head (`differingFields`), `agreement` must be an explicit choice (a definition whose value uses the special provider) or a preservation theorem (whose statement names both providers) |
| T5 | Done | `E8SpecTests` on the fixture classes of `E8SpecProviders`: the complete exception passes; without a minimal client: one C9 failure; with a client that selects `general`: one C9 failure; without `agreement` where `op` differs: fails; a client in the test's own module imports too much; a combined test in the client's own module fails; an unrelated agreement (`True.intro`) fails and a preservation theorem passes; two providers agreeing on every field need no agreement |
| E8.6, H9 | Done | `keptP` moved to `KicsLean/BranchDelivery.lean`, and `kept` is now `abbrev kept … := keptP S solver (FeePolicy.slice slice) t n`. No cycle. Two `simp` calls name `keptP` as well. No statement changed |
| T6 | Done | `AuditFixtures/Recovered.lean` catches a kernel error by hand, leaving the axiom `AuditFixtures.Recovered.lost`. The audit's axiom scan (unchanged, H5) reports it under R5 and R7 (`AuditFixtures/expected-audit.txt`) |
| Acceptance 1 | Met | No generator catches a kernel error and carries on outside `Atomic` (§2 lists the remaining `catch`es; none follows an `addDecl`) |
| Acceptance 2 | Met | `Cleap.Std.Contract` declares no specialisation (`example … = 0 := rfl` in `E8SpecTests`); the audit's pins did not move |
| Acceptance 3 | Met | `.github/workflows` unchanged; the `paths-ignore` for docs stays |

## 2. E8.1: the generators that emit several declarations

| Entry point | Emits | Before this step |
| --- | --- | --- |
| `deriving Cleap.Lifted` | the lifted type group, predicates, instances, lemmas | five hand `try … catch _ => setEnv env0` blocks in `Connect.lean`; no rollback of the handler as a whole |
| `@[logic] def` (`elabLogicDef`) | skeleton, lift, evidence | hand rollback in `elabLogicGroup`, keyed on `!hadErrors && hasErrors` |
| `mutual` of `@[logic]` (`elabLogicMutual`) | the group | the same |
| `attribute [logic_narrowing]` | tier 1 lift, evidence | none |
| `#logic_pairing`, `… snd`, `… cmpF` | `q.T`, `q.toRef_eq`, `q.cmpF`, `q.snd` | its own `withRestore` for the atomic branch |
| `#logic_target` | `q.T`, `q.toRef_eq` | none |
| `#logic_derive_claims` | the claims, `q.natOnly`, `q.noAtom` | none around the whole; claims emitted in sequence |
| `#logic_graph`, `… sound`, `… covers` (`GraphGen`) | the graph, parts, typing; closed halves | a local `atomically` (now calls the shared one) |
| `#logic_pair_source` (`PairEnvEmit`) | `q.source`, `q.sourceA` | none |

Single-declaration commands that register (`logic_capability`, `logic_spec_claim`, the negation claims, `#logic_witness`, `#logic_rec_supply`, the count gate, `logic_rigid`) are wrapped too: their declaration is the user's, but their registrations are extension entries, and H1 covers those.

**What had left something behind before.** One case is shown by a test: `Cleap/Tests/CapsuleCount.lean`'s bypass test relied on a failed `@[logic] def` leaving its lift in the environment; with the wrapper the lift is rolled back, and the test now builds its fixture without the generator. Three defects are shown by reading the old code, not reproduced on it: (1) the hand rollbacks keyed on `!hadErrors && hasErrors` did nothing when an earlier command had already logged an error; (2) `elabLogicGroup` did not roll back when attaching attributes failed after the lift was added; (3) the commands marked "none" above kept every declaration made before a failure. With asynchronous elaboration on, a kernel error in any of them would also have left the recovery axiom (E7, F2).

**A registration gap.** `#logic_pair_source` is not among the registration entry points checked by `E5Registration` (that module does not import `PairEnvEmit`). Its rollback check therefore lives in `E8Tests`. Proposal 1 below.

**The remaining `catch`es** in `Cleap/Meta/` and `GraphGen` are elaboration probes in `MetaM`/`TermElabM` (instance synthesis, a proof term tried before it is used), tactic backtracking (`MonoTac`, `Keys`, which restore the tactic state), or rethrow with a better message. None follows an `addDecl`.

## 3. H6: what a type gives back

Everything the current families need. In every statement this step compares, each role is an explicit argument of one head (`SourceLevelA`'s eight arguments; a capability's class; the view laws' and specification claims' heads), and reducible wrappers are unfolded by `whnfR` before comparison. So the roles are recovered from the registered theorem's own type, and **nothing is stored**; the role-with-origin fallback of H6 was not needed.

What can't be recovered: a role when the two statements have different heads, or the same head applied a different number of times. `statementDiff` returns `none` then, and the message shows the two whole statements only (as before this step). This has not occurred in the tests. Where two expressions print the same at `pp.explicit`, `pp.all` is used; if they still print the same (differences only in universe levels or metadata), the plain form is shown.

## 4. Choices made (small, reversible)

1. Injection after the generator's own work (not after its first declaration): it is the stronger test, since every declaration and registration must then be rolled back; the brief's "after one successful declaration" is implied.
2. `#e8_rollback` checks the module's export (declarations and every persistent extension's export count), which is what H2's five absences amount to at the module boundary.
3. `natOnly` is emitted in the coverage claim's unit, so a failed coverage claim takes it along; `noAtom` is probed by a dry run and emitted as its own unit.
4. C9 reads the minimal client's selected provider from the client's value, not by re-running resolution: the client module's elaboration is the check, as H8 says.

## 5. Proposals

1. Add `#logic_pair_source` to the registration entry points (import `PairEnvEmit` in `E5Registration`, or move its fixture there), so that E5's registration check covers it.
2. Keep the injection options (`cleap.test.*`) test-only by a text check, as `unsafe` and `partial` are: no library module sets them.
3. When `statementDiff` returns `none`, say why in the message ("the statements have different heads"), rather than showing only the whole statements.
