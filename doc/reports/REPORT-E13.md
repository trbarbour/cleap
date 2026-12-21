# Report: step E13 (a derived lemma has one provider; the older numeral spelling retired)

21 December 2026 · brief: `doc/TASK-E13.md` (Fable's PR 277) · trace: `doc/trace/E13.md` · Fable's ruling: `/mnt/project-files/e13/fable-ruling.md` (no escalation)

**Status: E13.1 to E13.3 done.** `Cleap.Std.add.toRef_rec` has one declaration, in `Cleap.Bridge.AddRefRec` (acceptance 1). The rename rule was applied against `main` at `be98ca1` (acceptance 2, §2 F6). `lake build --wfail`, `lake test`, `lake exe inventory`, `lake exe coverage` and every CI script pass locally on the branch merged with `be98ca1`. `doc/DESIGN.md` and the generators are not edited.

## 1. Decisions and tests

| Item | Status | Evidence |
| --- | --- | --- |
| S1 | Done. `Cleap/Bridge/AddRefRec.lean` runs `recToRef` on `Cleap.Std.add.L` and registers itself with `#logic_provider`. The modules that derived the lemma themselves (`PairGenReg`, `V5Emission`, `E11Client`, `E12UseA`, `E12UseB`, and `M4Client`, which landed with M4 during review and was caught by the provider check on refresh) import it; `recToRef` then finds the name and returns early. | `Cleap/Bridge/AddRefRec.lean` |
| S2 | Done: no other content; downstream set in §2 F3. | — |
| S3 | Done. `providerExt` holds per-module registrations. `providerConflicts` reads, for each provided name, the modules that register it and the modules whose own `generatedExt`/`generatedProofExt` entries record it, and reports a conflict when they are more than one module. It reads per-module entries only, so the answer doesn't depend on import order. `#provider_check` throws the conflicts; `AuditAll` runs it, and coverage checks the whole tree. | `Cleap/Meta/Provider.lean`, `Audit/Coverage.lean` |
| S4 | Done. `#logic_provider` refuses when a provider is already visible ("…which stays registered"), refuses a name declared in another module, one not declared, and one not recorded as generated here. A refusal leaves the registry unchanged. | `Cleap/Bridge/E5Fixtures/Provider.lean` |
| T1 | Done: the E12 diamond guards now read the record at `Cleap.Bridge.AddRefRec`; clients' statements unchanged. | `E12UseA`, `E12UseB`, `E12DiamondAB`, `E12DiamondBA` |
| T2 | Done with scratch siblings: `E13ProvA` (provider of `tw.toRef_rec`) and `E13SibB` (derives it itself through `#logic_pairing_snd`), joined by `E13JointAB` and `E13JointBA`. Both orders give the same refusal naming both modules; afterwards `providersOf` is `[E13ProvA]` and ProvA's record stays. The coverage self-test runs both and requires exit 1 with the message. | `Cleap/Tests/E13*.lean`, `scripts/test-checks.sh` |
| S5, T3 | Done. Every declaration whose type mentioned `Cleap.Std.gn` was listed from the audit environment before the change: 87. Generated claims: `coversAt`/`coversAtRead` of `E11Client.plus`, `E5Registration` (`e5g`, `e5g2`), `G1`/`G2`/`G3`/`G5`/`G6` queries (`OrderA`/`OrderB`), `M1Client`, `M1Tests`, `M2Client`, `M3Client`, `M3Tests`, `R4Tests`, `U1Tests`, `U2Tests` and others. Library and test lemmas: `Graph.canonAt_root`, `coversAt_of_graphCovers`, `gn_of_matches`, `gval_numeral`, `numeral_of_admissible`, `LetFuelCall.gval_gn`, `call5_bound_exposes`, `loop_bound_unfinished`, the `PairComplete` lemmas, `P11Alias` `σkj_field0/1`, `P11Query.decode_gn`, `PairRunP8.decode_gn`, `typeCodeOf_ctxP`, `NEG3Complement.natOf_gn`, `AtomPaired.typeCodeOf_two`, `Binder.num_eq_gn`, `num_toVal_peN`, `E11Client.num_eq_gn`, the `E12Numeral` equations. All moved to `KicsLean.num` in one change (about 50 files). After it, the only constant mentioning `gn` is the compatibility theorem `Cleap.Std.gn_eq_num`. | `Cleap/Std/Ground.lean`, `Cleap/Bridge/E12Numeral.lean` |
| S5 renames | `matchesTypeCode_gn` → `matchesTypeCode_num`, `gval_gn` → `gval_num`, `natOf_gn` → `natOf_num`, `gn_of_matches` → `num_of_matches`. Removed: `decode_gn` (in `P11Query` and `PairRunP8Source`; it is `KicsLean.N.L.decode_num`), `num_eq_gn` (in `Binder` and `E11Client`; it is `gn_eq_num`), and E12's `gn_zero`, `gn_succ`, `gn_eq_num` in `E12Numeral` (now `rfl` checks on `num` there). No deprecated aliases for the old lemma names, on Fable's ruling. | compatibility note in `Cleap/Std/Ground.lean` |

## 2. Findings

**F1. Other duplicated derivations.** Scanned on the audit environment: the B7 claims `B7Base.b7q.{certified, correct_at…, covered_at…, natOnly, sound}` are each derived in both `B7Names` and `B7NamesOne`, with no provider; `E12NoProvBase.thr.toRef_rec` in `E12NoProvA` and `E12NoProvB` (intentional: E12's T1b fixture, moved off `add` so `add` keeps one declaration). Neither is refused, since neither name has a provider; S3 applies to provided names only. Hand-written copies of the numeral function, not derivations but the same kind of duplicate: `T6Joint.numG`, `Cleap.Tests.ScopedProducts.num`, `KicsLean.EqualityTests.num`.

**F2. Placement (disagreement with the brief).** The brief puts the bridge module beside the owner. The inventory forces `Cleap/Bridge/`: a module under `Cleap/Std/` must be a library module that the root imports, and importing the generator (`Cleap.Meta.PairTarget`) from there would put the pairing machinery under the root's library import set. `Cleap.Bridge.AddRefRec` is a bridge-part module, listed in `bridgeModules`; its doc says why.

**F3. Downstream set (S2).** 45 of 602 modules import `Cleap.Bridge.AddRefRec` transitively, all in `Cleap.Bridge`; no library module does. An edit to it rebuilds those 45.

**F4. Residuals (Fable's ruling).** (a) A joint importer that runs no `#provider_check` is caught only by CI's coverage step, not at its own elaboration. (b) Siblings whose derivations have different types hit Lean's "already contains" import error before any check runs; S3 covers the identical case. (c) A refusal at import time, from a throwing `addImportedFn` on `providerExt`, would close (a); it is left as a future option because an import-time throw stops every importer, including the audit.

**F5. Pins.** New pins: `AddRefRec` (one proof), `E12NoProvBase`, `E5Fixtures.Provider`. Two moved by attribution only: `PairGenReg` proofs 30 → 29 (the lemma now lives in `AddRefRec`) and `E12NoProvA` 10 → 11 (`thr.toRef_rec` is attributed to the first declarer, as E12 F1 described). No pin moved for the `gn` → `num` rename: the generated statements changed spelling only (T3).

**F6. Rename rule (CHECKS rule 7).** Branch point `bcbfa53`; `main` then gained PR 275 (V19, `be98ca1`), changing `Audit/Coverage.lean`, `Audit/InventoryExamples.lean`, `Cleap/Bridge/Regions.lean`, `V10Tests`, `V18Lams`, `V18Tests`, `V19Tests`, `Cleap/Meta/CaseTree.lean`, `Lift.lean`, `PairTarget.lean`. None uses `gn`. The branch was merged with `be98ca1` (conflicts in `Audit/Coverage.lean`, all additive, both sides kept) and the combined tree built and checked.

## 3. Proposals for Tim (`doc/DESIGN.md` not edited)

1. **Providers for the B7 claims** (F1): give `B7Base.b7q`'s claims one provider, or record that a test may derive a claim twice when no provider exists.
2. **Remove `gn`** after a deprecation period: delete the abbrev and `gn_eq_num`.
3. **Import-time refusal** (F4 c), if a refusal at the joint importer's own elaboration is wanted without a check command.
