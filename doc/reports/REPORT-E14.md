# Report: step E14 (a claim derived twice on purpose; the older numeral spelling deleted)

22 December 2026 · brief: `doc/TASK-E14.md` · review: `doc/REVIEW-V20-M4-G10-A5-P19-E13-I7-I8-I9.md` §5 · trace: `doc/trace/E14.md`

**Status: E14.1 to E14.3 done.** Only one other test derives a name twice: E12's fixture for a lemma with no provider (F1). No pin moved. `doc/DESIGN.md` is not edited.

## 1. Decisions and tests

| Item | Status | Evidence |
| --- | --- | --- |
| S1 | Done. Coverage now refuses any generated name recorded in two or more modules with no provider. `derivedTwiceExceptions` lists the allowed cases: the modules, the names, the reason. A listed name must be derived by exactly the listed modules, and these must be tests (the inventory's examples). On the whole tree, an entry that nothing matches also fails. | `Audit/Coverage.lean` |
| T1 | Done. Third module: `Cleap.Tests.E14ThirdB7` derives B7's claims again, and `lake exe coverage --expect Cleap.Tests.E14ThirdB7Joint` fails and names it. Production module: `#guard`s add `Cleap.Bridge.AddRefRec` to the list and get a refusal. | `scripts/checks.d/064-E14-derived-twice.sh`, `Audit/Coverage.lean` |
| S2, T2 | Done. `Cleap.Std.gn` and `Cleap.Std.gn_eq_num` are deleted. In Lean files `gn` now occurs only in the compatibility note, which names `KicsLean.num`. The old client's errors are below. | `Cleap/Std/Ground.lean` |
| S3, T3 | Done. A pairing command, `#logic_derive_claims` or a declaration that adds a constant using a name with competing providers is refused, with E13's message (the provider and every deriving module) and the constant that uses it. The command leaves nothing. A command that doesn't use the name still runs, and importing is never refused. Tested in both import orders, for a pairing and for a hand-written theorem. | `elabProviderGuard` (`Cleap/Meta/Provider.lean`), `Cleap/Tests/E14UseAB.lean`, `E14UseBA.lean` |

**The old client** (a scratch file importing `Cleap`, compiled after the deletion):

| Text | Lean's error |
| --- | --- |
| `Cleap.Std.gn 0` | Unknown identifier `Cleap.Std.gn` |
| `Cleap.Std.gn_eq_num` | Unknown identifier `Cleap.Std.gn_eq_num` |
| `open Cleap.Std (gn)` | Unknown constant `Cleap.Std.gn` |
| `gn 0` in a statement, after `open Cleap.Std` | Function expected at `gn`, but this term has type `?m.1` |

The last one is misleading: with Lean's default options, `gn` is read as an automatically bound variable. The compatibility note says so and gives the option that restores the plain error.

## 2. Findings

**F1. Other names derived twice.** A scan of the audit environment found two families: the five claims of `B7Base.b7q` in `B7Names` and `B7NamesOne`, and the lemma `E12NoProvBase.thr.toRef_rec` in `E12NoProvA` and `E12NoProvB`. The second is E12's test of what happens when no module provides a lemma (T1b), so it has an entry of its own. No other claim is derived twice.

**F2. `Cleap.Meta.Provider` is now a bridge module.** The guard is attached to the pairing commands' syntax, which `Cleap.Meta.PairGen` declares, and a generator module may not import that one. The alternative was a hook in the shared rollback wrapper (`Cleap/Meta/Atomic.lean`), which would cover every generator without naming commands but is near the root, which this step is not allowed to touch.

**F3. What the guard doesn't see.** A use that adds no constant (`#check`, `example`), and `run_meta` and `mutual` blocks, are left to `#provider_check` in the audit job and to coverage. In the present tree `add.toRef_rec` is used directly only by the `toRef_eq` lemmas that the guarded commands emit.

**F4. The rename rule.** The branch point is `main` at `632a8b3`. The branch was then merged with `6e77497` (I10), which changed only tooling (Lean files in `Audit/` and `scripts/`), and none of the changed files uses `gn`. The combined tree was built and checked. The integrator's refresh repeats the check for later landings.

**F5. A provider for B7's claims would need a change here.** S1 asks both that a third deriving module fail and that a client get the claims from one provider. No client wants them today, so no provider exists. If one is added, the provider check refuses it beside the two tests, because the exception covers names without a provider. The provider's step would have to say how the two combine.

**F6. Files outside the brief's list.** `Cleap/Bridge/E12Numeral.lean` lost its compatibility example and `Cleap/Bridge/E11Client.lean` a comment, both about the deleted names. The fixtures are in `Cleap/Tests/`, built through `CleapTests.lean`, and their run is in `scripts/checks.d/064-E14-derived-twice.sh`.

## 3. Proposals for Tim

None that needs a decision now. If a later near-root step touches `Cleap/Meta/Atomic.lean`, moving the guard there would cover new generator commands without listing them (F2).
