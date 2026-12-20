# Report: step E12 (one numeral function; an existing declaration isn't recorded again)

20 December 2026 · brief: `doc/TASK-E12.md` · review: `doc/REVIEW-M2-R3-A3-U3-G8-P17-E11-I5-V18-CB2.md` §4 (E11.1–E11.3) · trace: `doc/trace/E12.md` · Fable's ruling: `/mnt/project-files/e12/fable-ruling.md` (summarised in §2 F1)

**Status: E12.1 to E12.3 done. F3 went through.** No generated theorem a user reads changed its statement: `Cleap.Std.gn` stays the spelling statements use, now a synonym of `KicsLean.num` (criterion 1). No existing per-module pin changed; the only new pins are the new E12 test modules' (criterion 2). The exception and allowance lists are empty (criterion 3). `lake build --wfail`, `lake test`, `lake exe inventory`, `lake exe coverage` and the CI scripts pass locally on the branch point `1b2c55a`.

## 1. Decisions and tests

| Item | Status | Evidence |
| --- | --- | --- |
| F1 | Done. `recordGenerated` and `recordGeneratedProofs` record a name only if its home doesn't list it already: the declaring module's own entries when that module is imported, else this module's entries. Otherwise they write a use record, `(kind, name)`, in `generatedUseExt`. A name an imported module declared without recording it is still recorded (the audit keeps covering it). Coverage is unchanged and still detects two profiles for one name. | `Cleap/Meta/Ext.lean` |
| F2 | Done by the shared wrapper: a rollback restores the environment value, so a consumer's declarations and records go; a provider's record is an imported module's entry and can't. | T3 |
| F3 | Done. `abbrev gn : Nat → GTerm := KicsLean.num`. Its equations hold by `rfl` (`gn_zero`, `gn_succ`, `gn_eq_num`), `simp only [gn]` unfolds it to `num`. `E11Client.num_eq_gn` is now `rfl`. | `Cleap/Std/Ground.lean`, `Cleap/Bridge/E12Numeral.lean` |
| F4 | Done, each on its own (T4). | below |
| F5 | Done. Documented in `README.md`; a selective open of a logic definition is refused with a message saying what to write. No ordinary constant added; no alias. | `elabOpenLogicHint` (`Cleap/Meta/Surface.lean`) |
| T1 | Done with a common provider, both orders: one record of `Cleap.Std.add.toRef_rec`, at `Cleap.Bridge.PairGenReg`. | `E12UseA`, `E12UseB`, `E12DiamondAB`, `E12DiamondBA` |
| T1b | Added on Fable's ruling: no common provider, both orders. Two declarations, two records; the module Lean reports is one of the two declarers (not pinned which); a joint importer's pairing neither declares nor records the lemma. | `E12NoProvA`, `E12NoProvB`, `E12NoProvAB`, `E12NoProvBA` |
| T2 | Done: recording the lemma again by hand writes a use record; asking the generator for it again (`recToRef`) adds no declaration and no record. | `E12UseA` |
| T3 | Done: `#e8_rollback` on a third consumer after its reuse: nothing left, provider's record in place, retry adds its 3 declarations. | `E12DiamondAB`, `E12DiamondBA` |
| T4 | Reduction: `rfl` through three successors, `decide` on `gn 4 ≠ gn 5` and `gn 6 = num 6`, `rfl` at a variable successor, all passing before (checked on the base build) and after. Names: every pinned generated statement that names `Cleap.Std.gn` (`M1Tests`, `M2Tests`, `G2Query`, `G3Query`, `U1Tests`, `V7Tests`) is unchanged, and `#check` prints `gn`, not `num`. Time (seconds, `lake env lean`, warm, three runs each), before → after: `G2Query` 5.5–6.7 → 5.4–6.6; `G3Query` 5.1–5.4 → 5.1–5.9; `LetFuelCall` 2.8–2.9 → 2.7–3.1 (five runs; a first series read 3.2–3.8 under load); `E11Client` 1.3–1.4 → 1.4–1.5. No difference beyond noise. | `E12Numeral` |
| T5 | Done: `open Cleap.Std (add)`, alone and before a logic body with `in`: the message names `Cleap.Std.add` and `open Cleap.Std`. `open Cleap.Std (gn N)` works; `open Cleap.Std (noSuchName)` keeps Lean's message. | `E12OpenAdd` |
| T6 | Done: no consumer newer than the branch point (§2 F4). | — |

## 2. Findings

**F1. REPORT-E11 F4 misread its three records** (Fable consulted; no escalation). The three records of `Cleap.Std.add.toRef_rec` were three *declarations*: `PairGenReg`, `V5Emission` and `E11Client` each import no module that has the lemma, so each pairing generates it under the library's namespace, and Lean 4.25 accepts the identical theorems when a module imports two of them (`subsumesInfo`), reporting the first importer as the declaring module. No generator in the tree re-records an imported name: `recToRef` and the other on-demand emitters return early when the name exists. So F1's guard changes no existing record, and no pin moved; it fixes the rule for the future and makes it checkable (T2). Fable's ruling: accept for E12, report two consequences. *Attribution follows import order*: with no common provider, which module's pin carries the lemma depends on the audit root's import order, a residual coupling of the kind I2 removes. *Agreement depends on the generator*: the declarations coexist only while `recToRef` emits identical types; a generator change between separately built modules becomes an "already contains" import failure at the first joint importer.

**F2. Use records are read by the registration check's report only**, as "reused, recorded at its home". Since no generator re-records an imported name (F1), the only use records in the tree are T2's. No audit or coverage count reads them.

**F3. The open hint is an elaborator on Lean's `open` syntax** (choice recorded). It takes only the failing case (an `open Ns (x …)` where some `x` names no constant and is a logic definition's public name) and falls through otherwise, like `elabLogicDef` for declarations. It lives in `Cleap/Meta/Surface.lean`, beside the `@[logic]` elaborator, which the brief's edit list doesn't name; a new module would have needed an inventory entry and an import in the same place. It declares nothing; its registration fixture (`recorded 0`) is in `Cleap/Bridge/E5Registration.lean`. It owes no rollback test: it emits nothing.

**F4. Consumers of the renamed function** (T6). Nothing was renamed: `gn` keeps its name and `num` its home, so consumers needn't change. The branch point is `main` at `1b2c55a` (PR 260); `main` then gained PR 258 (CI cache, no Lean source). 97 Lean files name `gn` or `num`; the full build on the branch point builds all of them.

## 3. Proposals for Tim (`doc/DESIGN.md` not edited)

1. **One provider for a library function's derived lemmas** (F1, Fable's recommendation for the next design review): the owner of `Cleap.Std.add` pre-generates `add.toRef_rec` in a bridge module that pairing clients import, so the declaring module is unique and attribution no longer follows import order. Then a client-declared copy could be refused.
2. **Retire `gn` when statements may change**: it is now only a spelling; a step that may change statements could write `num` directly and drop the synonym.
