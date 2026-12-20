# Report: step I5 (the held pull requests E10 and I4a)

20 December 2026 · `doc/TASK-I5.md` · trace `doc/trace/I5.md`

## 1. Merges

| Merge | Recorded `main` | Head | CI run | Codex |
| --- | --- | --- | --- | --- |
| PR 241 (E10) | aea65ef | 186c555 | [50610836580](https://github.com/trbarbour/cleap/actions/runs/50610836580), green | no finding on 186c555 (asked again after the refresh, C8) |
| PR 245 (I4a) | 79419e6 (the merge of 241) | this PR's head | this PR's run | asked again after the refresh |

PR 241 took one CI run. PR 245's run and merge commit are recorded in its merge and in the integrator's notes.

## 2. Findings

**F1. What else on the combined tree used a moved name (T1, C1).** Refreshed on aea65ef and unfixed, PR 241 failed in `Cleap/Bridge/M1Tests.lean` with four errors "Unknown identifier `Cleap.Tests.AtomSurface.gn`" (lines 45, 102, 104, 244) and a follow-on `#guard_msgs` mismatch at line 391 (`sorryAx` among f2's axioms). After renaming the four to `Cleap.Std.gn`, a search of the combined tree for `Cleap.Tests.AtomSurface.gn`, `.val`, `Cleap.Tests.N` and `open Cleap.Tests (N)` found only documentation that names the old names as history, and the full build passed: no pin, generated statement or other module used a moved name. M1's number record and E10's readable record meet in `M1Tests` (`bounded.graph_iff` is generated and recorded, and `bounded.soundAtRead` is proved from it).

**F2. Generated imports make the inventory's classification load-bearing.** E10 listed its two negative fixtures (a rogue bridge instance, a statement that reaches a test constant) as examples. With a hand import list, `AuditAll` left them out by omission. Generated from the inventory, it would import them, and the owner scan and the public-constants audit would fail. They are now `fixtureModules`. This is the intended effect of I4a: what the audit loads is decided by one classification, not by what someone remembered to import.

**F3. Were the procedure's steps sufficient?** For 241, yes: the refresh found the fault by building, which is exactly step 3 of `CLAUDE.md` ("a clean Git merge alone does not establish that the combined Lean sources compile"). One step was missing and is now rule 7 of `doc/CHECKS.md` (C9): for a rename, search the consumers newer than the branch point before building, so the fix is known before the CI run, not discovered by it.

## 3. Design choices recorded

- **C7, the tool and its tree.** The brief allows a hash of the compiled inventory source or a rebuilding wrapper. The tool compares the compiled list of examples with the entry lines in the file, as sets. That is what a hash protects (the examples are the only hand-written part of the generated files) and it also accepts the unsorted or doubled lines a union leaves, which a hash of the source would reject before they could be normalised. `lake exe` rebuilds the program anyway, so the refusal fires only for a program run directly.
- **C6, union on little hand text.** The import lists live in modules written whole by the tool (`Cleap/Bridge/AuditAllImports.lean`, `Cleap/Bridge/E5Fixtures.lean`); `AuditAll.lean` itself merges normally. The examples file's only hand text is its entry lines.

## 4. A merge queue?

This run argues mildly for one. Both faults were invisible to a textual merge; the queue would have run CI on the combined tree without an integrator. With one integrator and the procedure, the cost was one CI run per PR and about 20 minutes of local building each. A queue would remove the manual recheck (step 4) but not the fixes. Tim's choice.
