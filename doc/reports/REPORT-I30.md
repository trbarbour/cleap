# Report: step I30 (tests on disk that no build reaches)

24 December 2026 · Claude for Timothy Barbour · Brief: "I30" in `doc/TASK-LEAN-PARALLEL-501.md` · Tools and tests `scripts/i30/` · Trace `doc/trace/I30.md` · Base: main `fc304421` (the brief's baseline) · Lean 4.36.0

## 1. Answer

**None today.** Of the 950 tracked Lean files at the baseline, 872 are compiled by `lake build` and so in CI. The other 78 stand apart on purpose, and each has a use that can be named. On main at `b2b5adfc`, six landings later, it is 880 of 959, and again nothing is forgotten.

**One way to forget a test is open.** A module listed as a *fixture* in `Audit/Inventory.lean` that `CleapTests.lean` doesn't import is never compiled, and no check says so. I planted one that must fail (`#guard false`). The build, the inventory, `lake test` and the coverage check all passed (section 4). For an ordinary test, an *example* in the inventory's words, the generated import list closes this gap.

**It has never happened.** In 493 landings on main and 475 branch heads there is no forgotten test. The census raised one false alarm.

I recommend closing the gap with one more rule in `lake exe inventory`, as a small task of its own if Tim wants it. Nothing here changes CI, an import, a list or an existing script.

## 2. What "reachable" means here

A **target** is a library or executable of `lakefile.toml`, or of a Lake package under `scripts/`. Its **heads** are its root modules, and every module that its globs match (`Cleap.Bridge.+`, `Cleap.Source.+`). A module is **reachable** from a target if it is a head or is imported, at any number of steps, by one. Imports are read with the repository's own parser of Lean headers, so an import in a comment is none.

Three questions are kept apart, because a yes to one isn't a yes to the next.

| Question | Means | How it is found | Checked against |
| --- | --- | --- | --- |
| Is it **built**? | something elaborates it | the import graph, then the text of CI's scripts | a full build |
| Do its checks **run**? | its `#guard`s, `#guard_msgs` and proofs are evaluated | they run when it is elaborated. A program that is built isn't run by that | the planted failures of section 4 |
| Is it **audited**? | `lake test` loads it; or the audit of generated code (`Cleap.Bridge.AuditAll`) imports it | the import graph and the inventory | a trace of the files that `lake test` opens (first half only) |

### The 950 files

| How it is elaborated | Files | Which |
| --- | ---: | --- |
| A default target reaches it: each change | 872 | 287 library modules, 555 examples (tests, clients, tools), 24 fixtures, 5 generated modules, and `CleapTests.lean` |
| Only a target that a CI script names: each change | 6 | five of `AuditFixtures`, `ExportCheck` |
| A Lake package under `scripts/`: by hand | 31 | the replay and conservativity studies |
| A script names the file | 27 | 11 at each change, 16 by hand. Two of the 11, `AuditFixtures/Classical*.lean`, are only read as text by a self-test |
| Only a document, or its own instructions, names it | 14 | measurement drivers of earlier steps |
| **Nothing** | **0** | |

`scripts/i30/census.py --all` gives the line for each file, with what reaches it.

A direct import is only one case. `CleapTests.lean` imports 107 of the 135 modules under `Cleap/Tests/`. Of the other 28, 26 are imported by a module that it does import. The last two, `I14Narrow` and `P19Fixtures`, aren't reached from `CleapTests.lean` at all. The bridge library reaches them. A search of `CleapTests.lean` for file names would have reported 28 forgotten tests, all wrongly.

Of the 872 built modules, `lake test` doesn't load 28: the experiments, the two compatibility modules, one benchmark and three of the audit's own programs. The benchmarks `bench` and `bench-y4` are compiled at each change and never run by CI. Six modules under `Cleap/Tests/` have no line that begins with a check. They hold definitions for other tests. That count is of words, and says nothing about how good a check is.

## 3. Against a real build

On a disposable copy at the baseline, from an empty build directory:

| | The graph says | Found | Difference |
| --- | ---: | ---: | --- |
| `lake build --wfail CleapTests` | 433 | 433 modules compiled (471 s) | none, either way |
| then `CleapBridge` | 843 | 843 (927 s more) | none |
| then `lake build --wfail` | 872 | 872 (58 s more) | none |
| `lake test` loads | 844 | 844 compiled modules opened | none |
| `lake exe coverage` loads | | all 872 opened | |

The last two lines come from tracing which files the two programs open (`scripts/i30/loads.py`).

**Not compared with a build:** the 31 files in packages of their own and the 41 that a script or document names. For these the census says who names them, and that is evidence of a use and no proof that it works. Its search is of text. For example, `scripts/nat-recursion/NatRecursion/Laws.lean` is loaded by a program at run time, and the census knows it only through the README.

## 4. Forgotten tests, against the repository's own checks

`scripts/i30/trial.py` plants a new module with `#guard false` in the disposable copy, runs the four commands, and compares with what is written down as expected. If the build fails, CI doesn't get to the others.

| Case | build | inventory | lake test | coverage | census | Seconds |
|---|---|---|---|---|---|---|
| In no list at all | passes | **fails**: inventory: H2: Cleap.Tests.I30New is in no category (add it to the inventory; an example: a file Audit/examples/Cleap.Tests.I30New.entry) | passes | passes | OMISSION | 129 |
| An example with its entry file; the generated lists not written again | passes | **fails**: inventory: I4a: ./Audit/InventoryExamples.lean is not what the inventory gives (a merge, or a hand edit): run `lake exe inventory --write` | passes | passes | OMISSION | 107 |
| The same, with the lists written: the audit's imports have it | **fails**: error: Cleap/Tests/I30New.lean:2:0: Expression | not run | not run | not run | none | 10 |
| An example listed as loaded on its own | passes | passes | passes | **fails**: coverage: H6: Cleap.Tests.I30New has no .olean: it is in no build target (or `lake build` was not run) | OMISSION | 127 |
| The same, with a compiled module left from before | passes | passes | passes | passes | OMISSION | 120 |
| **A fixture that `CleapTests.lean` doesn't import** | passes | passes | passes | passes | OMISSION | 213 |
| The same with the import | **fails**: error: Cleap/Tests/I30New.lean:2:0: Expression | not run | not run | not run | none | 3 |

So:

- **The build failing is the good outcome.** The test ran, and said no.
- **An example can't be forgotten** once `lake exe inventory --write` has run, as the rules ask. The generated `Cleap/Bridge/AuditAllImports.lean` imports it. If the author forgets to run it, the inventory says so.
- **An example listed as loaded on its own** isn't in that list, and only the coverage check notices, because the compiled module is missing. On a developer's machine a compiled module left from an earlier version hides this. CI restores build directories from a cache, so I don't rule it out there either; I didn't test CI's cache.
- **A fixture is noticed by nobody.** CI's other scripts for Lean pass too, with the failing test in place: the seven text and import checks, and each of the 28 self-tests in `scripts/checks.d/` (`trial.py TREE everything`). 24 fixtures are listed under `Cleap/Tests/` today, and `CleapTests.lean` reaches them all.

**A correction.** Section 5 of REPORT-I29 (PR 507) says that no tool notices a test module that `CleapTests.lean` doesn't import. That is true for fixtures only.

## 5. Tests of the census

`scripts/i30/test_census.py`: 14 tests on a disposable clone, all passing.

| The brief asks for | Test |
| --- | --- |
| A forgotten module | `test_forgotten`, `test_forgotten_example` |
| A transitive import | `test_transitive` |
| A commented-out import | `test_commented` |
| An isolated negative test | `test_isolated`, `test_text_lists` |
| A rename | `test_rename`: an old omission under a new name isn't reported as new |
| A stale artefact | `test_stale`: a leftover compiled module doesn't count as built |
| A new omission on top of an old one | `test_on_top`: files are compared and not counts, so one that goes doesn't hide one that comes |
| Baseline and introduced findings apart | `--against BASE`, in the last three and `test_command` |

`test_baseline` holds the facts of section 2, `test_unknown` the cases in which the census must refuse to answer. I broke the census in six ways to see whether the tests notice. Five were caught at once. The sixth, counting a text check's list as a build, got through, so `test_text_lists` was made stricter and now catches it.

## 6. Cost and false alarms

One run takes 1 to 1.5 s. It needs no build, no Lean and no network.

| Finding | Tried on | Raised | Wrong |
| --- | --- | ---: | ---: |
| OMISSION: a file of the project proper that no check of a change elaborates | 493 landings, 475 branch heads | 1 landing (2 files) | all |
| | the planted tests of sections 4 and 5 | each one left out | none |
| STRAY: a file under `scripts/` that nothing names | the baseline, first version of the rule | 9 files | all 9 |
| | the same, after I widened what counts as naming | 0 | |

The false OMISSION is #41: two files of `AuditFixtures/` that a self-test reads as text and isn't meant to compile. Three of main's first commits couldn't be read, because the project had no Lake package at its top yet.

STRAY was fitted to the nine cases it got wrong, so its zero is no evidence that it is good.

## 7. Recommendation

1. **Tim's decision: one more rule in `lake exe inventory`.** Every module in `fixtureModules` is reached from `CleapTests.lean`, from another default target or from `AuditFixtures`. The inventory already reads every import, runs at each change, and gives its reasons by name, so this is better than a second tool in CI. The examples do tell a real omission from work that stands apart on purpose: the fixtures that aren't meant to be compiled are two, and could be listed with their reason. It isn't urgent, as no landing has ever needed it. It wants a task of its own, because it changes a check.
2. **Until then**, run `scripts/i30/census.py --against origin/main` when a change adds a fixture, or in a review round. Its exit is 0 for nothing new, 1 for a finding, and 2 if it can't tell.
3. **Don't adopt STRAY.** Nothing under `scripts/` promises to be compiled, and the rule was wrong each time it spoke.

## 8. What this can't see

- It reads commits. A file that isn't committed isn't seen.
- The history is main's landings and the branch heads that were merged. Changes that were abandoned, and versions of a branch before its last, aren't in it.
- "A script names it" rests on text, one step away from CI's own scripts.
- Built means that Lean elaborates the file. Whether a test tests anything isn't asked.
- The history ran the census only. I built nothing but the baseline and the planted cases.

## 9. To repeat it

```
scripts/i30/census.py fc3044219                    # section 2; --all for each file, --json for programs
scripts/i30/census.py fc3044219 --built DIR        # section 3; DIR: .lake/build/lib/lean of a build
scripts/i30/loads.py TREE                          # section 3; a built checkout; needs strace
scripts/i30/trial.py TREE                          # section 4; changes TREE: a disposable, built clone only
scripts/i30/trial.py TREE everything               # section 4, CI's other scripts; about 20 minutes
scripts/i30/test_census.py                         # section 5
scripts/i30/history.py fc3044219                   # section 6; needs the whole history, 4 to 10 minutes
```
