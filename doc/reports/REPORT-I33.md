# Report: step I33 (a check for test fixtures that no build compiles)

25 December 2026 · Claude for Timothy Barbour · Brief: "I33" in `doc/TASK-LEAN-AFTER-526.md` · Prototype and tests `scripts/i33/` · Trace `doc/trace/I33.md` · Base: main `79a39802`, which holds I30 (PR 545) · Lean 4.36.0

**Adopted on 25 December 2026** by Tim's decision, in a change of its own: `lake exe inventory` runs the rule (`doc/CHECKS.md`, CI1). What follows is the study as it was made.

A prototype, tried on a disposable copy. No CI job, production check, list or exclusion is changed. Adopting it is Tim's decision.

## 1. Answer

**One small rule in `lake exe inventory` closes the gap that I30 found, with no false alarm in the repository's history.** A *fixture* is a test module that `Audit/Inventory.lean` lists as such. If nothing imports it, no build compiles it and its checks never run, and today nothing says so. The rule reports it.

> Each entry of `fixtureModules` is reached by imports from `CleapTests`, `AuditFixtures` or a module of `Cleap.Bridge`, or is listed apart with a reason.

- **It is 7 lines of Lean and two exceptions** (section 3), on functions that the inventory already has. It reads the import graph that the inventory has read anyway.
- **Its view of the imports agrees with Lean** in all 13 planted cases: it was compared with what a build from an empty build directory really compiles. The rule itself is right in 10 of them. The other three are the false alarms and the blind spot below, and were expected.
- **It can raise a false alarm in two situations. Neither exists today**: a fixture that is the root of a new library of its own, and one that only a script has Lean compile. One line in the inventory settles either.
- **It has one blind spot**: if `CleapTests` itself were dropped from the default targets, the rule would stay silent. CI's `lake exe coverage` stops that already ("CleapTests has no .olean: it is in no build target").

**Recommended:** adopt the rule as it stands in `scripts/i33/rule.patch`, as a small task of its own. It isn't urgent: no fixture has ever been forgotten.

## 2. The fixtures today

31 modules are listed as fixtures.

| Compiled by | Fixtures | Which |
| --- | ---: | --- |
| `lake build`, at each change | 24 | all under `Cleap.Tests`; `CleapTests.lean` imports 20 itself and reaches the other 4 through them |
| `lake build AuditFixtures`, at each change, in the self-test `scripts/checks.d/020-audit-fixtures.sh` | 5 | `AuditFixtures` and its modules `AxiomFree`, `Bad`, `Classical`, `Recovered` |
| nothing | 2 | `AuditFixtures.ClassicalComments`, `AuditFixtures.ClassicalText` |

**Seven aren't built by the default targets, and all seven are so on purpose:**

| Fixture | Why it stays outside `lake build` |
| --- | --- |
| `AuditFixtures`, `.AxiomFree`, `.Bad`, `.Classical`, `.Recovered` | They break the audit's rules, so that the self-test can see the audit report them. In the default build they would be in reach of the real audit. They are compiled all the same, so they need no exception, only `AuditFixtures` as a starting point |
| `.ClassicalText` | `scripts/checks.d/010-text-rules.sh` reads it as text, and expects `check-classical.sh` to refuse it |
| `.ClassicalComments` | The same script reads it as text, and expects it to pass |

So the list of real exceptions has two entries.

## 3. The rule

`scripts/i33/rule.patch` changes three files of the inventory (its list, its program and its compile-time tests):

```lean
def fixtureHead (m : Name) : Bool := m == `CleapTests || m == `AuditFixtures || (`Cleap.Bridge).isPrefixOf m

def forgottenFixtures (tree : List (Name × List Name)) (head : Name → Bool) (fixtures uncompiled : List Entry) : List String :=
  let built (m : Name) := head m || (importersOf tree (NameSet.empty.insert m)).any head
  (fixtures.filter fun (m, _) => !uncompiled.any (·.1 == m) && !built m).map … ++
  (uncompiled.filter fun (m, r) => r.isEmpty || built m || !fixtures.any (·.1 == m)).map …
```

The second half keeps the exceptions honest. An entry without a reason, for a module that is no fixture, or for one that is compiled after all, is itself reported. The function takes the graph and the lists as arguments, so three `#guard`s test it on a made-up graph while the inventory is compiled.

**Is a smaller rule enough?** I compared five, each against what is really built: on the baseline, and on all 1,052 commits that main's landings and their branch heads give (3 can't be read, 691 have fixtures, 31 different ones in all).

| A fixture is fine if | Reported today | Wrongly | Wrongly in the history: fixtures, times | Wrongly among the planted cases |
| --- | ---: | ---: | ---: | --- |
| `CleapTests.lean` imports it itself | 11 | 9 | 9, 5,318 | indirect, through the bridge, own library |
| `CleapTests` reaches it | 7 | 5 | 5, 3,381 | through the bridge, own library |
| a default target of `lakefile.toml` reaches it | 7 | 5 | 5, 3,381 | none |
| `CleapTests` or `AuditFixtures` reaches it | 2 | 0 | 0 | through the bridge, own library |
| **one of these or a module of `Cleap.Bridge` does** | **2** | **0** | **0** | **own library** |

(The two that remain are the exceptions of section 2.) None of the five missed a fixture that nothing built.

- **By the history alone, the fourth is the smallest rule without a false alarm.** I recommend the fifth. It adds one clause, and the case that it covers already exists for ordinary tests: `Cleap/Tests/P19Fixtures.lean` is reached only from the bridge.
- **The third would follow `lakefile.toml` by itself**, but the inventory doesn't read that file. It would need a reader for it and five more exceptions, for modules that are compiled.

## 4. Planted cases

Each on the disposable copy, with the rule applied. The build directory is deleted and `lake build --wfail` makes everything again. The compiled modules are then compared, one by one, with the import graph as I30's census reads it. Last, the fixture gets a check that must fail (`#guard false`), and the build runs once more: it fails exactly if Lean elaborates the fixture.

| Planted | The rule | Elaborated by `lake build` | Modules compiled, against the census | Verdict on the rule | Seconds |
| --- | --- | --- | --- | --- | ---: |
| Disconnected: listed, imported by nothing | reports it | no | 920, the same | right | 138 |
| The import is there, inside a comment | reports it | no | 920, the same | right | 7 |
| `CleapTests.lean` imports it | nothing | yes | 921, the same | right | 6 |
| Indirect: a test that `CleapTests.lean` imports does | nothing | yes | 921, the same | right | 144 |
| Indirect: only a module of `Cleap.Bridge` does, which `CleapTests` doesn't reach | nothing | yes | 921, the same | right | 119 |
| Build-only root: a new default library has it as its root | reports it | yes | 921, the same | **false alarm** | 6 |
| The same library, but no default target | reports it | no | 920, the same | right | 5 |
| Script only: a self-test of CI has Lean elaborate the file | reports it | no | 920, the same | **false alarm**: a script elaborates it | 5 |
| Script only: a self-test of CI reads the file as text | reports it | no | 920, the same | right | 5 |
| The same, with its reason in `uncompiledFixtures` | nothing | no | 920, the same | right | 146 |
| In `uncompiledFixtures`, without a reason | reports it | no | 920, the same | right | 148 |
| In `uncompiledFixtures`, but imported now | reports it | yes | 921, the same | right: the entry is outdated | 150 |
| `CleapTests.lean` imports it, but `CleapTests` is no default target any more | nothing | no | 895, the same | **silent**, but `lake exe coverage` reports it | 6 |

- **The census and the build agree in every case**, module by module, and also at the baseline without a planted file: 920 of 920, from an empty cache (30 minutes).
- **A build, a script's reference and a check are three different things.** The script that has Lean compile the file notices the failing check. The one that searches its text doesn't, though both name the file. That is why the rule doesn't read scripts: from the outside the two look alike.
- **Being compiled isn't being a good test.** A fixture with no check in it passes this rule, and should.

## 5. False alarms and blind spots

| | When | What it takes |
| --- | --- | --- |
| False alarm | a fixture becomes the root of a new library (planted: "build-only root") | add the root to `fixtureHead`, in the change that adds the library |
| False alarm | a script alone has Lean compile the fixture | an entry in `uncompiledFixtures` that names the script |
| Blind spot | `CleapTests`, or the bridge, stops being a default target; or the self-test stops building `AuditFixtures` | the rule trusts these three. For `CleapTests`, `lake exe coverage` fails (planted). I didn't try the other two |
| Not covered | a test file on disk that no list names | the inventory already reports every Lean module of the project that it doesn't list. Files outside it are I30's subject, and the review rejects a broad rule for them |

The rule's cost can't be told from noise: `lake exe inventory` took 1.43 s with it and 1.39 s without (medians of nine). On the baseline with the rule and nothing planted it reports nothing.

## 6. Limits

- **The inventory's own tests refused two mistakes of mine while I tried it**: a wrong type in a `#guard`, and a planted exception out of order. Both are corrected. The failed attempts aren't in the table.
- **The rule is tested on Lean 4.36.0 and one baseline.** The history was read from commits, not built: for past commits "really built" means the census, which agreed with a real build each time that one was made.
- **After the first case, unchanged modules came from Lake's local cache**, as in CI. What was compared is which modules the build asks for. That Lean elaborates the planted fixture is shown apart, by the failing check.
- **"A fixture" is what the inventory says it is.** An entry in the wrong list isn't noticed here.

## 7. To repeat

| Command | What it does | Time |
| --- | --- | ---: |
| `scripts/i33/variants.py` | the five rules on the commit checked out | 1 s |
| `scripts/i33/variants.py --history` | the same over main's history | 2 to 6 min |
| `scripts/i33/test_i33.py` | the baseline's numbers, the planted cases on the import graph alone, the patch | 8 s |
| `scripts/i33/trial.py TREE` | section 4, on a disposable clone. It deletes that clone's build directory | 14 min, after one full build |
| `MYPYPATH=scripts:scripts/i30:scripts/i33 python3 -m mypy --strict scripts/i33/*.py` | no errors | |

The first three need Git and Python 3.13 only. `trial.py` needs Lean, `LAKE_ARTIFACT_CACHE=true` and `LAKE_CACHE_DIR`.
