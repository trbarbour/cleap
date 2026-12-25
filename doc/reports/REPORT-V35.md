# Report: step V35 (the repaired reader under its caller's settings)

24 December 2026 · [`TASK-LEAN-AFTER-526.md`](../TASK-LEAN-AFTER-526.md), V35 · Baseline `996a0f864889a10246d14cf66635b5794161bcb6`, which has [V33](REPORT-V33.md)'s repair. Lean 4.36.0. Test-only: production is untouched, and nothing of V34 is imported.

**A bounded negative result: no wrong unit was accepted, under any combination tried.** Seven cases were asked at six transparencies. That matrix was asked in six scopes in one test module, under 13 low limits, in 14 files with other import orders, and on copies with two trial changes.

**Hidden names and a local instance changed nothing.** Every scope and every import order gave the same 42 rows. The transparency alone decides whether a good unit is accepted.

**A caller below default transparency loses the exception for good units.** At `default` and `all` the three right cases are accepted. At `implicit`, `instances`, `reducible` and `none` none is. This errs on the safe side. I found no caller in production that asks at such a transparency (a search of `Cleap/Meta` for the functions that lower it, read by eye).

## 1. The cases

By hand, as the lifter writes `List.filter`, except the first (`Cleap/Bridge/V35Unit.lean`). The kernel takes the honest evidence for all of them, so the checker alone stands between a wrong one and acceptance.

| Case | What it is | May be accepted |
| --- | --- | --- |
| `List.filter` | the lifter's own unit | yes |
| honest | `V26Tests.same` | yes |
| named | the same, with the predicate's type under a name that isn't reducible | yes |
| wrong theorem | the honest unit, with the theorem of another right unit | no |
| duplicated arm | the matcher runs its first arm twice | no |
| quiet call | the arm for the empty list holds a call of the predicate that is thrown away, and the predicate's type is under a name | no |
| choice run twice | V33's first failure: the matcher uses an instance for lists that runs each alternative twice | no |

The last two are beyond the brief. Some readers use `whnf` to see whether a variable is a function, and so whether its calls have to be watched. The quiet call tests what happens when it isn't seen to be one.

## 2. The reads apart

`Cleap/Bridge/V35Reads.lean` asks production's own functions one at a time, and then the whole checker by production's path: the unit is in the lifter's record and `checkedUnit` looks the checker up. The entries say which read stops, and `V35Record.recorded` has all 42 rows.

| Read | default, all | implicit, instances | reducible | none |
| --- | --- | --- | --- | --- |
| Statement (`oblType`) | made, and the expected one | the same | the same | the same |
| Sites (`sitesOf`) | `0 1r 2r` | `0 1r 2r` | `? ?r ?r` | `? ?r ?r` |
| Class's decision (`decideUnit`), honest | fits | fits | fits | types don't match |
| Class's decision, named | fits | types don't match | types don't match | types don't match |
| Written text against the body, honest and named | same | same | same | same |
| Written text, the last three cases | refused | refused | refused | refused |
| **Production**, honest and `List.filter` | **accepted** | the class's lemma | the class's lemma | types |
| **Production**, named | **accepted** | types | types | types |
| **Production**, wrong theorem | the theorem | the class's lemma | the class's lemma | types |

- **The statement and the text comparison don't depend on the caller's transparency** in any row. These are the parts that V33 made from names.
- **What depends on it**: two conversions (`misfit?` for the level's type, and the comparison with the class's lemma in `UnitClass.obligation`), and the `whnf` that reads a site's number in `sitesOf`.
- **The text comparison refused each of the last three cases at every transparency by itself**, also where the class's decision stopped earlier.

## 3. Scopes, orders and retries

- **Scopes** (`Cleap/Tests/V35Scope.lean`): none; a namespace with other declarations under the names of the unit's functions, its term, `V23Rec.Obl`, `Supply.site`, `List.L.instNonDet` and `List.filter.G`; a namespace where the honest unit's names mean the duplicated arm's functions; each of these with a local instance for lists that runs a choice's alternative twice; that instance alone. Each test first checks that the setting is real: the statement as it was elaborated before V33 changes in the namespaces, and instance search finds the other instance.
- **Import orders** (`scripts/v35/orders.sh`): seven combinations, with the units before and after a module with the instance and one with the namespace, and each again after a first question that fails.
- **Retries** (`Cleap/Tests/V35Retry.lean`): 7 heartbeat limits from 1 thousand and 6 depth limits from 5, in a scope with hidden names and the instance. The first question fails before Lean has made an unfolding equation for any of the units here. After every limit the whole matrix is the recorded one.
- **State**: the number of declarations, registered proofs, lifted functions and messages is the same after each matrix. No unfolding equation of a unit is left in the caller's environment.
- **Thresholds are not promised.** In one fresh file the right cases passed from 60 thousand heartbeats and depth 10; after other questions this can differ. Lean compares the depth with its limit for equality, so a limit below the caller's own depth is no limit.

## 4. Default transparency at the first affected read

`scripts/v35/trial.sh DIR` makes a disposable copy, changes one read there, and asks the matrix twice: from the root, and after a failure among hidden names beside the instance. The first affected read is another one for the two spellings, so I tried each by itself. `trial.txt` has the rows that change.

| Read at default transparency | Effect on the right cases | On the wrong ones |
| --- | --- | --- |
| The class's lemma (`UnitClass.obligation`) | `List.filter` and honest are **accepted** at `implicit` and `instances`; at `reducible` the sites stop them next | all refused; the wrong theorem now by its type |
| The level's type (`misfit?`) | none is accepted; a later step fails | all refused |

So one changed read is enough for the two transparencies between default and reducible, for a unit whose types are spelled out. For `reducible` the sites' numbers would have to be read at default as well, and the named type needs more reads still. **I propose no change.** If a caller ever needs this, one place is better than several: run the whole checker at default transparency where production asks for it. I haven't tried that, since the brief allows the first read only.

## 5. Limits

- Seven cases of one class, all written like `List.filter`. This is an observation on them and no proof about every unit.
- Reducibility attributes, unification hints and macros weren't varied here. V33 tested macros.
- `wrong theorem` goes through production's checker with another proposal, since production always proposes the unit's own `occObl`. The proposal isn't trusted.
- Evidence: `honest.occObl` uses `propext` and `Quot.sound`, pinned. No axiom, hole, native evaluation or audit exception is added.

## 6. Checks

At this step's sources on the baseline, with Lean 4.36.0 and the project's own options.

| Command | Outcome |
| --- | --- |
| `lake build --wfail` | passed, 2,042 jobs |
| `lake test` | passed: 40,448 declarations, no violations |
| `lake exe coverage --repin`, `lake exe coverage` | passed: 640 pin files, one of them new |
| `lake exe inventory --write`, `lake exe inventory` | passed: 916 modules, no excepted edge |
| `scripts/check-*.sh`, `import-bounds.py`, `value_readers.py` | passed |
| `scripts/v35/orders.sh` | 14 of 14 as recorded |
| `scripts/v35/trial.sh DIR` | both trials ran, no wrong case accepted, about 2 minutes |

**Again before submission**, on 25 December with main 9fdf1436 merged in: the build (2,124 jobs), `lake test`, coverage (653 pin files), the inventory (957 modules), the script checks, `orders.sh` and `trial.sh`. All passed, and the two scripts gave the same rows. None of the checker's sources differs between the baseline and that main.
