# Step CA28L: the least fuel for k solutions (27 December)

Source: `doc/TASK-AGDA-CA28.md`, CA28L (PR 1037), and Tim's request of 27 December, 03:46 UTC. Starting commit `21913562038502df851c7ddf21934cee070b20b7`, a later `main` than the brief's `6e98e1c3`. Report `doc/reports/REPORT-CA28L.md`. New files only, under `agda/clients/CA28L/`, `agda/test/refused/CA28L/` and `agda/ca28l/`, with their lines in `agda/caf3/inventory/CA28L.tsv`. Shared modules, earlier studies, the generator, `check.sh`, CI and the pin are unchanged. No other CA28 step is imported.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The least fuel for at least k solutions, without a walk | `Least.least`, from CA26S's five numbers | The counts in `recorded.txt`; `Work.least-cost` |
| End prices and an arithmetic progression between | `Least.cost`; `in-order`, `from-end`, `by-ends` | `Count.in-order-cut`, `from-end-cut`, `by-ends-cut` |
| Minimal, and impossible where it says so | `Right.least-right`, `least-under`, `impossible` | Agda, for all inputs |
| k = 0 | `least` gives 0 | `Controls.few` |
| Equal worths | `by-ends`; `Right`'s case for them | `Controls.even`, `one-end`, `second-in-order` |
| Reversed order | `from-end`; `Generated.turned-alike` | `Controls.falling`, `first-in-order` |
| Ties | The same fuel for each | `Controls.rising`, `tie` |
| Steps with a common divisor | CA25L's least step, unchanged | `Controls.divisor`; 4 and 6 in `recorded.txt` |
| Tests against the generated list | `Generated`, `For.exact`, `no-fuel`; the task `s` of `Program` | Agda; 9,500 searches in `recorded.txt` |
| Preparation charged separately | `run.py`'s task `o`; CA26S.Work's bound for it | `table.txt` |
| The last delivery is not the end | `Right.before-end`, `all-there`, `status-at` | `Controls.last-and-end`, `review`; refused `LastIsTheEnd` |
| Smallest negative control and its neighbour | `Controls.tight`; refused `OneLess` | `refl`; Agda's error |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA28L/{Least,Count,Right,Generated,Work,Controls}` | Verified core | None |
| `clients/CA28L/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca28l/Main` | Outside both, input and output | Its postulate `each-line` |
| `test/refused/CA28L/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**The price of a point, and not a formula for each slope.** The progression between the ends is the point's price anyway, and the ends then need no correction.

**`Count` knows nothing of coins.** It says which one is the k-th least of some numbers that never fall, never rise, or are level between two ends that aren't more.

**Halving the fuels with CA26S's count was rejected.** It is about five times slower here and needs a proof that the count never falls. It stays in `Program` as a comparison.

**The case is chosen by the worths,** and not by CA26S's slope. CA25L's theorems on the direction are about the worths.

## Left open

What a saved search still needs for k more answers. Three worths.
