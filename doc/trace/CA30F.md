# Step CA30F: three blocks, without solving what follows from containment (27 December)

Source: `doc/TASK-AGDA-CA30.md`, CA30F (PR 1202), and Tim's request of 27 December, 20:04 UTC. Starting commit `087b1f369ed54d39dcb70968ec6951830119a4de`. Report `doc/reports/REPORT-CA30F.md`. New files only, under `agda/clients/CA30F/`, `agda/test/refused/CA30F/` and `agda/ca30f/`, with their lines in `agda/caf3/inventory/CA30F.tsv`. CA28P, CA29E, shared modules, the generator, `check.sh`, CI and the pin are unchanged. No other CA30 step is imported.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| CA29E's exact planner with containment from a known pair size | `Plan.nested`, `triple-known`, `last-known` | `Exact.nested-is`, Agda, for all blocks |
| The skipped triple equals the right remaining pair, in all six directions | `first-in-second` to `third-in-second` | Agda; `Controls.six-directions`; refused `WrongPair` |
| Strict containment, equality, empty, same size but incomparable | `six-directions`, `equal-images`, `empty-blocks`, `same-size` | `refl`, with the number of solves |
| Solve counts compared | `Plan.solves`; `counted` in `run.py` | 8,197 triples and 15 loads in `recorded.txt` |
| A case where discovering containment costs more than it saves | `Plan.triple-by-pairs`; engines `t` and `c` | `triple-by-pairs-is`, Agda; `recorded.txt`, `times.txt` |
| Smallest negative control with a passing neighbour | `size-fails` with `size-neighbour`; refused `SameSize` | `refl`; Agda's error |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA30F/{Plan,Exact,Controls}` | Verified core | None |
| `clients/CA30F/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca30f/Main` | Outside both, input and output | Its postulate for input and output |
| `test/refused/CA30F/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**"Known" as a value of its own.** Each number either follows from smaller ones or is solved. So the program, the count of solves and the theorems use the same rules.

**The last pair through the first block only.** The other ways would need another order of the solves, chosen from the first pair. That is more code for one pair, and the triple is saved in any case.

**No search for containment.** It is noticed where the pair is solved anyway. Section 6 of the report shows the cost of looking for it.

## Left open

More than three blocks. A block that shows all tuples, whose containment could be seen from its own number.
