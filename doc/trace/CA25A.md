# Step CA25A: fewer keys for the solver, and the verdicts that are known (26 December)

Source: `doc/TASK-AGDA-CA25.md`, CA25A (PR 927). Starting commit `a5558f9c4fc1f028983c2952829f9404ea8a0f84`. Report `doc/reports/REPORT-CA25A.md`. New files only, under `agda/clients/CA25A/`, `agda/test/refused/CA25A/` and `agda/ca25a/`, with their lines in `agda/caf3/inventory/CA25A.tsv`. No earlier study, shared module, generator, `check.sh`, CI or pin is changed. Nothing of CA24P is used.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Landed CA19F against CA20F, sum's keys for solving, all draws as evidence | `Controls.known`, on the landed `ask-quick` of both | Agda, by `refl`; `run.py` |
| Each known old verdict is preserved, or a minimised counterexample | False: `loses-one` to `loses-four`. True under `Fair`: `Right.never-lost` | Refused `OtherFirstKey`, `SmallBudget`, `ShortIsSame` |
| Relate the partial solver states at each refutation | `Twins.Facts`, `Agree`, `Hint` | `Twins.twins-search-alike` |
| Do not assume the same skips | They are a result, under a condition | `where-they-part` shows that they differ without it |
| Repeated keys, unused draws, a carried draw, an exhausted budget | `repeated-keys`, `unused-draw`, `carried-draw`, `landed-draws`, `no-budget` | Agda; `run.py` |
| A negative case with no evidence | `without-evidence` | Agda |
| No CA24P dependency | | The imports |
| Beyond the brief: a list that loses nothing | `Use.safe-keys` | `Right.safe-same` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA25A/{Twins,Use,Right,Queries,Controls}` | Verified core | None |
| `clients/CA25A/Program` | Executable support | `Char`, `String` for requests |
| `ca25a/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA25A/*` | Refused | None |

## Decisions, and what was rejected

**The stores are compared by what they know, and not by an equality.** The two solvers number their unknowns differently. A renaming between them exists only for the keys that both have, and the longer list has more.

**The condition is on the lists and the budget**, and a user can compute it. "Both skip the same" would have been easier to use, and is what had to be shown.

**The repair keeps the solver and the hints.** A contradiction without a key would be cleaner, and would change CA18B's hints, which are shared.

**The counterexamples are generated queries.** An environment written by hand would have been smaller. It would have left open whether a source program has such numbers.

## Left open

A proof that draws of the form `upTo` never lose a verdict. A counterexample for every budget, as a theorem. The time of the repaired list.
