# Step CA27A: where the shorter key list loses a known "cut", for every budget (27 December)

Source: `doc/TASK-AGDA-CA27.md`, CA27A (PR 1016). Starting commit `d4b040b4e08da41f331411834f5893cb8300a5ec`. Report `doc/reports/REPORT-CA27A.md`. New files only, under `agda/clients/CA27A/`, `agda/test/refused/CA27A/` and `agda/ca27a/`, with their lines in `agda/caf3/inventory/CA27A.tsv`. No earlier study, shared module, generator, `check.sh`, CI or pin is changed.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Prove or delimit the family at every budget from 2 on, with fuel one | `Right.critical`; delimited by `shorter`, `longer`, `only-there` | Agda, for variable lengths and budgets |
| The order of the residual constraints and the inspections at the first differing prune | `Right.where-they-part`, from `Walk.debt₃-is` and `last-ends-there` | Agda |
| The two quick verdicts | `critical`, for every evidence | Agda; `run.py` |
| The common settled outcome | `settled` | Agda; `run.py` |
| Test k = 2 and its neighbours in length and budget | `Controls.length-one` to `budget-three` | Agda, by `refl` |
| Why k = 1 is separate | `Controls.no-choice`, `every-length`, `read-twice` | Agda |
| No induction left open behind finite examples | `Steps.pass`, `looks-all`, `refute` for any budget; `Family` for any length | Agda |
| A smallest negative control and a passing neighbour | `OneShorter`, `KnownAnyway`, each with an `accepted` | Refused as expected |
| An independent model | CA18B's account, a second walk, and the theorem as a third opinion | `run.py`, `recorded.txt` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA27A/{Steps,Family,Walk,Right,Controls}` | Verified core | None |
| `clients/CA27A/Program` | Executable support | `Char`, `String` for requests |
| `ca27a/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA27A/*` | Refused | None |

## Decisions, and what was rejected

**No induction over the budget.** The k-th member isn't built from the one before. The proof is a direct walk of four checks, and the inductions are inside one check and over the choices of `x`.

**One walk for both lists.** The lists differ only in their first key, and only the last check depends on it. Two walks would have repeated three checks.

**The stores are described and not computed.** With variable keys a store doesn't reduce. It is enough that it has the one way that pays nothing, and that it knows y₀ = 0.

**All lengths, and not the family alone.** What is unread before the last check decides everything, and it is a function of the length and the budget. The brief's family is where it is k - 1.

## Left open

A formula for other targets, values and fuels, where the account also finds losses. The number of nodes and constraints as a theorem.
