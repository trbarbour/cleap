# Step CA30R: both limits for a union, with a fixed number of solves (27 December)

Source: `doc/TASK-AGDA-CA30.md`, CA30R (PR 1202), and Tim's request of 27 December, 20:04 UTC. Starting commit `d93c6bfb5d2c939839168a3c88a18a8cc1e33ed6`, a fresh one from main with CA30D (PR 1219) and CA30E (PR 1206). Report `doc/reports/REPORT-CA30R.md`. New files only, under `agda/clients/CA30R/`, `agda/test/refused/CA30R/` and `agda/ca30r/`, with their lines in `agda/caf3/inventory/CA30R.tsv`. CA29D, CA30D, CA30E, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A fixed solve allowance, for both limits | `Spend.spend`, `run`, `Blocks.bounded` | `spend-is`, `paid`, Agda; solves counted in `recorded.txt` |
| Safe upper estimates for unmeasured pairs on the lower side | `Ledger.fresh`, `with-each-high` | `fresh-right`, `sum-low-right`; `empty-fails`, refused `UnsolvedIsEmpty` |
| Only certified intersections for corrections | `certain`, `squeezed`, `edges-low` | `certain-right`, `squeeze`; `guess-fails`, `shared-fails`, refused `GuessedTriple` |
| Enclosure after every step | `limits-with`, `bounded` | `enclosed`, `after-any`, `run-good`, `union-around`, Agda |
| Interruption before the first pair | `begin`; `bounded 0` | The first limits in `hub`, `one-empty`, `triangle`, `bits`; every family in `run.py` |
| Compared against exhaustive small unions | `all-small`; `compared` in `run.py` | 2,197 triples in Agda; 5,197 families with every allowance |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA30R/{Ledger,Spend,Right,Controls}` | Verified core | None |
| `clients/CA30R/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca30r/Main` | Outside both, input and output | Its postulate for input and output |
| `test/refused/CA30R/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**Safety apart from the choice of questions.** The theorem is about ledgers. Rejected: a proof for one fixed order, which each better order would need again.

**One ledger for both limits.** A pair is solved once and serves both. CA30E and CA30D one after the other solve most pairs twice.

**The lower limit block by block.** Each block brings at least nothing. The sum of all blocks less all pairs, as in CA30D, can be far lower.

**Part of a triple from two pairs** (`squeeze`). It costs no solve, and for equal images it is the whole triple.

**The limits are compared between rounds, not after each question.** The comparison needs a new plan, which takes about as long as several solves.

## Left open

A better order of questions for blocks of equal size. A lower limit that never gets smaller with more solves.
