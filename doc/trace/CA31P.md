# Step CA31P: the caller says which pairs to ask first (28 December)

Source: `doc/TASK-AGDA-CA31.md`, CA31P (PR 1259), and Tim's request of 28 December, 03:28 UTC. Starting commit `c0e7d49f9158c8249a417565d5e62a1fa2ca18a7`. Report `doc/reports/REPORT-CA31P.md`. New files only, under `agda/clients/CA31P/`, `agda/test/refused/CA31P/` and `agda/ca31p/`, with their lines in `agda/caf3/inventory/CA31P.tsv`. CA30R, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A caller-supplied order of promising pairs | `Hints`, `hinted`, `adjacent` | `good-hints`; the path in `recorded.txt` |
| Star, neighbours and a shuffled order at matched budgets | `run.py`, `asked_of` | Sections 1 and 6 of the report |
| The existing proof for arbitrary questions | CA30R's `round-good`, `after-any`, `spend-is` | `first-good`, `after-hints`, `union-around`, Agda |
| Hints never serve as counts | The type of `Hints`; `Solve.solved` | Refused `HintAsNumber`, `HintBelieved`; `trust-fails`; every cell in `run.py` |
| Duplicates and reversed pairs | `asked-first`, `open-question` | `again-free`; `again`; 12,488 such hints |
| Bad adjacency | The same run | `changed-order`; the changed path and the shuffled orders |
| A path in order, a permuted path, equal-size disjoint images | `path`, `changed`, `apart` in `run.py` | `good-hints`, `changed-order`, `nothing-shared` |
| Planning measured as well as solves | Engine `p`, and runs with 0 solves | Section 6 of the report |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA31P/{Hints,Right,Controls}` | Verified core | None |
| `clients/CA31P/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca31p/Main` | Outside both, input and output | Its postulate for input and output |
| `test/refused/CA31P/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**A hint is two names.** Rejected: a hint with a guessed number that orders the questions. It would need a proof that the number is used for nothing else.

**The hints take the place of the first round.** Rejected: the hints before CA30R's star, which would spend the next solves on a round that is blind here.

**Useless hints aren't an error.** They are free, so a caller needn't clean the list.

## Left open

How a caller finds a good order. A test that tells when the upper limit is already the number.
