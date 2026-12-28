# Step CA31F: what one block in another says of further pairs (28 December)

Source: `doc/TASK-AGDA-CA31.md`, CA31F (PR 1259), and Tim's request of 28 December, 03:28 UTC. Starting commit `c0e7d49f9158c8249a417565d5e62a1fa2ca18a7`. Report `doc/reports/REPORT-CA31F.md`. New files only, under `agda/clients/CA31F/`, `agda/test/refused/CA31F/` and `agda/ca31f/`, with their lines in `agda/caf3/inventory/CA31F.tsv`. CA30F, CA30R, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Containment and empty pairs across a ledger | `Sweep.lies-in`, `passed-on` | `lies-within`; `chain-follows`, `disjoint-follows` |
| Bounds passed on in the justified directions only | `raised`, `lowered`, `within-row` | `passed-on-right`; `way-fails`, refused `OtherWay` |
| Bounds for the triple | CA30R's `certain` | `triple-follows` |
| Each update keeps a valid ledger valid | `try`, `tries` | `any-tries`, `swept-right`, Agda; every cell in `run.py` |
| A bounded sweep that ends | `near`, `until-calm` | Structural recursion, Agda; `calm-closed` |
| Equal sizes without containment, a chain, a disjoint pair | `Controls` | `same-size`, `chain-follows`, `disjoint-follows`; `size-fails`, refused `SameSize` |
| Saved solves and propagation cost | `run.py` | Sections 5 and 6 of the report |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA31F/{Sweep,Right,Controls}` | Verified core | None |
| `clients/CA31F/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca31f/Main` | Outside both, input and output | Its postulate for input and output |
| `test/refused/CA31F/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**The proof is about any list of tries.** So another sweep needs no new proof. Rejected: a proof for one order.

**Containment is read off the ledger each time.** Rejected: a stored list of containments, a second record of the same fact that could disagree with the ledger.

**A try is tested first.** Most tries tell nothing, and the same test says whether a ledger is closed.

**No rule for triples.** CA30R's estimate from two pairs already gives the number.

## Left open

Whether the near sweep always leaves a closed ledger. An order of questions that asks first for likely containments. A ledger with cheaper rows and columns.
