# Step CA32E: pairs proved to be apart, without a solve (28 December)

Source: `doc/TASK-AGDA-CA32.md`, CA32E (PR 1315), and Tim's request of 28 December, 14:41 UTC. Starting commit `be9e3a710e05983cd126d2d6187236abf04083e6`. Report `doc/reports/REPORT-CA32E.md`. New files only, under `agda/clients/CA32E/`, `agda/test/refused/CA32E/` and `agda/ca32e/`, with their lines in `agda/caf3/inventory/CA32E.tsv`. CA30R, CA31D, CA31P, CA31R, shared modules, the generator, `check.sh`, CI and the pin are unchanged. No other study of the round is used.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Conflicting visible coordinate values | `conflict`, `by-position` | `marks-fit`, `right`; `ends-apart` |
| A proved separating interval on aligned projections | `interval`, `separate`, `by-weight` | `right`; `touching`; `positions-enough` |
| Only established zeros reach the ledger | `Way` holds its proof; `Zeros.proved`, `with-zeros` | `zeros-empty`, `zeros-are-answers`, `never-paid` |
| Validity for both endpoints | CA31D's `Sound` for the opened ledger | `union-around`, `union-known`; 8,197 families |
| Permuted paths | The tests need no order | `other-order`; the path changed round in `run.py` |
| A hidden coordinate | Marks are read at the selected names only | `hidden`; refused `Hidden` |
| Intervals touching at a shared endpoint | `separate` is strict | `touching`, `all-taken`; refused `Touching` |
| Certificate construction, failures, solves needed for equality | Counts of GHC | `recorded.txt`; report, section 6 |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA32E/{Apart,Ready,Right,Controls}` | Verified core | None |
| `clients/CA32E/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca32e/Main` | Outside both, input and output | Its postulate for input and output |
| `test/refused/CA32E/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**The proof is part of the test.** `Way` is a record with the test and its proof. Rejected: a list of pairs that the caller claims to be apart, checked by the client. The client would have to trust the check, or run it again.

**What is read off a block is worked out once.** The test takes two such readings. Rejected: a test on two blocks. It would read each block's conditions 39 times for 40 blocks.

**Zeros go in before the first solve.** Rejected: a test at the time a question comes up. It would change CA31R's client, whose proofs hold for any starting ledger as they are.

**Both tests are kept, though one finds more.** The brief names both. `positions-enough` proves that intervals add nothing for these marks, and the report says so.

**CA31D's condition on a ledger is used** (`Sound`), since the upper limit needs a ledger without a triple that is too low. Pairs with the number 0 satisfy it because they are what a solve would answer.

## Left open

Marks from "equal" and "differs". Trying fewer pairs than all.
