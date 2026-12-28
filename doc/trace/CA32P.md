# Step CA32P: one question about four blocks together (28 December)

Source: `doc/TASK-AGDA-CA32.md`, CA32P (PR 1315), and Tim's request of 28 December, 14:41 UTC. Starting commit `be9e3a710e05983cd126d2d6187236abf04083e6`. Report `doc/reports/REPORT-CA32P.md`. New files only, under `agda/clients/CA32P/`, `agda/test/refused/CA32P/` and `agda/ca32p/`, with their lines in `agda/caf3/inventory/CA32P.tsv`. CA28P, CA31D, CA31E, CA31R, shared modules, the generator, `check.sh`, CI and the pin are unchanged. No other study of the round is used.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A separately budgeted exact escape for four images | `Attempt.attempt`, with `left` and `spare` | `attempt-good`, `one-at-most` |
| One four-way intersection after the lower-order counts | `count six-pairs`, `count four-triples`, then `decide` | `known-right`, `ten-and-one`; `left-out`; refused `OneShort` |
| The natural-number identity without premature subtraction | `four`, an equation of sums | `all-numbers`, `union-exact`; `too-early` |
| On both parity examples, when this solves an open interval | `run` | `decides`, `completes`, `goes-on` |
| Unused credit is returned if already exact | `choose (meets k)`, and `some-zero` | `all-given-back`, `empty-triple`; `already-known`, `not-asked`; 360,000 requests |
| Compared with direct enumeration | `by-marks` in `Program` | `recorded.txt`, `times.txt` |
| The fourth count isn't inferred from equal ledgers | CA31R's `no-rule` | `no-inference`; refused `Inferred` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA32P/{Four,Escape,Right,Controls}` | Verified core | None |
| `clients/CA32P/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca32p/Main` | Outside both, input and output | Its postulate for input and output |
| `test/refused/CA32P/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**The numbers of the questions are carried along, and not read from the ledger at the end.** Each comes with the proof that it is the answer. Rejected: a proof that the ledger is complete, and then a reading of ten cells. It would need to say what a complete ledger is.

**A triple's number is the most that the ledger is sure of, over all six orders.** CA30R stores a solved triple for one order. Rejected: only the order asked for, which would pay a triple twice.

**The sum for three members is proved for any members.** CA28P has it for blocks. For four members it is needed for blocks and for their pairs with the fourth. Rejected: a sum over all subsets for any number of members, which the brief doesn't ask for and which would hide that the questions double.

**The way out completes the triples although some may not matter.** Rejected: to ask for the four with triples open. The sum is then wrong (`left-out`).

**The table in the comparison marks a tree.** CA29D's `by-table` compares each two rows, and would have made the table look worse than it is.

## Left open

More than four blocks. Bounds on the four, when the question isn't affordable.
