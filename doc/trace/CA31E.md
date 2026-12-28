# Step CA31E: CA30R's solves, given in parts (28 December)

Source: `doc/TASK-AGDA-CA31.md`, CA31E (PR 1259), and Tim's request of 28 December, 03:28 UTC. Starting commit `c0e7d49f9158c8249a417565d5e62a1fa2ca18a7`. Report `doc/reports/REPORT-CA31E.md`. New files only, under `agda/clients/CA31E/`, `agda/test/refused/CA31E/` and `agda/ca31e/`, with their lines in `agda/caf3/inventory/CA31E.tsv`. CA30R, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Resumable under arbitrary splits | `Resume.resume`, `add-all` | `two-parts`, `parts-don't-matter`, `same-total`, Agda; 15,591 clients with six divisions each |
| Keep the ledger, pending questions and best interval | `Client.waiting` | Its type; engine `s` in `run.py` |
| Checkpoints independent of credit boundaries | `next`, `onward`, `period` | `parts-don't-matter`; `ends-fail`, refused `EndsMatter` |
| Same observable state and unused credit | The whole `Account` | `parts-don't-matter`, `paid-and-left`; `same-as-run` against CA30R |
| Nested bounds | `narrower` at each checkpoint | `nested`, `never-falls`, `all-small` |
| No paid repeat | `unasked` | `paid-once`; `again-asked` |
| Early stopping at a known result | `done`; the evidence in `waiting` | `done-if-known`, `union-known` |
| Every solve against fixed checkpoints | `period` | Sections 5 and 6 of the report |
| A decrease from fresh runs, avoided | `a-b-a` | `fresh-falls`, `never-falls`; 64 families |
| A free question at zero credit | `go-if`, `opened` | `free-at-zero`, refused `FreeWaits` |
| Singles apart | `Opened.after-parts` | `singles-apart`; their own column in `recorded.txt` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA31E/{Resume,Splits,Right,Once,Controls}` | Verified core | None |
| `clients/CA31E/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca31e/Main` | Outside both, input and output | Its postulate for input and output |
| `test/refused/CA31E/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**A client that isn't done waits with a question that costs something.** So the theorem about parts needs no case for free questions. Rejected: a client that stops in front of any question, as CA30R's `spend` does. Two clients with the same knowledge would then differ by the free questions they had passed.

**The limits for the moment aren't kept.** Rejected: a checkpoint wherever a part ends. The result would depend on the parts (`ends-fail`).

**The test of a question is a parameter.** With CA30R's own one the client agrees with CA30R. With `unasked` nothing is paid twice, whatever the questions are. Rejected: a proof that CA30R's plan names no triple twice. The functions that make its list are local to it and can't be named from outside, and a later study may plan again between its solves.

**One general proof of what all clients keep** (`Keeps`), used for the ledger, the nested limits and the enclosure.

## Left open

A file format for a waiting client. How to choose the period from the times of a solve and a look.
