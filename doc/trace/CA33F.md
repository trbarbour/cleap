# Step CA33F: drop triples that can no longer help (29 December)

Source: `doc/TASK-AGDA-CA33.md`, CA33F (PR 1378), and Tim's request of 29 December, 00:10 UTC. Starting commit `5a3df3da925f27308e7ec899c02aec2e32423e3e`. Report `doc/reports/REPORT-CA33F.md`. New files only, under `agda/clients/CA33F/`, `agda/test/refused/CA33F/` and `agda/ca33f/`, with their lines in `agda/caf3/inventory/CA33F.tsv`. CA31R, CA32D, CA32R, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| After each paid question or bounded group, remove candidates whose best possible discount is covered | `Tail.beyond`, `still-wanted`, the parameter `group` | `nothing-lost`, `kept-by`, `a-look`; `two-saved`; refused `WholeAnswers` |
| Preserve enclosure | `Dropping` | `union-around`, `union-known` |
| No duplicate payment | `Tail.worth` | `never-twice`, `never-paid` |
| Deterministic resumption across grant splits | The number and the place in the group are part of the checkpoint | `any-parts`, `ever-narrower` |
| Keep CA31R's initial order for the comparison | `one-then-tail` | `within-CA31R`; a full round gives CA32R's answers in 9,697 families |
| Checks after 1, 4 and a full round on the planes, the ring and `falls-behind` | `group` 0, 3 and 1,000,000 | `recorded.txt`; `six-blocks` |
| Ledger reads as well as solves | `run.py` | `recorded.txt`, columns "cells", "high", "low" and "found" |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA33F/{Tail,Plain,Right,Rest,Controls}` | Verified core | None |
| `clients/CA33F/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca33f/Main` | Outside both, input and output | Its postulate for input and output |
| `test/refused/CA33F/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**One number beside the ledger says what the choice still promises.** Rejected: to plan the tail again after each solve. That would need no new theorem, but it reads the ledger for all blocks each time, by estimate about a thousand million cells for the planes. Rejected as well: to add up the promise of the block from the ledger before each solve, about ten times the reads.

**The questions carry what they need:** what was certain, and whether they open a choice, look, or follow. So the client of CA31R is used as it is, for a larger ledger and larger questions, with its theorems about parts. Rejected: a new client with a queue for each block.

**The tail is made again until it is empty.** So a check that stops too early can't widen the end. Rejected: one tail only, which would lose the second choice for a block.

**The first triple of a choice has no answer yet.** This is looked up when the tail is made. Otherwise the number would belong to the block before.

**A theorem about ledgers at rest,** not about two clients. It holds whatever was paid, and in which order. Rejected: to prove that a client that is done is at rest. `one-each` walks along the plan with a helper that has no name outside CA31R, so nothing can be proved about its steps without changing that file. The comparison checks it instead.

**What is certain is read once for each pair of the choice.** CA32D reads it once for the promise and once for the questions.

## Left open

The same end for those that gain is false (`one-larger`). A bound for how much larger it can be isn't known. A tail that is needed as a whole, as on the planes, needs another idea: fewer blocks in the choice, or a certificate that nothing can be gained (CA33D).
