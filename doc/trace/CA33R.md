# Step CA33R: stop the client as soon as the number is certain (29 December)

Source: `doc/TASK-AGDA-CA33.md`, CA33R (PR 1378), and Tim's request of 29 December, 00:10 UTC. Base `f27d4f0abd5d8c968a43e2004cfffa5753be1a74`, a fresh main with CA33D (PR 1391) and CA33F (PR 1404). Report `doc/reports/REPORT-CA33R.md`. New files only, under `agda/clients/CA33R/`, `agda/test/refused/CA33R/` and `agda/ca33r/`, with their lines in `agda/caf3/inventory/CA33R.tsv`. Earlier studies, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Stop the resumable client on the sparse exactness certificate | `Stop.Certified`, `Certificate.Stopping` | `stops-then`, `no-more-solves`; `all-eight` |
| Keep nested bounds | CA31R's client with other limits | `ever-narrower`, `not-behind` |
| Keep split-credit equivalence | The certificate is part of the checkpoint | `any-parts`; `last-solve` |
| Compare cost on the cube | `run.py` | Report section 6 |
| And on a family with no valid partition | 40 lines in five directions, and CA31D's family | Report section 6, `no-classes` |
| No certification from a failed test | `refused` is final and has no number | `certificate-right`; refused `WrongClasses`, `NoClasses`, `OneLess` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA33R/{Stop,Certificate,Right,Controls}` | Verified core | None |
| `clients/CA33R/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca33r/Main` | Outside both, input and output | Its postulate for input and output |
| `test/refused/CA33R/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**The certificate is a value beside the ledger, brought up to date after each answer.** Rejected: CA33D's verdict as part of the limits. It is the shortest program, but reads three times as many cells on the planes.

**Sums are kept, and not only the place in the list.** So no lemma is needed that an answer stays an answer: what was passed was right when it was passed. Rejected: the place alone, and the verdict once in the end.

**The client's own questions come first, and the certificate's only after them.** So it is never behind CA33F's client. Rejected: the certificate's list first, which gets to the number without good limits on the way. That is CA33D's way at once.

**The stop is in the test whether a question is worth a solve.** With a number none is, so the client ends at that solve and not at the next look. CA31R's client is used unchanged.

**A new proof that it is never behind,** since CA32R's `Behind` asks for the same ledger and the same test on both sides.

## Left open

That no question is paid twice, as a theorem for this client. More than three classes. Finding the classes.
