# Step CA35S: the triple test inside the resumable client (30 December)

Source: `doc/TASK-AGDA-CA35.md`, CA35S (PR 1507), and Tim's request of 30 December, 04:17 UTC. Base `b14331a2854d7c8ded0464c6457255e5b68eb63a`, which has CA35D and CA35K. Report `doc/reports/REPORT-CA35S.md`. New files only, under `agda/clients/CA35S/`, `agda/test/refused/CA35S/` and `agda/ca35s/`, with their lines in `agda/caf3/inventory/CA35S.tsv`. CA33F, CA35D, CA35K, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Integrate the triple certificate with a resumable ledger | `Probes.Probing`, `Triples.look-for`, `Client.Closing` | `one-probe`, `client-is-enough`; `run.py`, all families of five blocks on three bits |
| Try known zeros first | `Triples.planned` reads the verdict first; `fours-next` passes a group with a triple that is known to be empty; pairs are asked before triples | `known-zero`, `not-known`; refused `KnownZero` |
| Explicitly budget further probes | `State.budget`; `Spent.from-budget`, `when-left` | `without-a-budget`, `after-probes`; refused `NoBudget`, `OneProbeTooFew` |
| No repeat payment | `Spent.paid-once`, `known-not-paid`; `Right.no-repeat`, `blocks-pay-once` | `run.py` looks at each question that is paid |
| Split-credit equivalence | `Spent.in-two`, `parts-don't-matter′`; `Right.any-parts` | `in-parts`, `to-the-solve`; `run.py`, each credit also in parts |
| Fallback to the original bounds | `Spent.without-budget`, `never-wider`; `Right.original`, `not-wider`, `around` | `without-a-budget`; `run.py` beside CA33F's client |
| Cases where the ordinary bounds finish sooner | `Spent.same-while-busy`: until then it is the client alone | `client-is-enough`; refused `LimitsFirst`; `run.py`, counts and times |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA35S/{Probes,Spent,Triples,Client,Right,Controls}` | Verified core | None |
| `clients/CA35S/Program` | Executable support | Char, String |
| `ca35s/Main.agda` | Outside both classes: input and output | IO |
| `test/refused/CA35S/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**The client goes first, and the test is read only when the client is done and its limits don't meet.** Rejected: the test first, or in turns. In CA35D's comparison the client mostly needs fewer solves.

**A driver of its own, for any client and any certificate.** Rejected: CA33R's certificate for CA31R's client, which can't tell a probe from the client's own solve and so has no budget for it. Rejected also: CA35K's queue, since here each question depends on the answers before it.

**The verdict of CA35D is the only judge.** What this step adds is only an order in which to ask. So a number needs no new proof, and `Told` can't be made without the verdict's own answer. Rejected: a second test that walks with the solves. It would need its own proof of correctness.

**CA33F's client gives the original bounds.** Rejected: CA34S's, which has a certificate of its own, so that nobody could tell who found the number.

**The verdict is read even if the budget is 0,** since reading costs no solve. A caller that wants the client's own limits has them in `best`.

**The answer to a probe is kept under all six orders,** as CA35K found necessary.

**The last theorem's statement is a record.** As a pair it took Agda 100 s to compare the same limits in two module instances, and as a record it takes less than one.

## Left open

- A verdict that is kept up to date with each solve. It is made again after each probe now.
- Which probes to choose if the budget is too small for all. The test gives a number only when all is known, so such probes mostly tell nothing.
