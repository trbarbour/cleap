# Step CA34S: the certificate that needs no classes, inside CA33R's client (29 December)

Source: `doc/TASK-AGDA-CA34.md`, CA34S (PR 1439), and Tim's request of 29 December, 18:35 UTC. Starting commit `81f6c2a6d571fc130c07a547b13e870471102925`, which contains CA34H and CA34K. Report `doc/reports/REPORT-CA34S.md`. New files only, under `agda/clients/CA34S/`, `agda/test/refused/CA34S/` and `agda/ca34s/`, with their lines in `agda/caf3/inventory/CA34S.tsv`. CA33R, CA34H, CA34K, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The broader multiplicity test in a private CA33R certificate | `Certificate`, `Stopping` | `number-right-after`, `no-four-known`, `right-classes-enough` |
| Incremental stopping | `up-to-date`, `Waits` | `stops-then`, `no-more-solves`; `on-the-way`; refused `OneLess`; `run.py`: always the same as made again |
| Split-credit equivalence | CA31R's `add-all` | `any-parts`; `in-parts`; random parts in `run.py` |
| No repeat payment | CA34K's `with-certificate` | `no-repeat`, `no-repeat-from`, `blocks-pay-once` |
| An odd wheel | `wheel` of CA34H | `six-in-a-wheel`; the wheel of 40 blocks in `recorded.txt` |
| The plane example | CA33R's 14 + 13 + 13 planes | `without-classes`; `recorded.txt`, `times.txt` |
| An invalid certificate | `refused` | `refusal-right`, `all-four`, `two-alike`, `before-the-fifth`; refused `FourTogether`; `crossed` and the lines in `run.py` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA34S/{Certificate,Right,Controls}` | Verified core | None |
| `clients/CA34S/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca34s/Main` | Outside both, input and output | Its postulate for input and output |
| `test/refused/CA34S/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**First all pairs, then the triples of neighbours.** Which triples are needed depends on the answers to the pairs. Rejected: CA33R's fixed list, made from the first ledger. It would hold each triple whose pairs might share something, and for a wheel without any zeros at the start that is all 20 instead of 5.

**The triples are listed once, from the ledger at that time.** By then every pair has its number, so the list can't get shorter later.

**A survey after each member's pairs.** Rejected: only one survey at the end. That is right too, but a refusal would then always need all pairs. The oldest members come first, so a group of four is found when the newest of them has its pairs.

**The test at the end is made again for all members.** So the proof can use CA34H's `nothing-in-four` as it is. The surveys only refuse early. Rejected: to prove that they suffice, which would save the last look at the pairs (section 6 of the report).

**A refusal is justified by real tuples.** `refusal-right` says that any two of the four share something, not only that the ledger doesn't know better. For this the proof keeps the list of pairs that were seen. It isn't there when the program runs.

**`NoFour` speaks of blocks, not of the ledger.** So `no-four-known` can be used before anything is solved, and CA33R's right classes imply it (`right-classes-enough`).

**CA33R's `Certified` is used as it is.** It holds for any certificate, and so does CA34K's law. No line of the client was copied.

## Left open

That the certificate is the same as one made again after each solve is tested, not proved.
