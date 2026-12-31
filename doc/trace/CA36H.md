# Step CA36H: CA35D's verdict carried through a probe (30 December)

Source: `doc/TASK-AGDA-CA36.md`, CA36H (PR 1571), and Tim's request of 30 December, 19:38 UTC. Starting commit `001d878051e87f7514eb0b44309bd2989dde4260`. Report `doc/reports/REPORT-CA36H.md`. New files only, under `agda/clients/CA36H/`, `agda/test/refused/CA36H/` and `agda/ca36h/`, with their lines in `agda/caf3/inventory/CA36H.tsv`. CA35D, CA35S, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Keep a count of missing entries | `Carried`, `owing` | `same-missing`: after a sweep these are the fresh test's missing entries, in its order |
| Enough evidence for four-subsets still unresolved | `never`, the groups in `adding` | `stands-still`, `look-stands`; refused `TooEarly` |
| The optional number of a fresh check, at every reachable CA35S state | `looked`, `Follow` | `same-count` for any sound ledger, `same-limits` and `same-client` for the client, `blocks-same-limits` for CA27F's blocks |
| Also when an empty pair discharges several obligations | Triples are listed only once all pairs have answers | `empty-pairs`; 3,827 families in `recorded.txt` |
| Early diagnostics may differ | | `earlier-reasons`; refused `PairsComeFirst` |
| One late zero | `triangle` | `not-yet`, `late-zero` |
| An unchanged ledger | | `unchanged`, `again-same`; 100 looks in `recorded.txt` |
| Twelve separate regions | CA35S's 36 blocks | `recorded.txt`, `times.txt` |
| A dense obstruction | 40 blocks with two images; one region that is too close | `recorded.txt`, `times.txt` |
| Compare reads, residency and time with rebuilding | `run.py`, letters `n f g s` | `recorded.txt`, `times.txt`, `raw.csv` |
| Slow closed proofs in a module that no other step imports | `Controls` | A changed number in a copy is refused |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA36H/{Carried,Right,Follow,FollowRight,Controls}` | Verified core | None |
| `clients/CA36H/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca36h/Main` | Outside both, input and output | Its postulate for input and output |
| `test/refused/CA36H/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**No triple is listed before all pairs have answers.** So an empty pair has nothing to take back. Rejected: listing all triples at once and removing them pair by pair. Each empty pair would go through the list, and all that was read of its triples would be lost.

**Two ways to look.** `glance` only watches the first open triple and the first open group of four. That settles whether there is a number. `sweep` reads all that is open, and then the count is exact. Rejected: only the sweep. For 12 blocks of which each two share something it reads more than a fresh test.

**What is carried is tied to the ledger by a relation (`Stands`)** that survives any solve. So a look needn't follow each solve, and nothing is told to the test when the ledger grows. Rejected: a test that is told each answer. A solve can also settle questions that weren't asked.

**The same number, not the same words.** The brief allows it, and CA35H shows that names can differ. After a sweep the missing entries agree too.

**The members are a list,** not the whole family. CA36S needs the same for one region.

**The limits of the client are compared in records.** Agda took 55 s to compare them unfolded, and 18 s so.

## Left open

One region at a time, and a region that splits (CA36S).
