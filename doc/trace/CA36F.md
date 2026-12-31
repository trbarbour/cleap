# Step CA36F: fourth intersections in groups that share a triple (30 December)

Source: `doc/TASK-AGDA-CA36.md`, CA36F (PR 1571). Starting commit `001d878051e87f7514eb0b44309bd2989dde4260` (PR 1569). Report `doc/reports/REPORT-CA36F.md`. New files only, under `agda/clients/CA36F/`, `agda/test/refused/CA36F/` and `agda/ca36f/`, with their lines in `agda/caf3/inventory/CA36F.tsv`. CA35F and all shared files are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Explicit lists of four-index requests | `Batch.batch` takes the list and a plan | `Controls.in-order`; `recorded.txt` |
| Grouping by common triples | `by-prefix`, `by-frequency`, `without-single` | `Controls.frequency-finds-it`, `pair-stays`, `ways-tidy`; the sizes against the account's own groups |
| CA35F with one retained solution at a time | `solved-in`, `along`; `forced` and `ready` order the work | `times.txt`, live data |
| Output in original order including duplicates | `batch` answers the list itself | `Right.batch-right`; `Controls.in-order`; `Once` is refused |
| Solves, new conditions, allocations, live data against fresh joins | `run.py` | `recorded.txt`, `times.txt` |
| A fixed prefix against grouping by frequency | Both are plans | `times.txt`, the loads with the oldest and the newest three in common |
| Hidden names, a single request, disjoint requests | Loads of `run.py` | `recorded.txt`, `times.txt`; `Controls.alone`, `nothing-shared` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA36F/{Batch,Right,Controls}` | Verified core | None |
| `clients/CA36F/Program` | Executable support | `Char`, `String` for requests |
| `ca36f/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA36F/*` | Refused | None |

## Decisions, and what was rejected

**The plan is not trusted.** Each answer is kept under the four blocks that it was worked out for, and a request that has none gets a fresh join. So one theorem holds for every plan. The other way would be a proof that each grouping is a rearrangement of the requests. That is one proof per grouping, and it says nothing more about the replies.

**The answers are kept, not the solved triples.** An answer is a number. A solved triple is as long as a block has positions.

**Members are put in order for the key only.** Four blocks share the same tuples in each order (`tidy-fresh`), so a request and its rearrangement have one answer.

**Frequency is greedy.** Each request goes to the triple that most requests have. The best plan is a covering problem, and wasn't tried.

## Left open

CA36R uses this inside a larger bound with a budget.
