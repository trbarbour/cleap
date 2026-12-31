# Step CA36L: one entry for each unordered triple (30 December)

Source: `doc/TASK-AGDA-CA36.md`, CA36L (PR 1571), and Tim's request of 30 December, 19:38 UTC. Base `001d878051e87f7514eb0b44309bd2989dde4260`, which has CA35K. Report `doc/reports/REPORT-CA36L.md`. New files only, under `agda/clients/CA36L/`, `agda/test/refused/CA36L/` and `agda/ca36l/`, with their lines in `agda/caf3/inventory/CA36L.tsv`. CA30R, CA33F, CA34K, CA34S, CA35K, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Every write is canonical | `Entries.answer-triple`, `in-order` | `six-orders`; `run.py` counts the entries after each run |
| Every read is canonical, bounds and payment lookups too | `Entries.read-out`, `seen`; `Client.One` reads nothing else | `Same.read-same`, `seen-is`; `Right.answer-same` |
| Equivalence to CA35K's six orders for new queue entries on a consistent ledger | `Same.one-entry`, `triple-seen`; `Right.queue-rule` says that the rule is CA35K's own function; `Imported.write-new` | `Right.same-run`, `same-payments`, `same-limits`, `same-returned`, for all turns; `run.py`: the same line for each request |
| How single-order entries from before are imported | `Import.import-ledger`; `Imported.import-right`, `never-refused` | `one-order-each`, `six-into-one`, `found-after-import` |
| Reject conflicting counts | `Import.enter-with`, `write`; `Imported.import-right`: refused only with two different counts for one triple | `two-counts`, `another-count`; refused `TwoCounts`, `OverwrittenCount` |
| Repeated images with different indices | An entry is found by names, not by what they show | `same-block`; `run.py`, families with the same block twice |
| Reordered requests | `Same.order-is-free` | `six-orders`, `written-again`; refused `SixEntries`; `run.py`, groups with their members in any order |
| The hidden-answer control | CA35K's `seven-rows` and `its-group` | `hidden-answer`, `found-after-import` |
| Lookup cost as well as stored entries | `run.py`, `counted` and `measured` | `recorded.txt`, `times.txt` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA36L/{Entries,Same,Import,Imported,Client,Follows,Right,Controls}` | Verified core | None |
| `clients/CA36L/Program` | Executable support | Char, String |
| `ca36l/Main.agda` | Outside both classes: input and output | IO |
| `test/refused/CA36L/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**The readers stay as they are, and get a ledger that is made for them while they read.** It is literally the ledger that six orders would give, cell by cell and in the same order. So each theorem about limits, certificates and payments holds without a new proof. Rejected: new limits that look for a triple under its canonical order. All of CA30R to CA35S reads cells, so all of it would need a second version.

**The equality is literal, and not only one of answers.** Without extensionality a weaker relation would have to be carried through every reader.

**Each entry has its members' numbers beside their names, with the proof that they are right.** Names are compared in unary. A first version compared names, and wrote out six entries for each before it looked at them. On 40 planes that made more than 1,000 million steps of comparing names. Now there are 155 million, and 59 million with CA35K's ledger. `expanded` still says what is read, and `read-same` proves that the quick way gives the same.

**The entries are in one list.** Rejected: a table by pairs of members. The readers' cells have the latest answer first, so entries from several places would need a time each and a merge, with the proof that this gives the old order. The memory that one entry saves is too small to pay for that.

**Import goes through the same function as a single answer from outside.** A repeated count is accepted and stored once, and another count names the triple and both numbers.

## Left open

- An index for the list, if a ledger with very many triples is ever wanted. The report says what the list costs.
