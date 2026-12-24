# Step CA10A: a small certificate for answer occurrences (24 December)

Source: [`doc/TASK-CA10A.md`](../TASK-CA10A.md) (PR 453). Report [`doc/reports/REPORT-CA10A.md`](../reports/REPORT-CA10A.md). Base `e9da3fd6`. New files only: `agda/clients/CA10A/`, `agda/test/refused/CA10A/`, `agda/ca10a/`, the report and this page.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| 1. `Answers` with its four fields, apart from provider imports | `Answers` | `ca10a/closures.txt`, against a fresh graph |
| 1. Separate adapters for CA8 and the source evaluator | `FromSearch`, `FromSource.reference` | Agda |
| 1. Introduction from an injection, an exhausted bijection and any Translation | `Provider.introduce`, `introduce-lookup` | Used by every adapter |
| 1. Usable with no `this-run` | `FromSource.backwards` | Agda; the compiled route `b` |
| 2. `one-bag`, `part-of`, uniqueness of lookup for a fixed reader | `Answers`: the same names, `one-lookup`, `same-reader` | Agda |
| 2. `one-score` in a client | `Scores` | Agda |
| 2. Two budgets, and the reference, on both queries | `Examples` | Agda; routes `f`, `s`, `r` |
| 2. A compiled consumer; imports, generated dependencies, scheduler references | `Consumer`, `Served`, `ca10a/Main.agda` | `ca10a/run.sh`, `generated.txt`, `expected.txt` |
| 2. The minimum extraction | `run.sh`, on a copy | `extracted.txt` |
| 3. The empty cut | `Controls.empty-cut`, `unsteady-answers` | Agda; refused `FinishedEmpty`; route `e` |
| 3. The consistent swap; the failed equation at a named occurrence | `Controls.relabel`, `Twice.swapped`, `readers-differ` | Agda; route `x` |
| 3. The fixed reader rejects it | `Twice.fixed-reader` | Agda; refused `SwappedListing` |
| 3. A separate law, met by CA8, that excludes the swap | `Provider.Follows`, `FromSearch.certificate-follows`, `Controls.not-following` | Agda; refused `SwappedFollows` |
| No tree, fuel or scheduler on the consumer's record | The type of `Answers` | Refused `AskedForRun` |
| Progress kept apart | No field and no theorem about finishing | Refused `PlacedInCut` |

## Assumptions of the proofs

None beyond the core: `--safe`, `--cubical-compatible`, no postulates. The driver `ca10a/Main.agda` postulates input and output. Trusted: Agda 2.8.0.2 and its GHC backend, GHC, and the shell script that compares the answers. The core's mode can't reach the primitives of Agda issues 9031, 9032 and 8974, and nothing here is erased (6990).

## Decisions, and what was rejected

**The record is indexed by the outcome, and not by a list and a type of "finished".** The second form needs no extraction, since it doesn't mention `Outcome`. But a provider could then say what "finished" means, and the status that a client reads would no longer be the one that the evidence speaks of.

**The provider's derivations are any family `D`.** Asking for a tree would put the search's module into every provider.

**`one-bag` is stated by positions.** The relation on lists of CA9C follows in `Scores`. Its module imports trees, and `Answers` shouldn't.

**`Follows` isn't a field.** A client would have to know `D`, and the law depends on which translation is meant.

**The consumer runs its evidence.** One that only carried it would have shown nothing about the readers, and the swap would have been invisible in the output.

**The controls are proved for any certificate and then applied.** On the closed example Agda ran out of memory.

## Left open

Progress (CA10E). Moving `Query` away from the generated programs. A second scheduler as provider (CA10B).
