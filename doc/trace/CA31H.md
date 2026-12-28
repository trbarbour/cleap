# Step CA31H: many row numbers in chunks (28 December)

Source: `doc/TASK-AGDA-CA31.md`, CA31H (PR 1259), and Tim's request of 28 December, 03:28 UTC. Starting commit `c0e7d49f9158c8249a417565d5e62a1fa2ca18a7`. Report `doc/reports/REPORT-CA31H.md`. New files only, under `agda/clients/CA31H/`, `agda/test/refused/CA31H/` and `agda/ca31h/`, with their lines in `agda/caf3/inventory/CA31H.tsv`. CA27P, CA29G, CA30H, CA30T, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Chunks of positive length | `Chunks.Chunk`, `one-more-than` | the type; `chunks-within`, `chunks-join` |
| The original result for every split | `pages`, `chunked` | `chunked-exact`, `cuts-agree`, `in-chunks-exact`, Agda |
| Repeats across boundaries, a miss in the middle, empty input, cut search | `Controls` | `all-cuts`, `cut-search`, `nothing-there`; refused `RepeatDropped`, `MissIsEnd`; `run.py` |
| Time to the first reply, live data, repeated prefix work | the driver's clock; `measured`, `counted` in `run.py` | `times.txt`, `recorded.txt`; section 5 of the report |
| Streaming, and the whole output retained | pieces in `Program.program`; the argument `retain` of the driver | the column `replies` of `times.txt` |
| One by one, whole batch and chunk sizes on CA30T's outlier case | `loads` in `run.py` | the first table of section 5 |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA31H/{Chunks,Exact,Controls}` | Verified core | None |
| `clients/CA31H/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca31h/Main` | Outside both, input and output | Its postulate for input and output, with the clock |
| `test/refused/CA31H/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**A chunk is a number and a list.** So it can't be empty. Rejected: lists with a proof that each has a member, which every caller would have to carry.

**The theorem is about any batch** (`cut-anywhere`). It needs only that each question is answered on its own, and CA30H's `batch-exact` says that.

**`pages` is written as a recursion, not with `map`.** The two are equal, but in compiled code GHC keeps the halved blocks for all chunks with `map`. The version with `map` stays as `kept-pages`, so that the difference can be measured.

**The driver writes pieces.** With one string for the whole output, as in earlier studies, nothing could be said about the first reply.

## Left open

Keeping an index from chunk to chunk on purpose, with a bound: CA31T.
