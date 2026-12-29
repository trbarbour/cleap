# Step CA33T: many selected rows in one text (29 December)

Source: `doc/TASK-AGDA-CA33.md`, CA33T (PR 1378), and Tim's request of 29 December, 00:10 UTC. Starting commit `881f1fa227d1d0279b638cf28098b3662df3754a`, the first main with CA33H and CA33I that I used. Report `doc/reports/REPORT-CA33T.md`. New files only, under `agda/clients/CA33T/`, `agda/test/refused/CA33T/` and `agda/ca33t/`, with their lines in `agda/caf3/inventory/CA33T.tsv`. CA31H, CA31T, CA32H, CA32I, CA32T, CA33H, CA33I, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Many selected rows with bounded branch retention | `Many.write-rows`, with CA33H's `replacing-pages` | CA33H's limits; `selected-exact` |
| The common header | CA33I's `text-of-all`, unchanged | `as-before` |
| Eviction and chunk boundaries don't change decoded positions | `Right.same-text`, `by-numbers` | Agda; `same-for-all`; four random rules for each request in `run.py` |
| Nor the continuation | `Right.many-rows` | Agda; `come-back`; a new process in `run.py` |
| Clustered and scattered ranks | `run.py`, `loads` | `recorded.txt`, `times.txt` |
| Repeats and misses | `slots`; `many-rows` | `where-they-are`, `nothing-there`; refused `PositionIsNoPlace`, `MissTakesNoPlace` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA33T/{Many,Right,Controls}` | Verified core | None |
| `clients/CA33T/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca33t/Main` | Outside both, input and output | Its postulate for input and output |
| `test/refused/CA33T/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**The strongest statement first: the texts are equal.** Then nothing that is read from them can differ, and no proof about decoding speaks of rules or chunks. Rejected: a proof for each rule that its places decode rightly.

**The places are a second result, not a part of the text.** The format stays CA33I's, with its proofs and its reader. Rejected: a mark for a miss in the text, which needs a new version.

**A repeat is written again,** as in CA33I. Rejected for now: one spot for equal numbers, with a search for each number among the earlier ones.

**Opening is a parameter in two steps of the proof.** With CA33I's `opened` in them Agda unfolds it and runs out of memory. CA32T found the same with `restore`.

## Left open

One spot for repeats, and a format whose places can be written before their number is known.
