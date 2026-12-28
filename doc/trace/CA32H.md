# Step CA32H: a few levels of the halved blocks, kept from chunk to chunk (28 December)

Source: `doc/TASK-AGDA-CA32.md`, CA32H (PR 1315), section 8 of `doc/reports/REPORT-CA31T.md`, and Tim's request of 28 December, 14:41 UTC. Starting commit `be9e3a710e05983cd126d2d6187236abf04083e6`. Report `doc/reports/REPORT-CA32H.md`. New files only, under `agda/clients/CA32H/`, `agda/test/refused/CA32H/` and `agda/ca32h/`, with their lines in `agda/caf3/inventory/CA32H.tsv`. CA27P, CA30H, CA31H, CA31T, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| At most `d` levels of the halved blocks between chunks | `Levels.Halves`, whose type has `d` | the type; refused `TooManyLevels` |
| Every output agrees with `with-one-index` | `with-top-levels`, `with-following-levels` | `top-levels-exact`, `following-levels-exact`, Agda |
| Retained structural nodes bounded, apart from index, payload and output | `Size.halvings`, `passed`, `entries` | `kept-halvings`, `kept-passed`, `kept-entries`; `limits-reached` |
| Depth zero and an oversized depth | `d` may be any number | `all-cuts` with 0, 1, 2 and 5 levels for two keys; `run.py` with 0, 1, 2 and 9 |
| Alternating distant ranks | A step keeps both halves | `in-turn`; refused `OneWay`; the third load of `run.py` |
| 0, 1, 2 and 4 levels on 512 blocks, clustered and scattered | `run.py` | `recorded.txt`, `times.txt` |
| Time to first reply, peak live data under streaming demand | `run.py measure`; `Main` prints each reply when it is ready | `times.txt`, `raw.csv` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA32H/{Levels,Pages,Size,Exact,Controls}` | Verified core | None |
| `clients/CA32H/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca32h/Main` | Outside both, input and output | Its postulate for input and output |
| `test/refused/CA32H/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**The limit is in the type.** So no tree with more levels can be made, by any function. Rejected: a number that is counted down when a tree is made, with a proof about each function.

**Two trees.** The first `d` levels are the plain reading of the brief. For 64 requested keys and rows close together they save little, since close rows part only at the last keys. So the second tree passes the levels where all numbers go the same way, and only a level with both halves counts.

**What a tree is made from is checked by one relation,** `Fits`: the tree has what these blocks give. Every way to make or change a tree keeps it, and only the reader needs it. Rejected: evidence in the tree, which the compiled program would carry.

**A list of blocks at each level with both halves, and at each end.** A first version had them at the ends only. When numbers left the known way, the blocks were halved again from the root, and more levels made that worse: 1.5 million labels with two levels, 0.18 million with one. Now 0.15 and 0.32.

**One number alone isn't followed.** The next ones would leave its way. For the same reason a chunk's tree is made for its numbers and those of the chunk before.

**Without a level to spare the tree ends where numbers part.** Rejected: to keep one of the two sides, as a first version did. The other side then paid the whole way for each chunk.

## Left open

To give up a way that no chunk has used for long.
