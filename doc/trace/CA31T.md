# Step CA31T: one index for chunks and for both readers (28 December)

Source: `doc/TASK-AGDA-CA31.md`, CA31T (PR 1259), and Tim's request of 28 December, 03:28 UTC. Starting commit `2856fe775754747092d1dd45cd5fca91e313e60b`, which has CA31H and CA31I. Report `doc/reports/REPORT-CA31T.md`. New files only, under `agda/clients/CA31T/`, `agda/test/refused/CA31T/` and `agda/ca31t/`, with their lines in `agda/caf3/inventory/CA31T.tsv`. CA20C, CA30H, CA30I, CA31H, CA31I, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A typed split index | `Index.Splits`, `Index.Index` | the type; refused `OtherDecisions`; `stale-fails` |
| Kept across chunks | `Readers.indexed-pages`, `with-one-index` | `indexed-exact`, `one-index-exact`, `one-index-successes`, Agda |
| A common plan for both readers | `walked`, `downwards`, `blocks-with`, `back-with` | `walked-right`, `downwards-right`, `blocks-right`, `back-right` |
| A common observation: the bridge first | `Readers.place-at`, `on-from`; `Bridge.Goes-on` | `from-row`, `from-reply`, Agda |
| The smallest incompatible case | `Controls` | `more-replies`, `orders`; refused `SameOrder` |
| Repeated construction against independent chunks | `counted` in `run.py` | `recorded.txt`; section 5 of the report |
| Peak live data against independent chunks | `measured` in `run.py` | `times.txt`; section 5 |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA31T/{Index,Readers,Exact,Bridge,Controls}` | Verified core | None |
| `clients/CA31T/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca31t/Main` | Outside both, input and output | Its postulate for input and output |
| `test/refused/CA31T/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**What is common is one result, not a list.** The brief allows an index only where both readers admit a common observation. Numbers and search order differ already for two keys. So the bridge goes from one reply to one state, and the state's own reading does the rest. Rejected: a bridge under a condition on the order of the keys, which CA25F has already.

**The index has the plan's shape.** A reader that stands at a part of the plan has the part of the index for it, by its type. Rejected: a table from routes to blocks, which needs a lookup and a proof that it doesn't fail.

**The evidence is one equation for the whole index,** as in CA30I's `Kept`. Rejected: evidence at each node, which the compiled program would carry.

**A block's draws are sorted into decided, first and again when the block is first visited.** These don't depend on the row. So the row's bits need no index of their own.

**The fuel is not in the index.** It is counted as the row is followed, so one index serves any fuel.

## Left open

Keeping a bounded part of the halved blocks from chunk to chunk (section 8 of the report).
