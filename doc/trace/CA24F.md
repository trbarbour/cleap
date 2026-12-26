# Step CA24F: go to a page of payments directly (26 December)

Source: `doc/TASK-AGDA-CA24.md`, CA24F (PR 866), and Tim's request of 26 December, 14:48 UTC. Starting commit `01be3ec847ba15075c2f918e327ed5881e20bc81`. Report `doc/reports/REPORT-CA24F.md`. New files only, under `agda/clients/CA24F/`, `agda/test/refused/CA24F/` and `agda/ca24f/`, with their lines in `agda/caf3/inventory/CA24F.tsv`. Shared modules, earlier studies, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| From CA23M's paid start | `Jump.start`, with its equations; `Right.list-from-start` | Agda, for all inputs |
| The remaining length | `Jump.how-many`; `Right.how-many-right` | The same |
| The first pair at any offset, without the prefix | `Jump.pair-at`, `jump-from`; `Right.pair-right`, `dropped` | The same; counts in `recorded.txt` |
| Equality to drop and then take | `Right.jumped-right`, on CA23M's `page` | Agda |
| Status for empty pages | The same, an equality of replies; `Controls.empty-pages` | Agda; `refl` |
| Huge offsets, exactly last, one past, none, low fuel, zero length | `Controls.pages`, `empty-pages`, `low-fuel`, `far`; refused `PastTheEnd`, `FirstPage` | `refl`; Agda's error; compiled comparison |
| Calls at a fixed page length for growing offsets | `counted` in `run.py` | `recorded.txt` |
| Compared with ordinary slicing | Engine `s`, CA23M's `by-arithmetic` | `recorded.txt`, `raw.csv`, `memory.txt` |
| An independent model | `solved` in `run.py`, on CA20M's account | 43,789 requests |
| A negative control with a passing neighbour | `Controls.no-end-wrong`, `one-each-wrong`, `all-twos-wrong` | Agda |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA24F/{Jump,Right,Controls}` | Verified core | None |
| `clients/CA24F/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca24f/Main` | Outside both, input and output | Its postulate `each-line` |
| `test/refused/CA24F/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**The start is found again here,** as a pair instead of a list. `CA23M.Direct` returns the list behind it, and reading its first member would lose the case of too many ones.

**The page uses CA23M's `going` from its place on,** and no second list function. Its test for the ones ends the page, so the formula for the length isn't needed there.

**No proof about the number of tries.** Another package of this round has that task, and the packages don't import each other.

## Left open

The same jump for other guards whose answers lie on one line.
