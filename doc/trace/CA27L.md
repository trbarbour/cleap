# Step CA27L: insertions for equal coefficients (27 December)

Source: `doc/TASK-AGDA-CA27.md`, CA27L (PR 1016), and Tim's request of 27 December, 01:54 UTC. Starting commit `d4b040b4e08da41f331411834f5893cb8300a5ec`. Report `doc/reports/REPORT-CA27L.md`. New files only, under `agda/clients/CA27L/`, `agda/test/refused/CA27L/` and `agda/ca27l/`, with their lines in `agda/caf3/inventory/CA27L.tsv`. Shared modules, earlier studies, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A minimal state for repeated absolute-limit updates | `Insert.ask`, `asks`; `Right.update-right`, `all-updates` | Agda, for all inputs |
| Insertions in order | `Insert.Edit`, `missing`; `Right.ends-to-whole` | The same; 12,832 requests in `recorded.txt` |
| Reachable old slices, with t = 0, one end, two ends and no interior | `Right.occurs`, `occurs-none`, `occurs-ends`, `occurs-whole`, `never-any`; the cases of `Controls` | Agda; `refl` |
| Sufficiency | `Right.all-updates`, `count-enough` | Agda |
| States claimed necessary separated by a future request | `Right.needed` | Agda, for every memory |
| An append-only failure | `Controls.append-only`, `prepend-only`; refused `AppendOnly` | Agda; Agda's error |
| A checked insertion between old ends | `Controls.two-ends`, `two-ends-kept` | `refl` |
| Keeping a valid slice apart from validating supplied data | `Insert.recognise`; `Right.recognised`, `all-recognised`; `Controls.count-is-no-check`; refused `CountIsNoCheck` | Agda; Agda's error |
| An independent model | `answers`, `listing_fits` in `run.py` | `recorded.txt` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA27L/{Insert,Right,Controls}` | Verified core | None |
| `clients/CA27L/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca27l/Main` | Outside both, input and output | Its postulate `each-line` |
| `test/refused/CA27L/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**The state is the slice's name.** The number of rows is as good, and is the least one can keep, but grows. The old limit would do too, and tells more than is needed.

**An insertion is one block and a place.** Three separate lists for front, middle and back would need three cases at the client, and two of them are always empty.

**The least state is stated for any memory,** as in CA26K, and not as a count of states. So it needs no choice of how the memory is written.

## Left open

Two worths that are equal and above 1.
