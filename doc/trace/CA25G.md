# Step CA25G: the pricing bound of CA24I (26 December)

Source: `doc/TASK-AGDA-CA25.md`, CA25G (PR 927), and Tim's request of 26 December, 19:22 UTC. Starting commit `a5558f9c4fc1f028983c2952829f9404ea8a0f84`. Report `doc/reports/REPORT-CA25G.md`. New files only, under `agda/clients/CA25G/`, `agda/test/refused/CA25G/` and `agda/ca25g/`, with their lines in `agda/caf3/inventory/CA25G.tsv`. Shared modules, earlier studies, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| An equivalent private session with stable identities for block occurrences | `Marked.Marked`, `open-marked` | Agda |
| Erasure for a linearly threaded schedule | `Once.erased`; `Right.same-replies` | Agda, for all inputs |
| At most one pricing per reached occurrence | `Once.parted`; `Right.priced-first`, `priced-once` | The same |
| Whether a repeated status touches the unpriced suffix: it doesn't | `Once.known-quiet`, `after-status`; `Right.status-once` | The same |
| Identical blocks at different positions | `Controls.same-blocks`; refused `SameBlock` | `refl`; Agda's error |
| Zero demand | `Controls.in-turns`, `same-blocks`; the empty page in `run.py` | `refl`; `recorded.txt` |
| Early cut | `Controls.early-cut`, `cut-then-paid` | `refl` |
| A fork from an old session | `Right.forked`; `Controls.fork`, `fork-not-once`; refused `TwoLines` | Agda; Agda's error |
| The accounting against compiled entries, under both field demand orders | `Client.along`; ways `n`, `j`, `a`, `b`, `f`, `k` in `run.py` | `recorded.txt`, exact numbers |
| An independent model | CA24I's `served`; `last`, `printed`, `entries` in `run.py` | 151,680 requests |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA25G/{Marked,Once,Right,Client,Controls}` | Verified core | None |
| `clients/CA25G/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca25g/Main` | Outside both, input and output | Its postulate `interact` |
| `test/refused/CA25G/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**Marks on blocks, and not a counter in the session.** A counter would give the number of prices. It couldn't say which block was priced, nor that equal blocks are two.

**The type of the marks is a parameter.** So the marked session can't depend on them, and erasure isn't only a statement about numbers.

**A test of a block is noted also if its route is against a decision.** Then there is no price, and the bound for tests covers it.

## Left open

A proof about the compiled program's work. That needs a semantics with sharing, which this study doesn't have.
