# Step CA21H: going on at halted ends, in place (26 December)

Source: `doc/TASK-AGDA-CA21.md`, CA21H (PR 724). Report `doc/reports/REPORT-CA21H.md`. Starting commit `c48309a1e6ad5744a1ea54d5d133a3edde6903cf`. New files only, under `agda/clients/CA21H/`, `agda/test/refused/CA21H/` and `agda/ca21h/`, and `agda/caf3/inventory/CA21H.tsv`. It imports landed modules only: CA14C, CA18D, CA19B, CA20C and the shared core. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. Each halt has a residual tree and decisions, on arbitrary trees | `Refine.State`, `rich` | `Rows.kept`; `not-forgetful`, `Forgotten` refused |
| R2. Projection to CA20C's ends | `plain` | `projected` |
| R3. Resuming by g is a fresh run with f + g | `go-on`, `refine` | `resumed`, `refined-ends`, `refined-search` |
| R4. The rows of each old halted end are divided among its new ends | `Rows` | `divided-among`, `old-end`, `one-new-end`; `RowsMoved` refused |
| R5. Existing successes keep their order | `wins`, `Within` | `wins-stay`, `wins-order`; `not-behind-all`, `BehindAll` refused |
| R6. A halt before a success, a failed continuation, a split already decided | `Controls` | `halt-goes-on`, `failing-goes-on`, `again-goes-on` |
| R7. The open prefixes of an unpaid block and its one price, from CA19B directly | `Block.Price`, `Owes` | `block-price`, `unpaid-block`, `owing-less`, `owing-paid` |
| R8. The number of prefixes isn't the number of unpaid blocks | `in-one-block`, `one-over-two` | `not-same-number`; `OnePerBlock` refused |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA21H/{Refine,Rows,Block,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `test/refused/CA21H/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**The open choice is kept in parts, not as a tree (R1).** A tree could also be a result or a decided choice, and then it wouldn't be halted. With its parts, going on starts at the choice without asking about the key again.

**The partition is a correspondence for each row (R4).** An equation between tables would need one order for both sides, and CA20C shows that the orders differ. The correspondence also says that no row is lost or doubled.

**The price is a property of trees (R7).** A statement about blocks alone couldn't be repeated for what is left of a block, because that isn't a block with the same row. A tree with one price leaves trees with one price.

**CA20D isn't used.** It keeps one entry for a stopped block, and hadn't landed at this step's base. Its question is another one: it starts from plans, and this step from trees.
