# Step CA36D: disjoint regions settled on their own (30 December)

Source: `doc/TASK-AGDA-CA36.md`, CA36D (PR 1571), and Tim's request of 30 December, 19:38 UTC. Base `001d878051e87f7514eb0b44309bd2989dde4260`, which has CA35S. Report `doc/reports/REPORT-CA36D.md`. New files only, under `agda/clients/CA36D/`, `agda/test/refused/CA36D/` and `agda/ca36d/`, with their lines in `agda/caf3/inventory/CA36D.tsv`. CA30R, CA32D, CA34H, CA35D, CA35S, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Given a CA35S ledger, partition the blocks | `Regions.regions`; `Split.exactly-once`, `its-region` | `then-empty`, `in-the-end`; `run.py` works the regions out again from what was paid |
| Use proved empty cross pairs only; unknown pairs stay connected | `Split.separate`: any two members of two regions are apart by the ledger | `one-unknown`; refused `UnknownPair`; `run.py` |
| Component intervals add safely | `Right.regions-right`, for each sound ledger | `open-on-one-side`, `known-by-region`; refused `OneOpen`; `run.py` looks at each region's limits |
| Intersect the result with the client's interval | `Client.by-region`; `Resumed.never-wider`, `by-region-right` | `run.py`: the limits are exactly this intersection |
| Carry distinct occurrences | Regions are lists of members, not of blocks; `Split.exactly-once` | `run.py`, families with the same block twice |
| Carry split credit | `Resumed.in-any-parts`, `union-between` | `in-parts`; `run.py`, each cut credit also in parts |
| Twelve regions at 0, 8 and 12 probes, 92–96 at eight | `run.py`, `side_by_side_regions` | `recorded.txt`: 84–96, 92–96, 96 |
| A bridge with one unknown pair | `Controls.four` | `one-unknown`, `then-empty` |
| Extra reads and time, also with a single region | `run.py`, `counted` and `measured` | `recorded.txt`, `times.txt` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA36D/{Regions,Split,Right,Client,Resumed,Controls,Sides}` | Verified core | None |
| `clients/CA36D/Program` | Executable support | Char, String |
| `ca36d/Main.agda` | Outside both classes: input and output | IO |
| `test/refused/CA36D/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**The limits by region are only read from CA35S's state.** The client, its questions, its probes and its budget stay as they are, so split credit needs no new proof. Rejected: a client for each region. It would need a rule for how the credit is shared, and that isn't asked for.

**Each region gets a ledger of its own, and the limits that CA35S reads from a ledger.** Rejected: bounds of a new kind for a part of a ledger. Each would need its own proof of correctness.

**A pair is empty if CA34H's `apart` says so,** which is the test that CA35D's verdict uses already.

**The regions are read only if the client's limits don't meet, and their limits only if there are two or more.** One region with all blocks would tell what CA35S has told.

**`Grown` is a data type.** As a record the proofs were the same, but the compiled program worked each step out once for each field, and twelve regions didn't end. The counts showed it.

**The two families with eight blocks are in a module that nothing imports** (`Sides`).

## Left open

- Probes for each region. CA35S's probes stop as soon as four blocks are named, so one open region ends the questions about the others.
- Limits by region that are kept up to date with each solve. That is CA36S.
