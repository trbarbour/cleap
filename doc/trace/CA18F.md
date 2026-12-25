# Step CA18F: pause while a compressed store is being reopened (25 December)

Source: `doc/TASK-AGDA-CA18.md`, CA18F (PR 626). Report `doc/reports/REPORT-CA18F.md`. Starting commit `e246aad5c507151036597e348246ab60e8d795b5`. New files only, under `agda/clients/CA18F/`, `agda/test/refused/CA18F/` and `agda/ca18f/`, and `agda/caf3/inventory/CA18F.tsv`. It imports landed modules only: CA11C, CA13B, CA14G, CA17A, CA17B, CA17D, their helpers and the shared core. Those, CA11J, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. CA17B's microsteps with CA17D's stores, privately | `Machine` | `step-alike`, `raise-alike`; the transitions are CA17D's `advance` |
| R2. Remaining entries, transferred ones and the current store are related | `Parts.Parted`, `at-pause` | `whole`, `ready∼`, `left-over`; `transferred` |
| R3. Equal labelled replies and status at equal microstep quotas | `Same.same-replies`, `Labels.same-labelled` | `both-kinds`; `unlabelled` |
| R4. The older service, with translated quotas | `Atomic.converted`, `stretched` | `same-chunks`, `ask-stretched`, `raised` |
| R5. The initial number of waiting choices is explicit | `stretched≤`, `raised` | `first-raise`; `NoInitialLength` refused |
| R6. Pauses before, within and just after the transfer | `interrupted` | `before`, `within`, `after` |
| R7. None and many, duplicate values, shared prefixes, two requests | `Controls` | `none`, `many`, `two`, `twice-within` |
| R8. Reversed order of transfer | `reversed` | `reversed-unseen`, `reversed-seen`; `OldestFirst` refused |
| R9. Why equal numbers can disagree | `old`, `new` | `same-number`, `translated`; `SameNumber` refused |
| R10. Which inner operations stay unbounded | Report, section 6 | `one-choice` for what a microstep doesn't touch |
| R11. Each side has its own store | `open-one` | `open-one-alike`; `stale-invents`, `StaleStore` refused |
| R12. No answer or end is said too early | `phase` | `complete`, `only-failures`; `EarlyRound` refused |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA18F/{Machine,Replies,Same,Parts,Atomic,Labels,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `test/refused/CA18F/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**A direct comparison at equal numbers (R3).** Going through both older searches would compare only what they show, and they are never `preparing`. The direct relation also speaks of the phase and of a pause within a transfer.

**One definition of the client for both searches (R3).** `Replies` takes the search as a parameter. Two copies could differ in the same way as the machines they should compare.

**Stores correspond if they agree on every key (R2).** Equality of a trie with a list isn't meaningful, and agreement on the keys met so far wouldn't survive the next choice.

**One microstep for both sides of a choice (R1).** A step for each side would need one more kind of state, with a half-transferred choice. It would halve the work of a microstep, but `put` stays unbounded either way (R10).

**The phase is CA17B's type (R3).** With a copy, equal phases could only be stated through a translation.

**The bound goes through CA17B's (R5).** The price of a transition doesn't look into a store, so it is equal for corresponding states, and the arithmetic isn't repeated.
