# Step CA34D: each number of the interval as four actual sets (29 December)

Source: `doc/TASK-AGDA-CA34.md`, CA34D (PR 1439), and Tim's request of 29 December, 18:35 UTC. Base `792233c37b65f754441c27bf58c994f6867b4e09`. Report `doc/reports/REPORT-CA34D.md`. New files only, under `agda/clients/CA34D/`, `agda/test/refused/CA34D/` and `agda/ca34d/`, with their lines in `agda/caf3/inventory/CA34D.tsv`. CA31R, CA33E, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Tagged inhabitants with decidable equality | `Finite.Element`, `element-discrete`, `elements` | `number-right` |
| Their four memberships | `Sets.four-sets` | `first-set` |
| Proper counts and the fourfold count | `Sets.sets-numbers`, `sets-all` | `both-sets`, `three-shared`; refused `TooMany` |
| CA31R's interval excludes no attainable union | `Right.never-excluded`, `never-narrower` | `ends` |
| Assumptions about plans and earlier questions | None, but pairs and triples only: `not-by-questions` is for any list and any plan | `with-fourfold`; report, section 3 |
| Parity | | `both-sets`, `seven`, `eight`; refused `OneMore` |
| Forced zero | | `forced-sets`, `only-four` |
| No claim that blocks represent the sets | Report, sections 1 and 5 | `three-shared` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA34D/{Finite,Sets,Same,Right,Controls}` | Verified core | None |
| `test/refused/CA34D/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**A set is a list of numbers, one for each tag.** The common part of two sets is then computed and is a set again, as CA31R's theorems need. Rejected: lists of elements with a filter for the common part, and functions to `Bool`, for which two equal sets need not be equal.

**`Attainable` keeps the sets and the count of their union.** So a reader sees what is claimed, and the theorems about clients need no region sizes.

**The client on blocks is compared with the client on sets.** CA31R has such a theorem for two families of the same kind (`same-limits`). Here the kinds differ, and the proof uses CA31R's lemma about clients. Rejected: one kind that has both blocks and sets.

**The answer to a question is read from the members that it names.** So one lemma covers all orders and repetitions. Rejected: 80 cases.

## Left open

The same for five members. Which numbers four blocks can share.
