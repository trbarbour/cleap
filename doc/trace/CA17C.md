# Step CA17C: keep what waits, then change once to restarting (25 December)

Source: `doc/TASK-AGDA-ROUNDS.md`, CA17C (PR 584), read from `main`. Starting commit `8aa4ec432e3293efcbafcf96b9b49d281f0ff539`. Report `doc/reports/REPORT-CA17C.md`. New files only, under `agda/clients/CA17C/`, `agda/test/refused/CA17C/` and `agda/ca17c/`, with their lines in `agda/caf3/inventory/CA17C.tsv`. CA14G, the runtime, shared modules, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A private controller at completed round boundaries, unit increments | `Switch.next` | `waits-for-the-end`; `run.py check` |
| Keep until a threshold on waiting entries is crossed, then `Again` | `exceeds`, `turn` | `exceeds-more`, `exceeds-less`; `equal-stays`, `one-less`; refused `AboveNotEqual` |
| The last completed limit, tracked separately | `State.limit` | `Knows` in `Pauses`; two faults |
| Based on `changing`, with the split from the observed history | `Whole`: `quiet`, `crossed`, `parts` | `whole-run` |
| Every band and status equal to the fixed reference | `same-as-keeping`, `same-as-repeating`, `as-expected` | `run.py check` |
| No replay at the boundary | `each-once`, `complete` | `at-once`, `unhurried` |
| Threshold zero, equality, never, no future answers, equal answers in different rounds | `Controls` | By `refl` |
| The duplicate of a naive restart within a band | `replayed`, `skipped` | Refused `MidwayRestart` |
| Tree and producer apart; root held against rebuilt | `build` and `seed`; engines `s` and `w` | `run.py measure`, `memory` |
| Deterministic regeneration, with the names of decisions | `build seed` is a value of a pure function | `same-names`, `other-names`; refused `OtherSeed` |
| Bushy, chain and generated query | `PLAN` in `run.py` | `recorded/measured.txt` |
| Peak before the change and data after it, separately | `Marked`; `run.py memory` | `recorded/memory.txt` |
| A trigger, not a hard cap | `Held.bounded` (2 θ), `twice`, `first-round-free` | Refused `OnlyThreshold` |
| The cost of the test | `Never` against CA14G's keeping | `recorded/measured.txt` |
| No call run several times | `mark "resume"` | `run.py check` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA17C/{Switch,Agreement,Pauses,Held,Controls}` | Verified core | None |
| `clients/CA17C/Program` | Executable support | `Agda.Builtin.Strict`; `Char`, `String` for requests |
| `ca17c/{Main,Marked}` | Drivers, outside both | `Agda.Builtin.IO`; postulates `interact`, and `mark` in the second |
| `test/refused/CA17C/*` | Refused | None |

## Decisions, and what was rejected

**The threshold is on the waiting choices, not on all that is held.** At a boundary nothing is pending, so they are the same there. Elsewhere the search may not change.

**The test counts, and stops at θ + 1.** A counter in the state would need its own invariant, and `Keep` would have to be changed.

**The state has a seed and not a tree.** With a tree there, the change would release what waits and keep all that was explored. A builder that is given the round's number, with a premise that all its trees are equal, was rejected: a pure function of a fixed seed needs no premise.

**It doesn't change back.** After a change nothing waits, so there is nothing to go on from. Keeping again would first need a whole round from the root that keeps.

**A restart after the end is skipped in the controller.** CA14G's machine would go through the whole tree again to find nothing. This made one more lemma necessary, `no-band`.

**`Pauses` is a second proof beside the rounds.** The rounds collect at every boundary, and a fault that loses a full buffer passes them.

**The bound of 2 θ needs steps of one.** I looked for it because the brief says that a threshold isn't a cap. It isn't one, and still it says how far the count can go beyond.

## Left open

The time of a tree that spreads out and stays wide (`again-wide` counts transitions only). A change within a round. A threshold on bytes. Larger steps. Rounds that begin piecemeal (CA17B).
