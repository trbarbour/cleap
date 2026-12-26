# Step M84: what is measured, fixed before the first full run

Brief: `doc/TASK-LEAN-AFTER-811.md`, M84. Tree: 01be3ec8 with `Cleap/Bridge/M84Once.lean`. Before this was written, 3,000 requests of `small`, 500 of `wider` and 300 of `deep` had been run once, to try the counter and the generator.

**The questions:** which results does the compiled search by cases work out more than once, is anything but the time different when each is passed on, and what does the repetition cost?

## The ways

`library` is the modules of steps M7 to M12 as they are, `once` is `M84Once`. The budgets are the library's: 100 points, and 200 turns for each trial.

| Question | `library` | `once` | Asked by |
| --- | --- | --- | --- |
| `tree` | `refute?` | `refuteOnce` | the rules `guardsClash` and `valueClash`, for a certificate |
| `verdict` | `refute?` and `settled` | `verdict` | the same rules, if they find none |
| `search` | `searchFrom` | `searchFromOnce` | the search for a witness |
| `explain` | `refute?` and `rows` | `explainOnce` | the message of a refutation |

## The requests

| Set | What |
| --- | --- |
| `old` | the 50,093 requests of steps M30 and M34, all for any value |
| `deep` | 2,000 systems whose guards share out something between two unknowns again and again, so that trees have many nodes (seed 84) |
| `held` | 3,000 new systems with 3 to 6 unknowns, 4 to 9 guards, coefficients up to 6 and constants up to 25 (seed 85) |

## The measures

1. **Runs of `solve`, twice independently.** `emitted.py` reads the C code that Lean emits, for one turn of each function and on every path. `m84count` counts the calls in the linked program, on every request. This program isn't used for times. `summary.py` works out from the answer how many calls there should be, and compares.
2. **Answers.** Both ways must agree in the whole answer: numbers, tree, rows, and for an open search the first reason and the number of cases left. That is proved, so a difference would be an error of the measurement or of the compiler.
3. **Time**, five runs of each way in one process each, the order reversed in every second run. The median for each request. Requests apart by how the search ends: at the first point, with numbers, with a leaf, with a tree of cases, open.
4. The requests that got slower, and by how much.

**The rule:** a version is recommended for a question if the answers are the same, no request needs more runs of `solve`, and the total time isn't longer on any of the three sets.

One container, compiled Lean, nothing else running.

## Changes after this was fixed

Three runs of each way instead of five. One round takes eight minutes, which I hadn't expected. The first run was stopped in its first round, and its times aren't used.
