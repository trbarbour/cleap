# Report: step I22 (the road to `Equality`)

24 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-I22.md` · Trace `doc/trace/I22.md`

This version covers part I22.1. Parts I22.2 and I22.3 follow in pull requests of their own.

## 1. Summary

- **`Meaning` and `Equality` don't reach `Search` any more,** and a check keeps it so. `Program` moved to `Core`, unchanged.
- **`Meaning` needs less than expected:** only `Core` and `Nth`. It is free of `Lifted` and `Order` too.
- **An edit of `Search` reaches five modules fewer, and not up to 74.** `WellScoped`, just above `Meaning`, states its predicates about the search's decision maps, and nearly everything else is above `WellScoped`.

## 2. The cut (I22.1)

Which file uses what was read from the compiled constants: of the 356 modules that name a constant of `Search`, 43 would lose it with `Meaning`'s import. One of these is below all the others, `WellScoped`. It now names `Search`, and no other file had to. So of the brief's 74 modules, one names `Search` again, five are free of it, and the rest reach it through `WellScoped`.

| An edit of | Modules above it, before | After | No longer above it |
| --- | --- | --- | --- |
| `Search` | 651 | 646 | `Meaning`, `Equality`, `EqualityTests`, `Numerals`, `Cleap.Bridge.ChoicePick` |
| `Order` | 652 | 647 | The same five |
| `Lifted` | 653 | 650 | `Meaning`, `Numerals`, `Cleap.Bridge.ChoicePick` |

Read from the import lines, of the 746 modules outside `Audit`, which the brief's count of 769 includes. Observed before the change: one edit of a body in `Search` built 660 modules in 12 min 44 s on four cores.

**Why no import line can save much more.** `Search` holds two things: decision maps with the reading of terms under them, and the breadth-first search. Were it divided there, an edit of the second half would still reach 640 of the 646, because `Proofs`, `Levels` and `Sorts` state facts about the search and nearly every later file stands on them. So dividing `Search` isn't worth a step by itself. What can cut the rebuild is that those files, too, become modules, so that a change of a body stops at their interfaces.

## 3. Tests so far

- **T2:** two lines in `scripts/import-bounds.txt`. The control puts the import back into `Meaning`, and the check names both files.
- **T3:** 105,229 constants of 746 modules compared with main by name, module, type and axioms. One moved, `KicsLean.Program`; none is lost or new, and nothing else differs. The full build, `lake test`, coverage and inventory pass.
