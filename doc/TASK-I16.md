# Task brief: step I16 (the build store's tools accept both formats)

23 December 2026 · Drafted by Claude for Timothy Barbour · Follows the integrator’s trial of Lean 4.37.1 on a small package, `doc/TASK-LEAN-4.37.1.md`, and `doc/DESIGN.md` D29

**Scripts only, on Lean 4.25.0. First in the round.** The integrator offered to do it.

## Goal and scope

Newer versions of Lake write their artifact store in another format. `scripts/prune-lake-cache.py` refuses it, so CI would be red after a build in which every module is green. The tools learn both formats on the present version, so that the upgrade’s own pull request holds no change to them that can be made before.

You may edit `scripts/prune-lake-cache.py`, `scripts/test-lake-store.sh`, their tests and fixtures. Not the workflows’ namespace: the upgrade changes it (step I17).

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

The integrator ran both versions on a package of four modules, with the store on. The live list’s first line is `"2025-09-10"` in the old format and `"2026-03-17"` in the new. In the new one an entry of the live list names one packed file (`….ltar`), and the store’s own record, under `outputs/`, names the separate files. A fetch uses the separate files. **Not run:** object files and executables; a version between the two; CLeaP’s own store.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| B1 | Which format | Read from the version marks in the files, and each format is parsed strictly by its own reader. An unknown mark is an error, as now. No guess from the keys. |
| B2 | What is live | In the new format the live list gives the input hashes and the store’s record gives the files to keep. A live hash without a record is an error, not an empty set. |
| B3 | Packed files | Dropped: they can be made again and a fetch doesn’t need them. |
| B4 | The version of step I17 | 4.36.0 comes before 4.37.1. Take the fixtures from each version that will be pinned, by running it, and say which marks each writes. |

## Tests

| Id | Test |
| --- | --- |
| T1 | For each format, a real store of a small package: after pruning, a build rebuilds nothing. |
| T2 | For each format: one live file missing, one record missing, an unknown version mark, a truncated file. Each is an error with its own message. |
| T3 | An executable and an object file are kept in both formats. |
| T4 | On CLeaP’s own store with 4.25.0 the pruned set is the one of `main`. |

## Out of scope

The upgrade, the namespace `v4`, and what is worth keeping in a store.

## What to report back

`doc/trace/I16.md`; no report. Two sentences on what a later format would need.
