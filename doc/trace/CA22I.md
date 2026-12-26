# Step CA22I: how many assignments can still win (26 December)

Source: `doc/TASK-AGDA-CA22.md`, CA22I. Report `doc/reports/REPORT-CA22I.md`. Base `cf83846ae29528ce7e2e739ab03a8aba67974fe8`. New files only, under `agda/clients/CA22I/`, `agda/test/refused/CA22I/` and `agda/ca22i/`, and the step's own `agda/caf3/inventory/CA22I.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from a sibling study or an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Bounds on the eventual number of successful rows at a cut, for a covered CA20C tree | `Bounds.interval`; `Exact.final` | `Exact.in-interval`; `run.py`, engine `b` |
| The basic interval from won and halted weights | `least`, `most` on `plain` ends | `between` |
| Tighten it for fixed guarded CA19B blocks by residual feasibility | `checked`, `feasible` with CA19B's `solved` | `no-result`, `in-checked`, `tighter`; engine `c` |
| Keep the runtime status unchanged even if all waiting rows are known to lose | `same-ends`, `same-status` | `still-cut`, `not-settles-status`, `StatusFromBounds` |
| Bounds nested under increasing fuel | `nested`, `checked-nested` | Accepted for all covered trees and plans |
| An impossible unpaid block, a tautology, mixed fates, repeated keys | `impossible-now`, `tautology-now`, `mixed-bounds`, `repeated` | By computation |
| Count solver cost | `run.py`, `counted` | `recorded.txt` |
| Demonstrate when refining costs more than continuing | Loads with 0, 6, 11 and all of 12 draws paid | `recorded.txt`, `times.txt`, `raw.csv` |

## Audit of the roots

`CA22I.Bounds`, `CA22I.Exact` and `CA22I.Controls`, each at `clients/CA22I/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA22I.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca22i/Main.agda` is the driver, with the study's only postulate, input and output. No module declares a primitive or binds a builtin. The files under `test/refused/CA22I/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**The final number is a count of rows, not the result of a search with enough fuel.** So the theorem doesn't rest on how much fuel is enough.

**One theorem about marks.** `between` takes any marks that are false only where all rows fail. Another check can use it and has to prove no more than that.

**The solver is asked at the end of a path,** with that path's bits. To ask it once for the block is cheaper and gives a weaker bound. The report recommends that for use, and the theorem here is the stronger one.

**A stopped split stays possible.** To look into it means to visit each block below, which is what the fuel was meant to prevent.

## Left open

A lower number from blocks that can't fail. Counting the solutions of a block instead of asking for one.
