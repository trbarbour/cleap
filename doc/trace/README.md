# The trace, one file per entry

`doc/TRACE.md` holds the static tables and sections 1 to 129, frozen on 20 December. Each later entry is a file here named by its step's id (`E10.md`, `I1.md`) or `round-<date>.md` for a design round, with a level-1 heading on its first line. Cite an entry as "TRACE <STEP>"; `scripts/check-trace.sh` (CT2 in `doc/CHECKS.md`) checks every citation. The index is this directory's listing: two branches add two files and never conflict. Why: `doc/CHECKS.md`, "Integration rules".
