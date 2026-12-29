# Step LU8 (December 2026): the installed first session

Source: `doc/TASK-LEAN-AFTER-1314.md`, LU8. Report `doc/reports/REPORT-LU8.md`. Started from main 0364a7df.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `scripts/lu8/guest.nix` | LU8 (a disposable x86_64 NixOS guest without Lean) | report, section 1 |
| `scripts/lu8/session.py` | LU8 (the guides and both desk sessions from a fresh checkout, all printed replies, the choice example included) | report, sections 1 and 2 |
| `scripts/lu7/shell.nix`: the assertion; `nixpkgsSource` | LU8 (the toolchain assertion; offline reuse) | report, sections 1 and 3 |
| `doc/GETTING-STARTED.md`, "On NixOS" | LU8 (a tested documentation patch) | report, section 4 |
| `scripts/lu8/OFFLINE.md` | LU8 (an offline reuse checklist) | report, section 3 |
| `scripts/lu8/REPAIRS.md`, `session.py plans` | LU8 (one short exercise on exact and undecided repairs) | report, section 5 |
| no entry in `scripts/lu7/READERS.md` | LU8 (human feedback stays apart, and no participant is needed) | report, section 6 |
