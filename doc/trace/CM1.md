# CM1: the audit's memos against their reference walks, on every root (20 December)

Source: Fable, 20 December, through the audit thread (after PR 268), as step E5.5 of `doc/TASK-E5.md` (audit jobs, scheduled by the integrator). Check row CM1 in `doc/CHECKS.md`.

| Change | Requirement | Verified by |
| --- | --- | --- |
| `scripts/audit-full.lean`: `#audit_struct_equal` and `#audit_check2_equal` with no names, heartbeat limit off, over the imports of `Cleap.Bridge.AuditAll` | D29 (checks 1 and 2 sound through the memo); budget H8 kept for each pull request by running the full comparison elsewhere | a run with one named root, locally; run [50679508507](https://github.com/trbarbour/cleap/actions/runs/50679508507) on PR 271 (main 82b1500's store): both comparisons equal on every root, 44 minutes |
| `.github/workflows/audit-full.yml`: by hand, weekly, and on a pull request touching the audit; reads `main`'s store (CB1), never saves | CB1 (only `ci.yml` writes the store, on green) | the same run: main's store restored, 527 build jobs all fetched, nothing saved |
