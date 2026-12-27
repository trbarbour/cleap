# Step LU1 (December 2026): a week's work for two people

Source: "The next test I would run" in `doc/LEAN-OUTLOOK.md`. Tim gave Lean usability a lasting thread on 27 December. Report `doc/reports/REPORT-LU1.md`. Started from main aa817e4e.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Caps`, `Plan`, `Allowed` | outlook (two people, fixed availability); the problem is stated without CLeaP | `Cleap/Bridge/LU1Client.lean` |
| `week`, `ask` | outlook (ask for one feasible plan; remove availability until none is possible; change one capacity) | `LU1Tests` `base`, `noTue`, `noTue6`, `noThu` |
| `given`, `check`, `other`, `another` | outlook (exclude a particular plan), in both readings: this plan isn't allowed, and is there one besides it | `LU1Tests` `six`, `second`, `first` |
| `plans`, `mem_plans` | outlook (check independently by enumeration) | the theorem; the four `#guard`s |
| `week_iff`, `no_plan_noThu`, `no_plan_noTue` | the replies are about the problem as the user wrote it | the theorems |
| `thursday`, `tuesday`, `eight` | outlook (does an explanation name the conflicting constraints; manual proof) | `LU1Tests` "A theorem about plans"; report, sections 3 and 4 |
| `loose`, `bracketed` | a reading that surprised me while writing the client | `LU1Tests` "Brackets around a choice" |
| `scripts/lu1/weeks.py` | outlook (normal and worst elapsed times) | report, section 4 |
| Axioms `propext`, `Quot.sound` | L13 | `LU1Tests` (`#print axioms`), `scripts/classical-free/LU1.txt` |
