# Step CA20H: one pruned search for one report (26 December)

Source: `doc/TASK-AGDA-CA20.md`, CA20H (PR 691). Starting commit `790d90cbdaf2f1a57158c51a9e8d1c71c5ebac54`. Report `doc/reports/REPORT-CA20H.md`. Changed: `agda/clients/CA15E/Prune.agda` and `agda/ca19h/run.py`. New: `agda/clients/CA20H/`, `agda/test/refused/CA20H/`, `agda/ca20h/` and `agda/caf3/inventory/CA20H.tsv`. All other studies, the runtime, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A checked boundary around `visit` | `once` in `Prune` | `run.py check` |
| Semantics, recursion, certificate and API kept | `Same.report-same`, `outcome-same` | Agda, core; CA15E's proofs unchanged |
| CA18B, CA19F, CA19G, CA19H run again | | `check.sh`; their own runners |
| Historical reports and samples kept | `ca19h/recorded.txt` unchanged; new text in `ca20h/ca19h.txt` | |
| Answers alone, status alone, both | Demands `a`, `s`, `o` | `recorded.txt` |
| Repeated pruning apart from recovery of the status | Calls of `prune` and of `search`, counted apart | `recorded.txt` |
| A deliberately unfolded mutation | `Unfolded`; a copy of CA15E without the boundary | `run.py check` fails if either isn't noticed |
| CA19F's `quick` under joint demand | Engine `q` | Report, section 4 |
| A refutation without a visit, and a success | `Controls.no-visit`, `three-ways` | By `refl`; `recorded.txt` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA15E/*` | Verified core, as before | None |
| `clients/CA20H/{Unfolded,Same,Controls}` | Verified core | None |
| `clients/CA20H/Program` | Executable support | `Char`, `String` for requests |
| `ca20h/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA20H/*` | Refused | None |

## Decisions, and what was rejected

**A transparent helper, and not an opaque function.** Both keep one search. The opaque one would stop every landed proof that computes with a report (`OpaqueBoundary`).

**One boundary, and not three.** A first trial also had one at `look-at` and at `finish`. The counts are the same without them.

**No pragma.** `NOINLINE` and `NOT_PROJECTION_LIKE` leave the generated code of `prune` as it was.

**The old search is kept as a module.** It lets one program show both counts, and lets Agda prove that nothing else differs.

**The old record isn't overwritten.** It says what the landed code did when CA19H measured it.

## Left open

Why this Agda version writes `visit` out and not `look-at`. The repetition in CA19F's `quick`.
