# Step CA6: conclusion of the Cubical Agda study (24 December)

Source: the row CA6 of `doc/STREAMS.md`. Tim chose a short written conclusion on 24 December. Report `doc/reports/REPORT-CA6.md`. No code has changed.

| Requirement of the row | Section of the report | Evidence |
| --- | --- | --- |
| Correctness | 3 | `closed-correct`, `Coverage`; reports CA4A and CA4B |
| Execution | 3 | `agda/expected/answers.txt`, compared in both compiled modes by `check.sh` |
| Compile time | 3 | Duration of the job `agda` at the heads of PRs 372, 378, 384, 393, 400 and 410 |
| Proof effort | 3 | Lines under `agda/src` at `aa6cc846` |
| Maintenance cost | 3 | `agda/toolchain.nix`, `scripts/change_routes.py` |
| Whether to continue | 1, 6, 7 | Reports CA1 to CA5 |
| What Lean should learn | 5 | Reports CA2, CA4A, CA4B, CA5; `doc/TASK-C6.md`, `doc/reports/REPORT-C5.md` |

## Decisions, and what was rejected

**No new measurements of compiled speed.** The approved step has no new experiments, and the present searches are too small to say anything. The report names the gap.

**The code is kept and not extended.** Removing it would break the references from step C6. Widening it first wouldn't change the finding about univalence.

## Left open

Closing the stream is Tim's decision. The suggestions to Lean in section 5 belong to the Lean stream.
