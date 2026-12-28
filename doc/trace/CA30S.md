# Step CA30S: large pages and kept sums at one desk (27 December)

Source: the brief CA30S in `doc/TASK-AGDA-CA30.md` (#1203), over CA30M (#1233), CA30L (#1237) and CA29K (#1184). Base `8171999636a5b5fc09b40614c4ffded8a405bb35`, the first `main` with both. Report `doc/reports/REPORT-CA30S.md`. New files only: `agda/clients/CA30S/`, `agda/test/refused/CA30S/`, `agda/ca30s/`, `agda/caf3/inventory/CA30S.tsv`, the report and this file.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. CA30L's sums with CA30M's pages | `Joined.page-with`, `returning` | `Right.as-scanned` |
| R2. Equivalence with the version that scans | | `Right.same-lines`, `books-right`; `run.py check`, part 1 |
| R3. Rollback: the desk to come back to has its own sums | `Joined.returning` | `Right.books-right`; `Controls.at-the-cap`; `Forgotten`, `Ahead` refused |
| R4. Alternating slots | | `Controls.turns`; `run.py check`, parts 1 and 2 |
| R5. The commands run out | `Joined.serve` | `Controls.at-the-cap`, `turns`; `run.py check`, part 1 |
| R6. One symbol too few, with every final reply | | `Controls.turns`, `turns-longer`; `OneShort` refused |
| R7. The limits and the last frames of CA30M hold | | `Right.limits` |
| R8. Both gains are kept | the sums are worked out before the page | `run.py check`, part 4, and `measure` |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA30S/{Joined,Compared,Right,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA30S/Program` | Executable support | `--safe --cubical-compatible` | Characters and strings, and those of `CA29K.Program` |
| `ca30s/Main` | Driver | `--cubical-compatible` | Input and output, its only postulate |
| `test/refused/CA30S/*` | Refused, outside both | The core's | None |

`Joined` imports `CA30L.Kept` and `CA30M.Returning` as they are, and no proof. `Right` uses CA30L's `step-right`, `as-scanned` and `books-right`, and CA30M's `limits`.

## Manual checks

`python3 agda/ca30s/run.py check` and `measure`, by hand in the shell of `agda/toolchain.nix`. `agda/ca30s/recorded/` has the measurements. No time is a threshold.

## Decisions, and what was rejected

**The sums to come back to are worked out as after a move (R3).** The desk to come back to is the one after a move of the search to its own store. So CA30L's theorem for a move is also the theorem for these sums, and nothing new had to be proved about them. The room owed doesn't change there, so it could be copied, and only T added to the replays set aside. That would save one part for each page, and need a theorem of its own.

**They are worked out before the page, also if it is then sent.** If they waited, they would hold the desk, and in it the old search.

**The equivalence is with CA30M's desk, not with CA29K's.** CA30M's differs from CA29K's after a page that isn't sent, as its report says.

## Left open

The desk isn't offered in Saved. A name is still found by going through the table.
