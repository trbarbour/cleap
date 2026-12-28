# Step CA31O: any finite sequence of pages, checked as they arrive (28 December)

Source: the brief CA31O in `doc/TASK-AGDA-CA31.md` (#1259), over CA30O (#1238) and CA29O (#1183). Base `c0e7d49f9158c8249a417565d5e62a1fa2ca18a7`. Report `doc/reports/REPORT-CA31O.md`. New files only: `agda/clients/CA31O/`, `agda/test/refused/CA31O/`, `agda/ca31o/`, `agda/caf3/inventory/CA31O.tsv`, the report and this file.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. Any finite sequence of lengths, for CA30O's equation | `Sequence.read`, `from-start` | `Right.one-slice`, `honest-passes` |
| R2. Pages are checked as they arrive | `read` gives the rows of a page before it looks at the next | `Right.right-until`; `run.py check`, part 1 |
| R3. Equivalent to one combined slice | `in-one` | `Right.one-slice`, `honest-passes`; `run.py check`, part 1 |
| R4. The empty sequence, with explicit initial metadata | a checked page of length 0 at the start | `Right.no-pages`; `Controls.empty`, `empty-wrong` |
| R5. Progress for a positive length when a row remains | | `Right.moves-on`, `comes-to-end` |
| R6. A page of length 0 with more rows never drives a retry without bound | `Sequence.fetch`, `standing-still` | `Right.stands-still`, `few-pages`; `Controls.standing`; `NoLength` refused |
| R7. A short last page | | `Controls.short-last`, `by-twos`, `short-middle` |
| R8. A changed fuel | | `Controls.other-fuel`; `OtherFuel` refused |
| R9. A false flag in the middle, which joining hides | | `Controls.flag-seen`, `flag-hidden`; `HiddenFlag` refused; `run.py check`, part 1 |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA31O/{Sequence,Right,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA31O/Program` | Executable support | `--safe --cubical-compatible` | Characters and strings |
| `ca31o/Main` | Driver | `--cubical-compatible` | Input and output, its only postulate |
| `test/refused/CA31O/*` | Refused, outside both | The core's | None |

`Sequence` imports CA29O's `Page` and CA30O's `Join` as they are, and no proof. `Right` uses CA29O's `accepted-page` and `page-accepted`, and CA30O's `pages-join` and `nothing-wanted`.

## Manual checks

`python3 agda/ca31o/run.py check` and `measure`, by hand in the shell of `agda/toolchain.nix`. `agda/ca31o/recorded/` has the measurements. No time is a threshold.

## Decisions, and what was rejected

**A sequence begins with a page of length 0 (R4).** An empty list of pages says nothing of the next number or of what follows. One could leave that out, and then the empty sequence would be a case of its own everywhere. A checked page of length 0 costs one row check and makes it a page like the others.

**What is kept has no rows (R2).** CA30O's `join` keeps all rows, and adds each page behind them. For many small pages that copies the first rows again and again. Here the rows are given out, and `in-one` puts them together from the last page to the first.

**The number of pages is bounded by a theorem, and not by a counter alone (R6).** `fetch` also takes the number of pages that it may ask for, since Agda has to see that it ends. `few-pages` says that no answers whatever make it take more pages than there are rows left. With length 0 it asks for none.

## Left open

Pages under a growing fuel, where rows can come in between. A caller that changes the length from page to page while there are rows can use `read`, and has no theorem on the number of pages.
