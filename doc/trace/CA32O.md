# Step CA32O: pages whose lengths come from a finite list (28 December)

Source: the brief CA32O in `doc/TASK-AGDA-CA32.md` (#1315), over CA31O (#1292), CA30O and CA29O. Base `be9e3a710e05983cd126d2d6187236abf04083e6`. Report `doc/reports/REPORT-CA32O.md`. New files only: `agda/clients/CA32O/`, `agda/test/refused/CA32O/`, `agda/ca32o/`, `agda/caf3/inventory/CA32O.tsv`, the report and this file.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. A reader for any finite list of grants, which ends | `Schedule.along`, by recursion on the list | Agda's termination check; `Right.one-length` relates it to CA31O's `fetch` |
| R2. Progress, under a stated premise on positive grants | `Right.Positive` | `Right.has-all`, `too-little`, `goes-far`; `run.py check`, part 1 |
| R3. Successful positive pages are bounded by the rows that are left | | `Right.few-pages-along`, `accounts`; `run.py check`, parts 1 and 3 |
| R4. Grants of 0 apart | the end `no-grant`; `positives` | `Right.nobody-asked`, `without-zeros`; `Controls.zero-between`; `ZeroGrant` refused |
| R5. Checked prefixes stay when a later page is refused | the end `wrong` has what was reached, and the grants that are left | `Right.accounts`; `Controls.false-middle`, `from-another`; `run.py check`, part 1 |
| R6. A list of zeros only | | `Controls.all-zero`; `run.py check`, parts 1 and 3 |
| R7. A false flag in the middle | | `Controls.false-middle`; `FalseMiddle` refused |
| R8. A short final page | | `Controls.short-last`, `short-middle` |
| R9. Unchanged rows at a different fuel | `from-zero` begins a sequence for one fuel | `Right.other-fuel`, `from-the-start`; `Controls.same-rows`, `other-within`, `other-anew`; `run.py check`, part 2 |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA32O/{Schedule,Right,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA32O/Program` | Executable support | `--safe --cubical-compatible` | Characters and strings |
| `ca32o/Main` | Driver | `--cubical-compatible` | Input and output, its only postulate |
| `test/refused/CA32O/*` | Refused, outside both | The core's | None |

`Schedule` imports CA29O's `Page` and CA31O's `Sequence` as they are, and no proof. `Right` uses CA31O's `Sequences`: `said-further`, `rows-further`, `all-rows`, `fewer-left`, `moves-on`.

## Manual checks

`python3 agda/ca32o/run.py check` and `measure`, by hand in the shell of `agda/toolchain.nix`. `agda/ca32o/recorded/` has the measurements. No time is a threshold.

## Decisions, and what was rejected

**The reader stops at a 0 (R4).** One could pass over it, since it gives nothing. But a grant of 0 is mostly a mistake or a pause of the one who gives it, and who passes over it hides that. The reader says which grants are behind it. `positives` takes the zeros out for those who want that.

**Whether rows are left is looked at first, and then the grant (R4).** So a list of zeros after the last row ends with "no more rows", and nobody is told that the grants were too small.

**Every end has the state and the grants that are left (R5).** CA31O's `fetch` gives only the reason when a page is refused. Here someone can go on from the last right page, with the same grants or others, from someone else.

**One theorem for all ends (R3, R5).** `accounts` splits the list into used and unused grants, for any answers. The rest follows from it, or is about right answers only.

**The premise is the sum of the grants, and not their number (R2).** CA31O allowed as many pages as rows are left. With right answers it is enough, and needed, that the grants in all are as many as the rows.

## Left open

A list of grants without an end, or one that depends on what was read. Rows that come in between when the fuel grows inside a sequence.
