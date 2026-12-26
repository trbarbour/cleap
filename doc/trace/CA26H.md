# Step CA26H: a separate budget for ordinary page work (26 December)

Source: the brief CA26H in `doc/TASK-AGDA-CA26.md` (#975), after CA24O (#902). Base `aa683e364f5bcb4fb99c9f21cb377e7c0590e88b`. Report `doc/reports/REPORT-CA26H.md`. New files only: `agda/clients/CA26H/`, `agda/test/refused/CA26H/`, `agda/ca26h/`, `agda/caf3/inventory/CA26H.tsv`, the report and this file.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. Start from CA24O's funded opening | `Paged.Paged` holds a `CA24O.Opening.Funded` | Imports; it isn't changed. `Right.recovered` |
| R2. Bound all new transitions of pages, apart from replay | `Paged.within-pages`, `settle` | `Right.never-more`; `run.py check`, parts 1 and 5 |
| R3. Say what happens when less is left than is asked for | `Paged.handle`; report, section 2 | `Right.short-means`; `Controls.on-the-last-unit`, `one-short`, `some-of-it` |
| R4. Both conservation equations | | `Right.both-accounts`; `number-is` for what is counted as new |
| R5. Agreement with the original client where all is funded | | `Right.agrees`, `quotas-cover`, from `Quota.compared`; `run.py check`, part 2 |
| R6. Early satisfaction | A page is asked with what is left, not refused beforehand | `Quota.Compared.enough`; `Controls.on-the-last-unit`; `QuotaCharged` refused |
| R7. Zero demand | | `Controls.zero-demand` |
| R8. Moves | | `Controls.moves`, all four pairs of stores |
| R9. A failed opening | | `Right.text-first`; `Controls.failed-opening`; `run.py check`, parts 4 and 5 |
| R10. Exhaustion on the final unit | | `Controls.ends-on-the-last-unit`; `run.py check`, parts 1 and 5 |
| R11. A service refusal isn't a search cut | `Paged.Seen.out-of-pages` | `Right.short-means`; `Controls.two-cuts`; `CalledCut` refused |
| R12. No dependency on CA25 | | Imports |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA26H/{Paged,Compared,Quota,Right,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA26H/Program` | Executable support | `--safe --cubical-compatible` | Characters and strings, and those of `CA24O.Program` |
| `ca26h/Main` | Driver | `--cubical-compatible` | Input and output, its only postulate |
| `test/refused/CA26H/*` | Refused, outside both | The core's | None |

`Paged` and `Compared` import no proof. `run.py` uses `ca24o/run.py` for the transitions of a search, and through it the second implementation of the text.

## Manual checks

`python3 agda/ca26h/run.py check` and `measure`, by hand in the shell of `agda/toolchain.nix`. `agda/ca26h/recorded/` has the measurements. No threshold for time or memory is in any check.

## Decisions, and what was rejected

**Give the page what is left (R3).** Refusing a page whose quota is larger than the allowance was rejected: a quota is a bound and not an estimate, so callers give large ones, and most pages end long before.

**A name of its own only if the allowance changed something (R11).** `out-of-pages` is said if the quota was cut down, answers are missing, and the search could go on. In all other cases the reply is just what the request would have had, by `Quota.compared`.

**Charge what was made, not the quota (R2).** `Compared` has the other account. It is safe too, but it spends an allowance of 9 on a page that made 3.

**Two numbers, no exchange (R2).** Unused credit doesn't pay for pages, nor the reverse. After a move the pages' work is made again, and that is replay.

**One induction for both stores (R5).** `Quota.Machine` states what is used of a machine that goes by one transition. The list and the compressed trie are both shown to be one.

## Left open

Whether a public interface should have either number. Nothing here proposes it.
