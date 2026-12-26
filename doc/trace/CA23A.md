# Step CA23A: when to keep a session between pages (26 December)

Source: the brief CA23A in `doc/TASK-AGDA-CA23.md` and "Counted requests" in `doc/REVIEW-AGDA-CA22.md` (both in #813). Base `ebae456899639f7dd39a180768dd92b1036548c9`. Report `doc/reports/REPORT-CA23A.md`. New files only: `agda/clients/CA23A/`, `agda/test/refused/CA23A/`, `agda/ca23a/`, `agda/caf3/inventory/CA23A.tsv`, the report and this file.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. Explicit decisions between pages, to keep or to discard | `Paging.by-list`, `After` | `Controls.mixed`, `each` |
| R2. A discarded session is rebuilt from the client's own number when the next request arrives | `Paging.pages`, `rebuilt` | `Exact.extra`; GHC's count in `run.py check`, part 3 |
| R3. Equal to uninterrupted observation, on both stores | `Exact.reading`, which knows no store | `Exact.same-pages`, `all-pages`; four pairs in `Controls` and `run.py` |
| R4. The exact extra work is the sum of the numbers at reconstructions | `Exact.rebuilds` | `Exact.extra`, `all-extra` |
| R5. The replay isn't in the saved number | `Paging.turned` | `Exact.same-pages` has the numbers too; `ReplayCounted` refused |
| R6. Quadratic work for pages of one transition | `Exact.triangle`, `path` | `Exact.quadratic`, `twice-triangle`; `path-long` for every length; `Controls.by-ones` |
| R7. A linear bound if the positive numbers at reconstructions at least double | `Exact.Doubling` | `Exact.linear`; `NotDoubling` refused |
| R8. Keeping, discarding each time and at geometric intervals on equal schedules | `Paging.never`, `always`, `geometric` | `Exact.geometric-linear`; `run.py`, parts 3 and 4 |
| R9. Repeated calls without work, a last discard without a reader, an early answer | `Controls.zero-work`, `last-discard`, `mixed` | By `refl`; schedules in `run.py` |
| R10. Saving the quota, or the replay in the count, is detected | `Compared.adds-quota`, `adds-replay` | `Controls.wrong-quota`, `wrong-replay`; `QuotaSaved`, `ReplayCounted` refused; `run.py` |
| R11. Data kept between pages, apart from the peak | `ca23a/Marked` | `run.py measure` |
| R12. #812 is left alone | | No import of `CA11J.RoundsCounted` |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA23A/{Paging,Compared,Exact,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA23A/Program` | Executable support | `--safe --cubical-compatible` | Characters and strings, and those of `CA10F.Program` |
| `ca23a/Main`, `ca23a/Marked` | Drivers | `--cubical-compatible` | Input and output, their only postulates |
| `test/refused/CA23A/*` | Refused, outside both | The core's | None |

`Paging` and `Compared` import no proof. `run.py` uses the trees and the list of transitions of `ca21a/run.py`. `Marked` follows CA21B's.

## Manual checks

`python3 agda/ca23a/run.py check` and `measure`, by hand in the shell of `agda/toolchain.nix`. `agda/ca23a/recorded/` has the measurements. No threshold for time or memory is in any check.

## Decisions, and what was rejected

**One client, and policies as values.** Three clients for the three ways to discard would need their proofs three times. `same-pages` and `extra` hold for every policy with any state, and a list of decisions is one of them.

**A policy sees the number and its own state, and nothing else.** It can't read the answers or the session. That is enough for all three, and a policy that depends on memory would not be a function of the search.

**The geometric policy compares with the number at the last discard.** Comparing with the last reconstruction is equivalent but for a last discard without a reader. The number at the discard needs no extra event.

**The cost is written without a store or a session (R4).** `rebuilds` reads the list search alone, so the two sides of `extra` have nothing in common but the policy.

**The doubling condition starts from 0 (R7).** So numbers 0 at the front, where nothing is made again, need no case of their own.

**The long search for R6 has the same open choice at every level.** After the first choice the rest is decided. So the search is one path, and no fresh names are needed.

**CA23D has similar lemmas on histories.** The brief allows no import from a package that hasn't landed. They can be shared after both have.

## Left open

When the shared session should be thrown away is the client's choice. A limit on replay is CA23D's subject.
