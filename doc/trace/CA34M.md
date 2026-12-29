# Step CA34M: what any list of pages needs, and all lists of least credit (29 December)

Source: the brief CA34M in `doc/TASK-AGDA-CA34.md` (#1439), over CA33M (#1388) and CA32M (#1335). Base `792233c37b65f754441c27bf58c994f6867b4e09`. Report `doc/reports/REPORT-CA34M.md`. New files only: `agda/clients/CA34M/`, `agda/test/refused/CA34M/`, `agda/ca34m/`, `agda/caf3/inventory/CA34M.tsv`, the report and this file.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. The exact replay requirement of any fixed positive schedule | `Schedules.replay` | `Right.all-come` (enough), `for-replies`, `for-all-work` (necessary); `run.py check`, parts 1 and 2 |
| R2. Room apart | `Right.Others.room`, a premise of what is enough, and of nothing else | `Right.at-the-end`, `all-come` |
| R3. Early end apart | min(T + `before ns`, N) | `Right.at-the-end`, `for-replies`, `for-work`; `Controls.past-the-end`; `AfterTheEnd` refused; `run.py check`, part 2 |
| R4. All schedules of least credit | the last page is min(D, L) | `Cheapest.no-cheaper`, `cheapest`, `only-these`, `any-before`; `Right.least-ones`; `run.py check`, part 1 |
| R5. 1, 4, 4 and 4, 1, 4 tie, and 4, 4, 1 loses | | `Controls.two-tie`, `both-come`, `neither-comes`, `one-loses`, `third-needs-more`; `ShortLast` refused |
| R6. The longest first page, with the least credit and the fewest pages | `Schedules.early`, `first-most` | `Cheapest.early-is`, `first-within`, `no-fewer`; `Right.early-comes`, `best-first`; `LongFirst` refused; `run.py check`, part 1 |
| R7. No work, no length, one page, and an exact multiple | | `Cheapest.no-work`, `nothing-fits`; `Controls.no-work`, `no-cap`, `one-page`, `a-multiple` |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA34M/{Schedules,Cheapest,Desk,Right,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA34M/Program` | Executable support | `--safe --cubical-compatible` | Characters and strings, and those of `CA33M.Program` |
| `ca34m/Main` | Driver | `--cubical-compatible` | Input and output, its only postulate |
| `test/refused/CA34M/*` | Refused, outside both | The core's | None |

`Schedules` imports no proof. `Right.all-come` is CA32M's `goes-on`. `Desk` goes through the desk command by command, as CA33M's `Reach` does, and keeps which pages were made instead of only how many transitions.

## Manual checks

`python3 agda/ca34m/run.py check` and `measure`, by hand in the shell of `agda/toolchain.nix`. `agda/ca34m/recorded/` has the measurements. No time is a threshold.

## Decisions, and what was rejected

**Two things are asked of a schedule: its work, and its replies (R3).** They need the same if the search doesn't end before the last page begins. Otherwise the replies need more, since the desk looks at the number before it knows that a page would make nothing. One statement for both would be wrong for one of them.

**`for-work` speaks of any first pages (R1, R3).** So it says for each page what it needs, and the end of the search isn't in it. The case of a search that is long enough follows.

**`Desk` is a new walk through the desk (R1).** CA33M's `needed` knows only the longest page. For 4, 4, 1 it gives 21, and 24 are needed. So the walk has to remember where each page began.

**The necessary part has one premise,** that the new transitions of the budget cover the schedule. Otherwise a page may be cut, and a cut page ends the schedule. For schedules that make D it follows from CA33M's `needed`, so `best-first` doesn't have it.

**The fewest pages aren't a premise of the longest first page (R6).** `first-within` holds for all schedules of least credit. So nothing is lost by taking the fewest pages, too.

## Left open

The least room. Schedules that change after a reply.
