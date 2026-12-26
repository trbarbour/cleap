# Step CA19J: a page mark that can be stored (25 December)

Source: the brief CA19J in `doc/TASK-AGDA-CA19.md`. Base `c353322ba229bb862f5ac0eda121e833d5f614bd`. Report `doc/reports/REPORT-CA19J.md`. New files only: `agda/clients/CA19J/`, `agda/test/refused/CA19J/`, `agda/ca19j/roots.txt`, `agda/caf3/inventory/CA19J.tsv`, the report and this page. It imports landed modules only.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. Which suffix of CA17A's order first limit and delivered count identify, for actual rounds | `Marks.suffix`, `still-to-come`, `one-origin`, from CA18A's `pages` and `named-on` | `Controls.which-seven`, `other-tree` |
| R2. Two histories, one mark, different replies to one small quota | `Controls.one-mark`, `two-replies` | `OneReply` refused |
| R3. Ordinal, exact continuation and log kept apart | The types `Mark`, `Checkpoint` and a list of requests | `by-the-mark` against `goes-on-here` |
| R4. A sufficient replay contract for an exact continuation | `Marks.restored`, `goes-on`, from `Runs.in-one`; also `found-again` for the mark | `goes-on-here`; `StopsEarly` refused |
| R5. Quota 0 | `nothing-done`, for every session | `no-quota` |
| R6. Failures before an answer | `checkpoint` has the transitions spent | `nothing-yet`, `then-found` |
| R7. Equal-valued occurrences | The mark counts places, not values | `which-seven` |
| R8. A mark applied to other inputs | The tree is an index of `Mark` | `OtherTree` refused; `other-tree`, `same-values`, `other-limit` for bare numbers |
| R9. A mark out of range | `locate` and `located`: `beyond` only for a place that doesn't exist; `in-range` for each real history | `the-end`, `past-it`, `not-known` |
| R10. Work repeated on replay | `repeated-within`, `spent-within` | `all-again`, `each-page` |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA19J/{Runs,Marks,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `test/refused/CA19J/*` | Refused, outside both | The core's | None |

`Runs` rests on CA14G's `Machine` and `Demand` and CA11J's `Rounds` and `RoundsCertified`. `Marks` adds CA18A's `Occurrences` and `Session`. Through CA18A it depends on `CA18A.Hidden`, which reads two private names. This step adds no such reading.

## Decisions, and what was rejected

**A third number, not a stored session (R4).** A session has subtrees, and these have functions of the program in them. The search is deterministic, so the number of its transitions fixes the session.

**One request instead of a new search function (R4).** CA14G's `ticks` would restore the session at once, but it is a specification. A request for one answer more than were delivered does the same through the public `more`.

**Not the sum of the quotas as the third number.** A request can stop before its quota. A replay with the sum can go on past the session, and find the next answer.

**Trees, not linked programs.** The order and the sessions are about a tree. For a program, CA18A's `in-source` gives the source derivation of each element.

**The tree in the type, not in the data (R8).** A stored mark would need a name for the query, and that is a choice of format. The brief excludes one.

**Three results of `locate`, not a `Maybe` (R9).** A quota that is spent doesn't show that a mark is wrong.

## Left open

Reporting the transitions of a request in the shared session. The same with compressed stores, which needs their transition count. A quota that is certain to decide a mark out of range.
