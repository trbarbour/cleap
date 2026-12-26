# Step CA21A: the compressed store says how much work a request did (26 December)

Source: the brief CA21A in `doc/TASK-AGDA-CA21.md` (PR 724). Base `c48309a1e6ad5744a1ea54d5d133a3edde6903cf`. Report `doc/reports/REPORT-CA21A.md`. New files only: `agda/clients/CA21A/`, `agda/test/refused/CA21A/`, `agda/ca21a/`, `agda/caf3/inventory/CA21A.tsv`, the report and this page. It imports landed modules only.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. A private counted version of `moreᶜ` | `Counting.more-countedᶜ`, `serve-counted-in` | `Exact.same-reply-in`, `same-replies-in` |
| R2. The number is CA20K's `used-in`, and the history's sum is `spent-in` | `Exact.same-count-in`, `same-total-in`, `adds-up-in` | The model in `run.py` |
| R3. The rest of the quota comes from the same run | `Counting.ask-countedᶜ` | `run.py check`, part 4 |
| R4. One execution when both parts are demanded | `more-countedᶜ` and `from-list` are opaque | `run.py check`, part 4: the clients c and r against p |
| R5. A second counting walk is detected | `Program.second-walk`, `named`, `not-opaque` | `run.py check`, part 4, requires other counts for each |
| R6. Demand 0, quota 0, early answer | `Controls.zero-demandᶜ`, `zero-quotaᶜ`, `early` | `WholeQuota` refused |
| R7. A reopening | `Controls.only-failures`, `just-opened`, `both-sides` | `OneShort` refused |
| R8. Repeated keys | `Controls.met-again`, `met-again-0` | The trees k and b in `run.py` |
| R9. A suffix of failures only | `Controls.failing-suffix`, `no-more` | The model |
| R10. The same count as the list from public beginnings | `Exact.same-numbers`, `same-next`, `noted-in-is` | `Controls.restored-on-list`; `run.py check`, parts 1 and 2 |
| R11. Extra passes over compressed decisions | None: `run.py check`, part 4, compares the entries of `at` and `put` | The same |
| R12. No proof in the executable | `Counting` and `Program` import none | `run.py check`, part 3 |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA21A/{Counting,Exact,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA21A/Program` | Executable support | `--safe --cubical-compatible` | Those of `CA10F.Program` and `CA10J.Program`, which it imports |
| `ca21a/Main` | Driver | `--cubical-compatible` | Input and output, its only postulate |
| `test/refused/CA21A/*` | Refused, outside both | The core's | None |

## Manual checks

`python3 agda/ca21a/run.py check` and `measure`, by hand in the shell of `agda/toolchain.nix`. `agda/ca21a/recorded/` has the measurements. No threshold for time or memory is in any check.

## Decisions, and what was rejected

**A loop of its own, clause by clause (R3).** A wrapper around `moreᶜ` can't see the rest of the quota, and a second run would be the fault that the brief names.

**CA20K's count as the specification, not CA19J's (R2).** `used-in compressed` counts along this machine's own steps, for any session. CA19J's number follows for searches from the beginning.

**One interface for both stores, chosen by name.** It is CA11J.RoundsStores', and the comparison of the stores needs it. The step from CA20I's record had to be opaque (R4).

**Entries of functions, not of transitions alone (R11).** An extra pass over a store would leave the transitions as they are.

## Left open

The shared interface. A count that charges the steps inside a store.
