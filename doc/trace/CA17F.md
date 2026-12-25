# Step CA17F: does a compiled client make one request's search more than once? (25 December)

Source: the brief CA17F in `doc/TASK-AGDA-ROUNDS.md`, and the case that PR 582 found (`doc/reports/REPORT-CA11J.md`), both read after the work's base `8aa4ec4`. Report `doc/reports/REPORT-CA17F.md`. New files under `agda/clients/CA17F/`, `agda/test/refused/CA17F/` and `agda/ca17f/`, and `agda/caf3/inventory/CA17F.tsv`. Existing benchmarks, CA11J, CA14B, the compiler and shared code are unchanged.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. A local wrapper that returns a record, around `Keep.ask` and CA14G.Demand | `Requests`, six forms | `Same.first-is`: it is `requests` for one request |
| R2. Answers alone, state alone, both | `Clients`, and also nothing | `counts.csv` |
| R3. A direct match, a named helper, an opaque boundary | `match`, `named`, `sealed` and `handed`; also `local`, `inner`, `apart` | `counts.csv` |
| R4. The same pure result for matching demands | `Same`, 66 clients | Checked by Agda; `OtherDemand` refused; printed results compared with the account |
| R5. A deliberate duplicate and a shared control | `twice`; `named` | Exactly 2 and 1 |
| R6. Measurement apart from proofs | `Program` and the driver are imported by no proof | Inventory: `support-root`, `driver` |
| R7. A cheap answer beside costly work, a triangle, a stop at a boundary | `WORK` in `run.py` | The account, with six cases by hand; `Controls.boundary`, `opened-only`, `ninth`, `over`, `resumed` |
| R8. Work counted apart from allocation; emitted code | Three counters, a bell in each node, copies in the text; bytes by themselves | The builds must agree on every result, and the counts must be in the order `-O0` ≥ profiled ≥ ticky |
| R9. No work, no division | Expected counts of 0 | Two requests; `Controls.none-wanted`, `none-allowed` |
| R10. Can a byte limit miss a repetition? | `sizes` in `run.py` | Yes: 878 for one search, 636 for two |
| R11. The smallest robust check | Report, section 5 | `run.py fault`, three faults |
| R12. More than asked: several requests | `listed`, `passed` | `Same.listed-is`, `passed-is`; `sessions.csv` |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA17F/{Requests,Clients,Same,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA17F/Program` | Executable support | The core's | Strings |
| `ca17f/Main` | Driver, with two postulates: input and output, and the bell | `--cubical-compatible` | Outside the core |
| `test/refused/CA17F/*` | Refused, outside both | The core's | None |

`Requests` rests on CA14G's `Machine`, `Clients` on it, and `Same` on both, on `CA14G.Demand` and on `Kics.Bag`. `Controls` adds CA14G's `Workloads`. No core module imports `Program`.

## Decisions, and what was rejected

**The clients are written out, 66 times.** A module with the request as its parameter would be shorter, but Agda can't unfold a parameter, so it would hide what is studied.

**`-O0` is the reference, and not the usual build.** The usual build says what happens today. At `-O0` the count follows from the emitted text and from laziness alone, so it doesn't change when GHC merges two calls. The usual build is still counted, since it is what users run.

**Exact equality, not a limit.** The account gives the number of transitions, so there is no margin to choose. A limit on bytes has a margin, and the workloads use it up.

**The account walks its own trees in rounds.** Reading the expected number from a client that is trusted to search once would accept a fault that all clients share.

**`twice` avoids the obvious text.** Written as `reply (got (paused x)) (rest (paused x))`, Agda sees that this is `paused x`, and the control searched once. The counts showed it.

**The bell is kept although it sees nothing.** Nodes forced is the first count one thinks of, and the report has to say why it fails.

**A type that prevents the repetition was looked for.** A record without eta and a `data` type were tried and don't help. Agda has no linear functions that would refuse a second use. `handed` removes the name, which is as far as this goes.

## Left open

A lint for `let` and `where` over the emitted text, for which `in_text` in `run.py` is a beginning. Whether PR 582's guard takes `-O0`, which is for its owner.
