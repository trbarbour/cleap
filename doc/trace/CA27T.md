# Step CA27T: as few counted probes as there can be (27 December)

Source: the brief CA27T in `doc/TASK-AGDA-CA27.md` (PR 1016). Base `9e3eaad5a7ef53c7737cf9a1fcf0f4df122362ca`, which has CA26I and CA26J. Report `doc/reports/REPORT-CA27T.md`. New files only: `agda/clients/CA27T/`, `agda/test/refused/CA27T/`, `agda/ca27t/`, `agda/caf3/inventory/CA27T.tsv`, the report and this page. It imports landed modules only.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. An adaptive lower bound | `Needed.needed`, `Exact.only-then`, `not-enough` | Their proofs; `TwoProbes` refused |
| R2. Reachable snapshots on both stores | `Family.candidate`, from CA26J's `at-place` | `Family.see`, `splits`; `h` in all statements |
| R3. Balanced search, with absence | `Balanced.balanced` | `Right.balanced-right`, `balanced-few`; `check.py` |
| R4. Absence in one probe, apart | `absent-first`, `Exact.absent-first-enough`, `absent-first-not-enough` | `absent-in-one`; `Controls.four` |
| R5. L = 7, k = 1 | `Controls.three`, `four` | By computing, both stores |
| R6. k = 0 and k > L | `Controls.no-probe` | The same |
| R7. A counted reply | `Controls.by-cost` | The same; proved in CA26I |
| R8. Status leakage | `Controls.status-tells`, `status-silent` | The same; `StatusAfter` refused |
| R9. Work apart from probes | `Right.work-found`, `work-absent`, `work-absent-first`, `balanced-tallied` | Their proofs; the tallies in `Controls` |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA27T/*` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `test/refused/CA27T/*` | Refused, outside both | The core's | None |
| `ca27t/check.py` | A test, run by hand | | |

## Decisions, and what was rejected

**CA26I's `halve` used again (R3).** Its last place is never asked for, so "none" can stand there. A second search by halves would need its own proofs. What had to be proved is that the reply at the last place doesn't matter (`Right.halve-same`).

**The lower bound for callers that see the page (R1, R8).** A bound for callers that see only counts is weaker, and a client gets answers and status in any case. One transition after L makes the stronger one true. `as-asker` carries it over to CA26I's callers.

**"None" is `nothing`, not L + 1 (R3).** The type then keeps a caller from taking it for a quota.

**2^n and no logarithm (R1).** `L - k + 2 ≤ 2^n` says the same without a rounded function to trust.

## Left open

See the report, section 7.
