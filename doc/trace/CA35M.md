# Step CA35M: what pages with an answer quota need (30 December)

Source: the brief CA35M in `doc/TASK-AGDA-CA35.md` (#1507), over CA34M (#1455), CA33M (#1388) and CA32M (#1335). Base `7e6261fac493e606c37f0c6597398a549b8a5fa4`. Report `doc/reports/REPORT-CA35M.md`. New files only: `agda/clients/CA35M/`, `agda/test/refused/CA35M/`, `agda/ca35m/`, `agda/caf3/inventory/CA35M.tsv`, the report and this file.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. Pages that stop at an answer quota as well as at a transition cap | `Traces.stops`, from a recorded trace | `Exact.stop-is`, `later-is`, `stops-are`; `run.py check`, parts 1 and 2 |
| R2. The actual last start and the reserve for a known finite trace | `Traces.replay-for` | `Right.all-come` (enough), `for-replies`, `for-work` (necessary); `Controls.three-pages`, `three-by-answers`; `OneUnitLess` refused; `run.py check`, part 2 |
| R3. A conservative bound for an unknown trace | `Traces.replay-any` | `Last.no-later`, `if-silent` (it can't be less), `any-is-enough`; `Right.any-trace`, `to-the-end` |
| R4. What is unbounded without a limit on the commands | | `Last.by-commands`, `no-bound` |
| R5. Two traces of the same length and different early answer density | | `Controls.two-traces`, `all-ten`; `Last.earlier`, `less-credit`; `SparseAsDense` refused; `run.py check`, part 1 |
| R6. Room apart | a premise of `all-come` only, in `Right.Others` | `Right.for-replies`, `for-work`; `run.py check`, part 2 |
| R7. Exhaustion apart | | `Right.to-the-end`; `Controls.not-over`, `to-the-end`; `LastAnswer` refused; `run.py check`, part 2 |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA35M/{Traces,Exact,Last,Desk,Right,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA35M/Program` | Executable support | `--safe --cubical-compatible` | Characters and strings, and those of `CA34M.Program` |
| `ca35m/Main` | Driver | `--cubical-compatible` | Input and output, its only postulate |
| `test/refused/CA35M/*` | Refused, outside both | The core's | None |

`Traces` imports no proof. `Right` gets its three main statements from CA34M's `all-come`, `for-replies` and `for-work`, through `Desk.same-text`.

## Manual checks

`python3 agda/ca35m/run.py check` and `measure`, by hand in the shell of `agda/toolchain.nix`. `agda/ca35m/recorded/` has the measurements. No time is a threshold.

## Decisions, and what was rejected

**A trace is one bit for each transition: does it give an answer (R1, R2)?** That is all that decides where a page stops. The answers themselves, or the reached states, would be more than is needed.

**A page that stops at an answer is a whole page of that length (R1).** `Desk` proves that the desk says the same for both, once and for all budgets. The other way was to repeat CA34M's walk through the desk with quotas.

**The premise on new transitions is the sum of the caps (R2),** not of what the pages make. The desk cuts a page's cap to what is left of that budget, before it knows where the page will stop.

**"More answers" means at the same places and others besides (R5).** The first conjecture was that as many answers in earlier places are enough. That is false, with one answer after 3 instead of after 5 transitions (`Controls.not-by-number`). `Last.earlier` is the restriction that holds.

**The bound for an unknown trace isn't made smaller by a guess of the density (R3).** `if-silent` shows that a trace without answers needs all of it.

## Left open

The least room. A bound from partial knowledge, such as a prefix of the trace.
