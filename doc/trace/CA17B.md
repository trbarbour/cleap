# Step CA17B: a step to the next limit that can pause (25 December)

Source: `doc/TASK-AGDA-ROUNDS.md`, CA17B (PR 584). Report `doc/reports/REPORT-CA17B.md`. Starting commit `8aa4ec4`. New files only, under `agda/clients/CA17B/`, `agda/test/refused/CA17B/` and `agda/ca17b/`, and `agda/caf3/inventory/CA17B.tsv`. It imports landed modules only. CA14G, CA11J, shared modules, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. Replace only the private counterpart of `Keep.opened`, with an explicit intermediate state | `Machine.opening`; the rest calls `Keep.advance` | `step-closed`, `raise-closed` |
| R2. At most one waiting entry for each administrative step | `open-one` | `first-choice`, `one-choice`, `no-choice` |
| R3. Reverse storage, both decisions, the order of discovery | `open-one` | `goes-on`; `behind-reorders`, `crossed-invents` |
| R4. An invariant for the processed suffix, the untouched prefix and the items so far | `Partly`, `Midway` | `begins`, `goes-on`, `whole` |
| R5. No exhaustion and no result from an out-of-order child in between | `phase`, `step` | `quiet`, `complete`; `only-failures`, `hasty-gives`; `EarlyEnd` refused |
| R6. The finished steps simulate one old raise | `closed` | `raised`, `same-as-kept` |
| R7. A pause and resume at any split gives the same round | `pause`, `collect` | `interrupted`, `taken`, `same-rest`; `everywhere` |
| R8. The conversion between transition counts; an equal quota need not give the old chunk | `to-open`, `converted`, `stretched` | `resume-closed`, `ask-closed`, `ask-stretched`; `same-quota`; `SameQuota` refused |
| R9. Empty, one and several choices, equal values in different subtrees, a pause after the last entry | `Controls` | `nothing-waits`, `one-waits`, `one-by-one`, `everywhere` |
| R10. Bounds for one step and for the whole opening | `Bounds`, `stretched` | `step-weight`, `opened-length`, `not-yet`, `then`, `stretched≤` |
| R11. The traversal hasn't moved into the next tick | `Late` as the control | `LooksAhead`, `OldRaise` refused; `ca17b/run.py check` |
| R12. Node generation and wall time excluded from the bound | Report, section 7 | |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA17B/{Machine,Same,Bounds,Asked,Controls,Late}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `ca17b/Main` | Driver, outside both | `--cubical-compatible` | `Agda.Builtin.IO`; postulates for the two marks and the arguments |
| `test/refused/CA17B/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**A second constructor for what is half open (R1, R5).** A flag or an extra list in CA14G's record would allow states that mean nothing, such as untouched choices beside a round that is going on. With two constructors `phase` has to say something for each, and Agda checks that no case is forgotten.

**The first choice is opened by the raise itself (R5).** An `opening` can then require one ready item in its type. With a raise that only changes the kind of state, an opening without items could be written down, and `raise-closed` would need reachability as a premise.

**A last transition that opens nothing (R7).** Handing the items over together with the last choice would save one transition for each raise, and need a look two entries ahead. As it is, the pause after the last entry is a state of its own, and each transition reads one constructor.

**The fuel is in the state (R3).** `tick` applies the growth when the raise begins. If the opening read the current gap instead, its items could get different fuels.

**One meaning function, not a relation (R6).** `closed` finishes the opening in thought. A transition of the opening leaves it equal by computation, so the simulation needs no induction over reachable states, and CA14G's theorems about clients carry over by rewriting.

**Counts in both directions (R8).** `converted` is needed to carry CA14G's theorems over, `stretched` to say what quota a client needs. The bound of twice as many is by a potential, the number of choices that wait.

**Two checks for work that is put off (R11).** Equality of results can't show it, as `Late` proves. The equations with unknown lists cover every length but speak about Agda's own evaluation. The marks in the compiled program cover the pinned compiler but only some lengths.

## Left open

A storage that gives the leftmost choice first, so that a round can begin before all are open. A bounded step for taking answers out. Use in a shared engine, which is Tim's decision.
