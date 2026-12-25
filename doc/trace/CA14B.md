# Step CA14B: a policy that drives a bounded search (24 December)

Source: `doc/TASK-AGDA-AFTER-528.md`, CA14B (PR 555). Starting commit `996a0f864889a10246d14cf66635b5794161bcb6` (#528). Report `doc/reports/REPORT-CA14B.md`. New files only, under `agda/clients/CA14B/`, `agda/test/refused/CA14B/` and `agda/ca14b/`. The runtime, shared modules, `check.sh`, CI and the pin are unchanged. The audit gate went live before this step landed, so its own lines are in `agda/caf3/inventory/CA14B.tsv`.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A private loop over CA11F's `Machine` and `Work` | `Loop.loop`, `round` | `Client`, which exports no state |
| The policy gets a chunk, the phase and its own data only | `Policy.react` | Refused `PolicyTakesState`; `shown` |
| Stop, or a positive quota | `Request`; `more q` is q + 1 | `idle-stays`; refused `ZeroQuota` |
| What an early stop returns | `Run`, `Ending.stopped` | `consume-follows`, `consume-stops`; `one-of-two` |
| The last buffer is always released on completion | `round` on an empty frontier | `at-completion`; `on-the-last`; `mutants.py` |
| Termination by `work-left`, or a structural bound with an incomplete result | `Loop.shrinks`, `Acc` | `consume-asks`, `all-asked` |
| Does constructing the bound force the tree? | The bound is in the proof only | `rest-unseen`, `rest-unseen-yet`; `demand.py` |
| Prefix agreement at a stop | `at-stop` | Refused `StopIsNotCompletion` |
| Exact ordered answers and status on completion, with duplicates | `at-completion`, `at-exhaustion`, `Occurrences` | `each-alone`; refused `AbsenceAtCut` |
| A policy that changes its quota after an empty chunk | `Controls.adaptive` | `grows`, `small-again` |
| Failing prefix; cut with work pending; the last transition; zero progress; an old state replayed | `Controls` | By `refl` |
| Limits on repeated runs and lost output | Report, section 7 | `twice` |
| Without CA13C's trace library | `Follows` is about one run and its policy | |

## Roots and audit classes

| Root | Class | Options |
| --- | --- | --- |
| `clients/CA14B/{Policy,Loop,Client,Correct,Controls}.agda` | Verified core | `--safe --cubical-compatible` |
| `ca14b/Main.agda` | Foreign driver, outside the core | `--cubical-compatible`; postulates `interact` and `broken` |

CAF2's audit reaches eight of Agda's own modules, all trusted by its list: `Bool`, `Equality`, `List`, `Maybe`, `Nat`, `Sigma` and `Unit` under `Agda.Builtin`, and `Agda.Primitive`. `Agda.Builtin.Strict` isn't among them. Exclusions: none.

## Decisions, and what was rejected

**Recursion on accessibility, with `work` in its index.** A number of rounds with an explicit incomplete result was the alternative. It needs no such proof, but the client then has to choose the number, or be given `work`, which looks at the whole tree before the first chunk. CA11F's structural `size` has the same fault.

**The quota is positive by its form.** A proof next to a number would say the same and give each policy something to prove.

**The result is a list of chunks that ends in an ending**, and not a pair of a list and a status. The first chunk is there before the rest is computed, and there is no status to misread after a stop.

**The policy is asked also when nothing is pending**, so that its data takes the last chunk into account. Its request is ignored then. Calling such a run stopped would hide that the search is complete.

**A stopped run doesn't return its state.** That would give the client what the loop is to keep from it. CA11F's `Session` is there for a client that needs it.

**`Follows` was added after a fault that the prefix theorem accepts**: losing the last chunk at a stop.

## Left open

A loop in `IO` that asks a person. Time and memory. Other orders of search.
