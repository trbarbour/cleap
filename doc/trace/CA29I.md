# Step CA29I: one budget for all active sessions (27 December)

Source: `doc/TASK-AGDA-CA29.md` (PR 1148), CA29I. Report `doc/reports/REPORT-CA29I.md`. Base `b19ded70933e805712f383c5b68402905aaaf960`, which has CA28Q. New files only, under `agda/clients/CA29I/`, `agda/test/refused/CA29I/` and `agda/ca29i/`, and the step's own `agda/caf3/inventory/CA29I.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from a sibling study or an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A finite family of active CA28Q sessions with a single budget | `Pool`, `Live` | `within-budget` |
| Model an explicit fork, drop, lookup and eviction | `Command`, `told` | `fork-shares`, `release-returns`, `lookup-keeps` |
| Charge shared places to each live session | `charge` | `Kept.honest`, `held-is`; `SharedOnce` |
| A sum bound under arbitrary histories | `looked-up`, `copied-if-room` | `told-kept`, `history-kept`, `within-budget` |
| Fresh replies under arbitrary histories | `history` | `as-expected`, `same-at-all-budgets` |
| Decline a fork, or clear cached places when needed | `Refusal`, `Start`, `Policy`, `roomy` | `roomy-smaller`, `roomy-good`, `hot`, `any-policy` |
| Bound slots separately | `Pool.slots` | `within-slots`, `edges` |
| Many cold forks | `cold-forks` | `many-cold`, `many-cold-places`; `run.py`, `loads` |
| One shared hot prefix | `hot-prefix` | `hot`; `run.py`, `loads` |
| Release before reuse | `reuse` | `released-first`, `not-released`, `Kept.older`; `run.py`, `loads` |
| Excluded paths, bytes and sharing | `ca29i/Held.agda` | `recorded.txt`; section 6 of the report |
| Independent model, compiled output, times | `run.py` | `recorded.txt`, `times.txt`, `raw.csv` |
| Smallest negative control and a passing neighbour | `free-fork`, `reused-names` | `free-is-wrong`, `other-request` and their neighbours; the refused files |

## Audit of the roots

`CA29I.Pool`, `CA29I.Fresh`, `CA29I.Within` and `CA29I.Controls`, each at `clients/CA29I/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA29I.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca29i/Main.agda` and `ca29i/Held.agda` are the drivers, with one postulate each for input and output. The second one's postulate also counts objects in memory. No module declares a primitive or binds a builtin. The files under `test/refused/CA29I/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**CA28Q's session stays as it is.** The pool sets its limit before each number, to what the others leave. So the replies and the bound of one number follow from CA28Q's theorems. A new session that knows of the pool was rejected.

**A policy is any function to names.** It sees the budget, what is wanted, and names with charges. The theorems hold for all of them, so a rule can be changed without a new proof. A fixed rule in the pool was rejected, because the best one depends on the numbers to come.

**A policy can't break the budget.** After it has spoken, the pool compares again. If there is still no room, a number is answered and not kept, and a fork begins without places. Trusting the policy to free enough was rejected.

**A fork without room begins cold.** The brief allows declining it. That was rejected for places, since a cold session gives the same replies and needs no budget. Only a missing slot declines a fork.

**Names are given once.** With slot numbers as names, a caller that keeps an old one would get answers about another request (`other-request`). A counter costs nothing. Types that make an old name impossible were rejected here: the history would have to be known when the caller is checked.

**An invariant is proved, not stored.** The pool could carry its proof in a field. That was rejected, as compiled Agda may keep such proofs alive, and the pool is what is measured.

**Memory is counted by addresses,** as in CA28Q.

## Left open

Charging a place once for all sessions that share it. That needs an account of which copies are the same, for instance a number for each kept index, and a rule for who pays when the first one leaves.
