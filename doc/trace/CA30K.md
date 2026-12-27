# Step CA30K: what sessions share is charged once (27 December)

Source: `doc/TASK-AGDA-CA30.md` (PR 1202), CA30K. Report `doc/reports/REPORT-CA30K.md`. Base `087b1f369ed54d39dcb70968ec6951830119a4de`, which has CA29I. New files only, under `agda/clients/CA30K/`, `agda/test/refused/CA30K/` and `agda/ca30k/`, and the step's own `agda/caf3/inventory/CA30K.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from a sibling study or an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A pool of immutable index entries with explicit identities | `Tagged.entry`, `Pool.fresh-id` | `never-changed`, `never-again` |
| Distinct live charges bounded | `charge`, `referred` | `within`, `history-kept`; `taken-splits` for any order |
| … through fork | `on-fork` | `fork-free`, `forked-kept`; `hot` |
| … through replacement | `keeping`, `looked-up-as` | `looked-up-kept`, `new-entry`; `replaced` |
| … through eviction | `emptied`, `roomy`, `smaller` | `emptied-less`, `roomy-ready`, `cleared-kept`; `cleared-dearer`, `given-up-by-all` |
| … through last release | `on-release` | `release-returns`; `last-release` |
| Fresh lookup equivalence | `told`, `history` | `as-expected`, `as-before` |
| Stale identity reuse | `given-again` | `stale`, `charged-as-one`, `never-again`; `IdentityAgain` |
| Sibling mutation | `written-into` | `two-meanings`, `not-mutated`, `never-changed`; `WrittenInto` |
| 32 shared forks and fully divergent ones | `run.py`, `loads` | `recorded.txt`, `times.txt` |
| References and slots charged separately | `references`, `Pool.slots` | `references-few`, `within`, `counted-apart`; `recorded.txt` |
| Independent model, compiled output, times | `run.py` | `recorded.txt`, `times.txt`, `raw.csv` |
| Smallest negative control and a passing neighbour | `written-into`, `given-again`, `clear-a-part` | the three refused files, each with its neighbour |

## Audit of the roots

`CA30K.Pool`, `CA30K.Fresh`, `CA30K.Charge`, `CA30K.Identity` and `CA30K.Controls`, each at `clients/CA30K/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA30K.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca30k/Main.agda` and `ca30k/Held.agda` are the drivers, with one postulate each for input and output. The second one's postulate also counts objects in memory. No module declares a primitive or binds a builtin. The files under `test/refused/CA30K/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**The entry stays with the session, as a value with an identity.** A table of entries with counts of references was rejected. It needs a proof that no reference dangles and that each count is right. Here an entry is there exactly as long as a session has it, and what is shared in memory is what is shared in the pool.

**The charge is computed from the sessions, not stored.** A running total would be faster for many slots, and it would be one more thing that can be wrong. With 32 slots the scan isn't seen in the times.

**No entry is changed.** Each other set of places gets a new identity, also after a part was cleared. Writing a longer index into the shared entry was rejected (`two-meanings`).

**An entry is charged in full, also for places that it has in common with another entry.** The two sorts of sharing differ: the same entry is known by its identity, and common parts of two entries would need an identity for each place. The bound stays safe, and `recorded.txt` says how much is charged twice.

**A cleared part is a new entry that needs room.** It can cost more than before if others keep the old one (`cleared-dearer`). Without room the session begins again without places. Leaving it with the old entry was rejected, since the caller asked for the part to go.

**A policy names entries.** Naming sessions was rejected: giving up a shared entry in one session frees nothing.

**A session without places has no reference.** An identity for each empty index was rejected, because it would say nothing.

## Left open

A longer index for all sessions about one request at once. Identities for places instead of whole entries.
