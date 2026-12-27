# Step CA25K: which page probes suffice (26 December)

Source: the brief CA25K in `doc/TASK-AGDA-CA25.md` (PR 927). Base `a5558f9c4fc1f028983c2952829f9404ea8a0f84`. Report `doc/reports/REPORT-CA25K.md`. New files only: `agda/clients/CA25K/`, `agda/test/refused/CA25K/`, `agda/ca25k/`, `agda/caf3/inventory/CA25K.tsv`, the report and this page. It imports landed modules only, and nothing of CA25J.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. CA24C's least distinguishing budget, arbitrary stores | `Probing.apart` | `Right.first-place`, `no-place-same` |
| R2. A procedure that recovers it from fresh snapshots | `by-pages`, `by-answers` | `pages-find`, `answers-find`; `check.py` part 2 |
| R3. Comparable answers | `Discrete A`, a parameter of the callers | The types |
| R4. Is page equality monotone? | No; what is left of it | `Controls.delayed`, `over-at-once`, `twice-apart`; `EqualAgain` refused; `Monotone`; `check.py` part 1 |
| R5. Initial exhaustion, delayed equal yields, equal again | The three examples | The same, for all pairs of stores |
| R6. A stated observation model | `Shown` or `Reply`; `Caller`; `views` | `Reading.look-is`, `look-counted-is` |
| R7. A bound on requests in the worst case | From above and from below, for both models | `pages-few`, `answers-few`; `pages-needed`, `answers-needed`; `check.py` part 3 |
| R8. Replays on their own | `Costs.reopened-on`, `made-on` | `with-replays`, `made-few`, `pages-each`, `firsts-each` |
| R9. The look at the status stays | `by-pages` begins with 0 | `NoFirstLook` refused |
| R10. A wrong caller is detected | `Controls.by-halves` | `callers`; `Halving` refused |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA25K/*` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `test/refused/CA25K/*` | Refused, outside both | The core's | None |
| `ca25k/check.py` | A test, run by hand | | |

## Decisions, and what was rejected

**A caller is a tree of probes (R6, R7).** A bound from below must hold for every way to ask, also one where each request depends on all replies. A list of requests would be too weak, and a function on sessions could look inside. In `Caller` it can learn only what a reply shows, by its type.

**A reply holds the answers, and not only whether two pages are equal (R6).** That is what a client gets. It makes the bound from below stronger: also the answers don't help in the worst case.

**Two models, and not one (R7).** CA11J offers requests with and without the count. The bounds differ so much that one number would mislead.

**The bound from below by variants (R7).** Each probe tells at most one of n variants, so n are needed on each side. `Blind` says this once, for both models.

**`apart` on the notes as the specification (R1).** CA24C's `search-difference` gives a budget with a proof, and it is awkward to compute with. `first-place` gives back its record from `apart`.

## Left open

See the report, section 6.
