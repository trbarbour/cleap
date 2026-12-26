# Step CA23C: what a caller learns who also sees the answers (26 December)

Source: the brief CA23C in `doc/TASK-AGDA-CA23.md`. Base `ebae456899639f7dd39a180768dd92b1036548c9`. Report `doc/reports/REPORT-CA23C.md`. New files only: `agda/clients/CA23C/`, `agda/test/refused/CA23C/`, `agda/ca23c/roots.txt`, `agda/caf3/inventory/CA23C.tsv`, the report and this page. It imports landed modules only.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. The finite trace of silent transitions, values and exhaustion, with the first status | `Trace.Trace`, `trace`, by CA19J's `stepped 1` | `Exact.one-step`, `shows-is`; `Controls.whole` |
| R2. Equal traces up to q exactly characterise equal page replies with quotas of at most q | `Exact.alike-lists`, `told-apart` | The proofs; an independent finite trial beforehand |
| R3. The same for callers who decide as they go, and other ways to pay | `Trace.Plan`, `watched`, `Fair` | `Exact.from-notes`, `alike` |
| R4. A distinguishing list of requests from the first disagreement, where values can be compared | `Exact.search-difference` | Its type `First-difference`; `Controls.least-budget` |
| R5. Equal remaining work with other answers, repeated values, zero demand, early satisfaction, a last failure | `Controls` | By computing |
| R6. CA11J and CA20J are used directly | `read-is` about `more`, `same-number` by `same-spent` | The imports |
| R7. What an origin-aware reader sees, apart | `Origins.labelled`, `plain-notes-after` | `Controls.other-origin`; `ValuesOnly` refused |
| R8. A faulty variant that is detected | `Controls.untimed`, `endless` | `without-times`, `without-end`; `WithoutTimes`, `WithoutEnd` refused |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA23C/{Trace,Exact,Origins,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `test/refused/CA23C/*` | Refused, outside both | The core's | None |

No module declares a primitive or binds a builtin.

## Decisions, and what was rejected

**Answer requests from the notes (R2).** The direct way compares two sessions request by request, and has to treat early satisfaction on both sides at once. With `read` each session is compared with its own notes, and the two meet only in an equation between notes.

**Make the notes from the replies (R2).** So the converse needs no comparison of answers, and holds for every type. Only the search for the first difference needs one.

**The most informed caller (R3).** Its replies include the cost. A result for it holds for each caller who is told less.

**Any two sessions (R2).** CA22C's restriction to one search came from statuses that hide where a request stopped. Here the answers show it.

**Paths, not certificates (R7).** A path is data in the answer, so the general result applies as it is. A certificate would need a second kind of search.

## Left open

The link from paths to CA11J's source certificates.
