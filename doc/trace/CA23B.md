# Step CA23B: a stored number checked without keeping the answers (26 December)

Source: the brief CA23B in `doc/TASK-AGDA-CA23.md`. Base `ebae456899639f7dd39a180768dd92b1036548c9`. Report `doc/reports/REPORT-CA23B.md`. New files only: `agda/clients/CA23B/`, `agda/test/refused/CA23B/`, `agda/ca23b/`, `agda/caf3/inventory/CA23B.tsv`, the report and this page. It imports landed modules only.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. CA21D's check on CA22A's walk | `Forgetful.stretch`, `go-on` by `after-transitions` | The import; `Same` |
| R2. After each allowance: success, invalid or pending as CA21D says, with the session | `Same.same` | The proof, for every tree, first limit, number and list of allowances |
| R3. So the verdicts are those of CA20J's `resume` | `finished`, `never-wrong`, `unfinished` | From CA21D's theorems by `same` |
| R4. A bound on all transitions, without restarts | `same-work`, `all-calls`, `same-cost` | The proofs; GHC's count in `run.py` part 3 |
| R5. No accumulated list between calls | The type `Halted`: a number and a CA11J session | `PauseWithAnswers` refused; memory at the pauses, part 4 |
| R6. Zero, the final transition, one past it, equal values | `Controls.nothing-to-do`, `at-the-end`, `past-the-end`, `equal-answers` | By computing; `run.py` part 1 |
| R7. Peak and retained memory against CA21D and counted requests | `Program`, clients s, k, q; `Main`'s weighing | `agda/ca23b/recorded/` |
| R8. A check that clamps an overrun is detected | `Clamped`; `Controls.clamped-wrong` | `ClampedRefuses` refused; part 1 tells the compiled one |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA23B/{Forgetful,Clamped,Same,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA23B/Program` | Support | The same | It reads and prints text |
| `ca23b/Main` | Driver | `--cubical-compatible` | Four postulates, for input and output |
| `test/refused/CA23B/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**CA22A's walk as it is (R1).** It doesn't say whether the search was over too early. A new loop that says so would need its own proof about the search. Instead a stretch stops one transition before its last, looks at the status, and makes the last one only if something is left. That costs one look for each call.

**A relation, not only a projection (R2).** Leaving the answers out of any pause of CA21D and going on doesn't always give the same, because a made-up pause may hold a search with another step between limits. From `start` it does. So `Same.Alike` relates a pause to CA21D's search with *some* answers held, and is kept by each call.

**The indices of CA21D (R2).** The first limit, the tree and the number are in the type of the check, so a pause can't be taken for one of another check.

**Count along CA22A's own steps (R4).** `moves` has the clauses of `skip`. The compiled count is a second, independent look.

**No answers in the reply.** A client who wants the old answers uses CA21D.

## Left open

See the report, section 7.
