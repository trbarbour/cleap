# Step CA24B: a stored number checked without keeping answers, on both stores (26 December)

Source: the brief CA24B in `doc/TASK-AGDA-CA24.md` (PR 866). Base `01be3ec847ba15075c2f918e327ed5881e20bc81`. Report `doc/reports/REPORT-CA24B.md`. New files only: `agda/clients/CA24B/`, `agda/test/refused/CA24B/`, `agda/ca24b/`, `agda/caf3/inventory/CA24B.tsv`, the report and this page. It imports landed modules only.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. CA23B's list result, on compressed paths too | `Checking.stretch-in`: CA23B's `stretch` for the list, `walkᶜ` for compressed paths | `Exact.as-the-list` |
| R2. CA11J's counted operation as the observer | `Exact.stretch-is`, about `more-counted-in` | The proof, for any session of either store |
| R3. The session, after every allowance and on each store | `same`, `goes-on` | The proofs, against CA22M's client and its reader `expected` |
| R4. The missing number, after every allowance | `says` | The proof; `Controls.call-by-call` |
| R5. The refusal | `says-overrun` | The proof; `Controls.past-the-end`, `far-past` |
| R6. No restart | One check goes on from its own pause; the store is in its type | `OtherStore` refused |
| R7. No answer is kept | The type `Verified`; `walkᶜ` drops each | `PauseWithAnswers` refused; `run.py` parts 4 and 5 |
| R8. Single and chunked, against counted chunks, on a wide frontier and a long list of answers | `Program`, clients s and q | `agda/ca24b/recorded/` |
| R9. Accepting one past the end is detected | `Wrong.clamped` | `Controls.clamped-wrong`; `ClampedRefuses` refused; part 1 |
| R10. Keeping the tree by a closure is detected | `Wrong.Holding` | Part 4 |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA24B/{Checking,Exact,Wrong,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA24B/Program` | Support | The same | It reads and prints text |
| `ca24b/Main` | Driver | `--cubical-compatible` | Four postulates, for input and output |
| `test/refused/CA24B/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**A walk that says itself that the search is over (R1).** The compressed store has no `after-transitions`. Writing one, and then CA23B's look before the last transition, would take two steps where one does. For the list the landed code stays.

**Prove it for a stretch of any session (R2).** CA23B relates its check to CA21D's, which holds a search. Here one stretch is compared with one request, so nothing about the beginning of the search is needed, and `same` follows call by call.

**An equation with CA22M's client (R3).** It has all that a client of a stored number does. So its theorems carry over, and nothing about `resume` is proved again.

**The function is used (R10).** GHC may drop a function that nobody calls. `Holding` calls its own when a number is refused, so at each pause it is still needed.

## Left open

See the report, section 7.
