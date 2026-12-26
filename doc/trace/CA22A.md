# Step CA22A: a way back to a saved place without the old answers (26 December)

Source: the brief CA22A in `doc/TASK-AGDA-CA22.md` (PR 753). Base `cf83846ae29528ce7e2e739ab03a8aba67974fe8`. Report `doc/reports/REPORT-CA22A.md`. New files only: `agda/clients/CA22A/`, `agda/test/refused/CA22A/`, `agda/ca22a/`, `agda/caf3/inventory/CA22A.tsv`, the report and this page. It imports landed modules only.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. A replay of the list store that advances T transitions and keeps only the session | `Replay.after-transitions`, `back-to` | `Exact.is-stepped`: T of CA19J's `stepped` |
| R2. Its session is the one that CA20J's `replay-all` leaves, and the history's own | The same | `Exact.same-as-replay`, `back-again` |
| R3. Every later reply is the same | The same | `Exact.goes-on`, for every list of requests |
| R4. Numbers checked from outside stay out of this path | `back-to` takes a bare number and refuses none | `Exact.past-the-end`; `Controls.not-noticed`, beside `refused-there` |
| R5. Does laziness already remove the list? | `Program`, ways o and s | `run.py check`, part 3 (the page) and `measure` (the answers that are held) |
| R6. A large delivered prefix, a failure gap, many equal values | The trees c, k and h | `run.py measure`, the same page asked for after both ways |
| R7. Allocations and maximum residency | `run.py measure` | `agda/ca22a/recorded/` |
| R8. A replay that emits the prefix again is detected | The ways e and f, wrong on purpose | `run.py check`, part 3: e by its text, f only by the count |
| R9. A small mistake in the count of transitions is detected | | `FreeRound` refused, with an accepted twin |
| R10. No proof in the executable | `Replay` and `Program` import none | `run.py check`, part 2 |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA22A/{Replay,Exact,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA22A/Program` | Executable support | `--safe --cubical-compatible` | Strings and characters, for reading and printing |
| `ca22a/Main` | Driver | `--cubical-compatible` | Input and output, its only postulate |
| `test/refused/CA22A/*` | Refused, outside both | The core's | None |

## Manual checks

`python3 agda/ca22a/run.py check` and `measure`, by hand in the shell of `agda/toolchain.nix`. No threshold for time or memory is in any check.

## Decisions, and what was rejected

**A package, not only a short report (R5).** The brief allows stopping if the list is never built. The page never is, but the answers that it would be made of are held until the way back ends.

**CA14G's own transition, called with no answers (R1).** A second transition function would have to be kept the same as the first. What is new is only the loop.

**No refusal (R4).** The number comes from the client's own replies. A check here would cost a second look at the end of each way back, and CA20J's `resume` has it.

**Two wrong ways (R8).** Printing the old answers again shows in the text. Only going through them doesn't, so the counts are needed as well.

## Left open

The same for the compressed store. Whether the shared session should offer this way back.
