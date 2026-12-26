# Step CA21D: checking an untrusted number with bounded work (26 December)

Source: the brief CA21D in `doc/TASK-AGDA-CA21.md`. Base `c48309a1e6ad5744a1ea54d5d133a3edde6903cf`. Report `doc/reports/REPORT-CA21D.md`. New files only: `agda/clients/CA21D/`, `agda/test/refused/CA21D/`, `agda/ca21d/`, `agda/caf3/inventory/CA21D.tsv`, the report and this page. It imports landed modules only.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. An incremental checker for CA20J's `resume`, with a work allowance for each call | `Checking.start`, `continue` | `Right.finished`, `unfinished`, `never-wrong` |
| R2. Success, invalid, or pending with a state to go on from | `Checked`, `Paused` | The types; `OtherPause` refused |
| R3. Dividing the allowance preserves the verdict and the reply | `Right.split` from any pause, `divided` from the start | `Controls.at-the-end`; 2,288 runs in `run.py` |
| R4. Each call respects its bound | `Right.each-call`; `all-calls` for all together | GHC's count in `run.py check`, part 3 |
| R5. Parsing and arithmetic apart | `Reading.read` with a limit on the digits, `looks-no-further`; one comparison and one subtraction on the number in a call | `Controls.limits`; `run.py measure`, long numbers |
| R6. The whole length of the search is never computed first | `Checking` doesn't import it; `all-calls` | An overrun of 10^1000 costs the search's own transitions |
| R7. Zero allowance, T = 0, exhaustion, an enormous overrun, a number of another history | `Controls.no-allowance`, `nothing-to-do`, `at-the-end`, `past-the-end`, `another-history` | By computing the session; the model in `run.py` |
| R8. A checker that takes pending for invalid is rejected | `Controls.hurried`, `hurried-wrong` | `HurriedRight`, `PendingInvalid` refused |
| R9. Work on repeated interruptions | `Right.same-cost` | `run.py check` part 3, and `measure` |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA21D/{Checking,Reading,Right,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA21D/Program` | Executable support | `--safe --cubical-compatible` | Characters and strings, and those of `CA10F.Program` |
| `ca21d/Main` | Driver | `--cubical-compatible` | Input and output, its only postulate |
| `test/refused/CA21D/*` | Refused, outside both | The core's | None |

`Checking` and `Reading` import no proof. `run.py` uses the model of `ca20i/run.py`.

## Manual checks

`python3 agda/ca21d/run.py check` and `measure`, by hand in the shell of `agda/toolchain.nix`. `agda/ca21d/recorded/` has the measurements. No threshold for time or memory is in any check.

## Decisions, and what was rejected

**The search is held, not the session (R1).** A pause keeps CA14G's search with its answers, newest first. With CA11J's `more` for each call the answers so far would be appended at each pause. The measurements show that cost.

**A walk with its own test for the end (R1).** CA20J makes the last transition apart, since `more` doesn't say whether it stopped at the end or at its quota. The walk sees the end before each transition, so one walk is enough.

**Subtract once in a call (R5).** Counting the number itself down is simpler. It handles a long number at every transition.

**The three indices instead of CA20J's `Checkpoint` (R2).** Its module contains proofs, and a program would compile them.

**No cheaper verdict for an overrun.** The number is invalid only because the search ends before it, so the whole search has to be walked. A stored length would be another untrusted number.

## Left open

Whether the number belongs to this history, tree and first limit. Nothing in a number says so.
