# Step CA24O: stored searches with one credit for all replays (26 December)

Source: the brief CA24O in `doc/TASK-AGDA-CA24.md` and `doc/REVIEW-AGDA-CA23.md` (both in #866). Base `e5a65d6fdb94fdc2b5b380f070eb8e5ffd04c4e7`, which has the stored format (#862) and CA23D (#822). Report `doc/reports/REPORT-CA24O.md`. New files only: `agda/clients/CA24O/`, `agda/test/refused/CA24O/`, `agda/ca24o/`, `agda/caf3/inventory/CA24O.tsv`, the report and this file.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. Saved's actual opening operation | `Opening.open-funded` calls `Saved.Opening.open-text` | `Right.text-first`, `opened-both` |
| R2. CA23D's credit accounting | `Opening.handle` calls `CA23D.Limited.step` | `Right.accounts` |
| R3. Agreement on funded histories | `Right.needs` | `Right.agrees`, `enough`, `goes-on`; `run.py`, part 2 |
| R4. No page on an overrun | | `Right.no-pages`; `Controls.nine`, `twelve` |
| R5. Conservation across repeated moves | | `Right.accounts`, `never-more`; `MoveIsFree` refused |
| R6. Parse refusal, pending and insufficient credit kept apart | `Opening.Opened`, and CA23D's `Shown` | `CreditIsText`, `PendingIsRefused` refused; `Controls.four-verdicts` |
| R7. Both policies for the first limit | | `Right.goes-on`; `Controls.Both`, `by-the-text`; `run.py` |
| R8. Work counted on the nine-step example | | GHC's count in `run.py check`, part 4 |
| R9. The text isn't changed | No writer or reader of texts here | `grep -rn "Saved.Check\|write" agda/clients/CA24O` finds nothing; `Right.agrees` for the text stored afterwards |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA24O/{Opening,Right,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA24O/Program` | Executable support | `--safe --cubical-compatible` | Characters and strings, and those of `Saved.Program` and `CA23D.Program` |
| `ca24o/Main` | Driver | `--cubical-compatible` | Input and output, its only postulate |
| `test/refused/CA24O/*` | Refused, outside both | The core's | None |

`Opening` imports no proof. `run.py` uses the texts of `saved/run.py` and the counting of `ca23d/run.py`.

## Manual checks

`python3 agda/ca24o/run.py check` and `measure`, by hand in the shell of `agda/toolchain.nix`. `agda/ca24o/recorded/` has the measurements. No threshold for time or memory is in any check.

## Decisions, and what was rejected

**Saved's opened client is turned into CA23D's (R1, R2).** `with-credit` moves the session over. So the format's own code decides what is opened, and CA23D's theorems hold from there. A second opening function was rejected, since it could drift from the first.

**What is needed is what Saved's client makes (R3),** and not the sum of the allowances. The proof compares two calls with different quotas. If the credit covers the one without a limit, the other makes as many transitions.

**`Together` relates places, not sessions.** Two sessions that were cut into calls differently needn't be the same value on the compressed store. What a client can see depends only on the place.

**The credit isn't in the text (R9).** A text from outside must not choose what the caller pays.

**CA24A's guard isn't used,** since the brief lets no CA24 study depend on another. The two fit together without a change: its guard is around the same step.

## Left open

Whether the public opening should take a credit (Tim's decision). A limit across openings.
