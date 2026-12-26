# Step CA23D: one limit on replay across moves (26 December)

Source: the brief CA23D in `doc/TASK-AGDA-CA23.md` and "Checkpoints and what the client observes" in `doc/REVIEW-AGDA-CA22.md` (both in #813). Base `ebae456899639f7dd39a180768dd92b1036548c9`. Report `doc/reports/REPORT-CA23D.md`. New files only: `agda/clients/CA23D/`, `agda/test/refused/CA23D/`, `agda/ca23d/`, `agda/caf3/inventory/CA23D.tsv`, the report and this file.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. Store choice and abandonment over CA21A's counted requests | `Limited.move-to`, `step` with `more-counted-in` | `Within.one-search`; `Controls.paging` for four pairs |
| R2. The same over CA21C's replay relation: any store's number for a history | `Within.after-history` | Agda |
| R3. A cumulative allowance, independent of the session's lifetime | The credit in `Limited.Client`, outside `Standing` | `Within.accounts` |
| R4. Actual transitions are charged, abandoned work included | `Limited.worked` | `Within.is-charged`; GHC's count in `run.py check`, part 3 |
| R5. A global bound for arbitrary histories | | `Within.never-more`; `Controls.stops` |
| R6. Refusal only on a demonstrated overrun | `Within.Overrun`, a session that made all transitions and is over | `Within.refusal`, `refused-means`, `never-refused` |
| R7. Progress under an explicit hypothesis of uninterrupted allowance | `Within.works`, `sum` | `Within.comes-there`, `finds-out`; `undecided` for the converse |
| R8. Suspended, exhausted budget and invalid number kept apart | Three constructors of `Limited.Shown` | `CreditIsVerdict` refused; `Controls.the-last-number` |
| R9. The nine-step example with T = 10, eight steps and a move, also to the same store | `Controls.eight-and-move`, `twelve` | By `refl`, four pairs; `run.py` |
| R10. Resetting the credit fails | `Compared.step-reset` | `Controls.forever`; `CreditReset` refused; found by text and count in `run.py` |
| R11. All four pairs of stores counted | | `run.py check`, part 3 |
| R12. No import of CA22M | | `grep -r "import CA22M" agda/clients/CA23D agda/ca23d` finds nothing |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA23D/{Limited,Compared,Within,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA23D/Program` | Executable support | `--safe --cubical-compatible` | Characters and strings, and those of `CA10F.Program` |
| `ca23d/Main` | Driver | `--cubical-compatible` | Input and output, its only postulate |
| `test/refused/CA23D/*` | Refused, outside both | The core's | None |

`Limited` and `Compared` import no proof. `run.py` uses the trees and the list of transitions of `ca21a/run.py`.

## Manual checks

`python3 agda/ca23d/run.py check` and `measure`, by hand in the shell of `agda/toolchain.nix`. `agda/ca23d/recorded/` has the measurements. No threshold for time or memory is in any check.

## Decisions, and what was rejected

**The credit is in the client, outside the standing (R3).** So the function that makes a new session can't make a new credit. A credit kept with the session is the faulty client of `Compared`.

**Moves are allowed during a replay.** The review offers another way: defer them until the check is done. That bounds the work too, but a caller that finds one store too slow would have to wait for it.

**The charge is the reported number, and not the allowance (R4).** With the allowance, a generous last call would use up the credit for nothing. `Controls.huge` allows 10^30 and is charged 9.

**Pages aren't charged.** They are new work, limited by the quota of each request. With one credit for both, a long session would lose the right to come back.

**A refusal carries its evidence (R6).** `Fits` could hold only `N < T` for a refused client. It holds the finished session too, since the brief asks for a demonstrated overrun.

**`Fits` is computed from the standing, and isn't an indexed type.** Matching on an indexed one relies on the injectivity of `replaying`, which Cubical Agda doesn't support yet.

**How far a call gets is derived from CA20J's theorems on histories** (`real`, `same-spent`), in `call-at`, instead of a new induction over the search machine. So nothing here opens the machine.

**A move from a ready client isn't refused when the credit is too small.** The brief asks for abandonment as an event. The report recommends that the caller compare the two numbers.

## Left open

Whether the shared session should have such a limit (Tim's decision, not proposed now). A credit that can be increased. A limit across clients.
