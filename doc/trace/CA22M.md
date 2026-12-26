# Step CA22M: a counted client that begins again on either store (26 December)

Source: the brief CA22M in `doc/TASK-AGDA-CA22.md` (PR 753), after CA21A (PR 731), CA21B (748), CA21C (741) and CA21D (743). Base `768da08115ddf1784b9982a71c1fa44fc60bc8d9`, the first `main` that has all four. Report `doc/reports/REPORT-CA22M.md`. New files only: `agda/clients/CA22M/`, `agda/test/refused/CA22M/`, `agda/ca22m/`, `agda/caf3/inventory/CA22M.tsv`, the report and this page. It imports landed modules only.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. Counted requests on both stores, summed into one number | `Client.turned`, over CA21A's `more-counted-in` | `Exact.as-read`: each number is the list's `used-by`, added up |
| R2. A number from outside is checked in bounded calls | The event `allow w` | `Exact.in-parts`, `overrun-in-parts`; `run.py check`, part 4 |
| R3. The store may change at a restart | The event `move-to h` | `Exact.as-read`, whose right side has no store |
| R4. The following pages are equal | `Client.show-all` | `Exact.as-read`, `after-history`, for every list of events |
| R5. Equal origin positions | | `Exact.holds`, `same-origins`; `Controls.one-origin` |
| R6. An exhausted replay isn't an invalid overrun | `there` and then `exhausted`, against `no-such-number` | `Controls.at-the-end`; `EndRefused` and `OverrunTaken` refused; `Exact.overrun`, `no-page` |
| R7. All four pairs of stores, a restart from process to process | `Program` | `run.py check`, parts 1 and 2 |
| R8. Duplicate results | The trees c and `pairs` | `Controls.each-page`, `since-restart`; the way f in `run.py` |
| R9. One call against an interrupted check | The sizes in `run.py` | `Exact.in-parts`; `run.py check`, parts 1 and 4, and `measure` |
| R10. Transitions counted in the compiled caller | `Step`, a data type and no record | `run.py check`, part 4; the way b is found by it |
| R11. No proof in the executable | `Client` and `Program` import none | `run.py check`, part 3 |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA22M/{Client,Exact,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA22M/Program` | Executable support | `--safe --cubical-compatible` | Strings and characters, for reading and printing |
| `ca22m/Main` | Driver | `--cubical-compatible` | Input and output, its only postulate |
| `test/refused/CA22M/*` | Refused, outside both | The core's | None |

## Manual checks

`python3 agda/ca22m/run.py check` and `measure`, by hand in the shell of `agda/toolchain.nix`. No threshold for time or memory is in any check.

## Decisions, and what was rejected

**The check is made of public requests, not of CA21D's `continue` (R2, R3).** CA21D walks the list store's own transitions. A second such walk for the compressed store would need its proofs again. A counted request for as many answers as transitions is a bounded call on either store, and says how far it came.

**Events, and one theorem for all orders of them (R3, R4).** Theorems for "restart after a page", "switch while checking" and so on would each say less, and leave gaps between them.

**The reader that the client is compared with has no store, no replay and no refusal (R4).** So the theorem can't hold because both sides make the same mistake.

**The client's own number is checked like one from outside (R2).** One path is easier to trust than two. It costs one comparison for each call.

**`Step` is a data type (R10).** CA21A found that Agda takes a record apart where it is used, and runs the request again for each part.

## Left open

Which search a number belongs to: nothing here says it. Whether the shared session should report its transitions, which is Tim's decision.
