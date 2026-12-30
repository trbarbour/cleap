# Step CA35O: a limit on the work of checking refused pages (30 December)

Source: the brief CA35O in `doc/TASK-AGDA-CA35.md` (#1507), over CA34O (#1476), CA33O and CA29O. Base `7e6261fac493e606c37f0c6597398a549b8a5fa4`. Report `doc/reports/REPORT-CA35O.md`. New files only: `agda/clients/CA35O/`, `agda/test/refused/CA35O/`, `agda/ca35o/`, `agda/caf3/inventory/CA35O.tsv`, the report and this file.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. A limit of its own on the work for the rows of refused replies | `Metered.run`, its argument W | `Right.accounts` (`by-work`), `few-looks`; `run.py check`, part 1 |
| R2. A row is paid for before it is forced | `Meter.look`, `only-length`: the unit is taken first | `Cost.unseen`; `Controls.overlong-unseen`; `run.py check`, part 2 (rows made by the other side) |
| R3. The look-ahead is included | `Meter.look-ahead` | `Cost.right-costs`; `Controls.unit-by-unit`, `wrong-early`; `FreeLookAhead` refused; `run.py check`, part 2 |
| R4. The check itself is CA29O's | | `Cost.with-enough`, `with-less` |
| R5. When the work is out, the last verified prefix and all other budgets stay | the end `unfinished` | `Right.accounts`, `each-prefix`, `stays`, `goes-on`; `HalfPage` refused; `run.py check`, part 1 (task r) |
| R6. One wrong final flag after the other | | `Cost.flag-costs`; `Controls.again-and-again`, `in-the-middle`, `six-or-five`; `ThirdRefusal` refused |
| R7. An overlong answer | | `Cost.at-most`; `Controls.overlong`, `overlong-and-wrong`; `run.py check`, part 2 |
| R8. A valid short last page | | `Controls.short-last`, `short-last-unfinished`; `Right.all-or-spent` |
| R9. No work for checks | the ends `no-work` and `not-checked` | `Controls.no-work-at-all`, `two-units` |
| R10. The costs of the policy and of the producer, apart | | the report, section 6 |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA35O/{Meter,Cost,Metered,Right,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA35O/Program` | Executable support | `--safe --cubical-compatible` | Characters and strings, and those of `CA34O.Program` |
| `ca35o/Main` | Driver | `--cubical-compatible` | Input and output, its only postulate |
| `test/refused/CA35O/*` | Refused, outside both | The core's | None |

`Meter` and `Metered` import no proof. CA34O's budget, its policies and its reader are used as they are.

## Manual checks

`python3 agda/ca35o/run.py check` and `measure`, by hand in the shell of `agda/toolchain.nix`. `agda/ca35o/recorded/` has the measurements. No time is a threshold.

## Decisions, and what was rejected

**A page that passes gets its payment back (R1).** Whether a page will be refused isn't known when its rows are looked at, so every page has to pay first. Without the return, right pages would use up what is for wrong ones, and that is what CA34O's budgets avoid for each other. The looks at right pages are bounded by their grants, which the budget of rows pays.

**The rows are read once (R2, R4).** `verdict` goes through the list twice, first for its length. To charge both would double the cost, and to charge one would leave the other free. The reasons stay in `verdict`'s order: after a wrong row the list is still followed, unread, to see if it is too long.

**The unit is a place of the list, and not a row (R2, R3).** So the end of the list and the first row too many cost one, too. Otherwise an endless list of empty pages, or the step that finds that a page is too long, would be free.

**Running out in the middle of a page is an end, and not a refusal (R5).** Nothing is known of that page. The command is used, since the page was asked for. No refusal is taken, and what was looked at is reported.

**The reader ends there.** With no work left no page can pass, whatever the policy would ask for.

**The reader doesn't cut a grant to what can be checked.** It could, and then no check would stop in the middle. But then a page that is short because it is the last would need units that it doesn't use. `affordable` makes such a policy from any other, and `no-halves` proves it.

## Left open

A limit on the policy's own steps, and one on the work of whoever answers.
