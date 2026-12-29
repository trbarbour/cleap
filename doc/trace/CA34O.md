# Step CA34O: a policy of next lengths with budgets of commands, rows and refusals (29 December)

Source: the brief CA34O in `doc/TASK-AGDA-CA34.md` (#1439), over CA33O (#1410), CA32O, CA31O and CA29O. Base `792233c37b65f754441c27bf58c994f6867b4e09`. Report `doc/reports/REPORT-CA34O.md`. New files only: `agda/clients/CA34O/`, `agda/test/refused/CA34O/`, `agda/ca34o/`, `agda/caf3/inventory/CA34O.tsv`, the report and this file.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. CA33O's policy knows the commands and rows that are left | `Budgeted.Policy`, a function of `Budget` and CA33O's `Last` | `Controls.keeps-one`, `one-left`; `run.py check`, part 1 |
| R2. Positive grants are bounded | the grant is cut to the rows that are left, and a page that passes spends it | `Right.accounts` (`positive`, `by-rows`); `Controls.is-cut`; `GrantTooLarge` refused |
| R3. Rejected attempts are bounded, apart from the grants | a refused page spends one refusal and no row | `Right.accounts` (`by-refusals`, `in-vain`), `for-ever`; `Controls.again-and-again`, `told-once`; `RefusalSpent` refused |
| R4. Each checked prefix agrees with the reference at the same fuel | | `Right.agrees`, `each-prefix`, `accounts` (`prefix`, `so`), `realises`; `run.py check`, part 1 |
| R5. A refusal discards no earlier row | `run-with` keeps the state when a page is refused | `Right.stays`, `each-prefix`; `Controls.again-and-again` |
| R6. No commands | the end `no-command` | `Controls.no-commands`, `at-the-last` |
| R7. Repeated refusals | the end `no-refusal` | `Right.for-ever`; `Controls.again-and-again`, `or-by-commands`; `run.py check`, part 2 |
| R8. A final grant that is too large | `smaller` in `run-by` | `Controls.is-cut`, `one-left`, `short-last`; `run.py check`, parts 1 and 2 |
| R9. `none-yet` and `none-ever` | CA33O's `standing` | `Right.none-ever-is`; `Controls.two-things`, `one-row-less`, `more-later`; `SearchOver` refused |
| R10. What a policy costs outside the budgets is stated | the report, sections 5 and 6 | `run.py check`, part 2: GHC's counts of questions to the policy and of its own steps |
| R11. CA33O's reader is a special case | `blind`, `forget` | `Right.as-before`; `Controls.as-in-CA33O`; `run.py check`, part 1, with CA33O's client |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA34O/{Budgeted,Right,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA34O/Program` | Executable support | `--safe --cubical-compatible` | Characters and strings |
| `ca34o/Main` | Driver | `--cubical-compatible` | Input and output, its only postulate |
| `test/refused/CA34O/*` | Refused, outside both | The core's | None |

`Budgeted` imports CA29O's `Page`, CA31O's `Sequence` and CA33O's `Adaptive` as they are, and no proof. `Right` uses CA31O's `Sequences` and CA33O's `none-ever-is`.

## Manual checks

`python3 agda/ca34o/run.py check` and `measure`, by hand in the shell of `agda/toolchain.nix`. `agda/ca34o/recorded/` has the measurements. No time is a threshold.

## Decisions, and what was rejected

**Three budgets, and not two (R2, R3).** The commands count all questions, so with commands and rows alone a run of refusals could use up the commands meant for pages that pass. With a budget of their own, refusals can be few while commands are many.

**A refused page spends no row (R3, R5).** If it did, a lie told once could cost all rows. So the rows that are *checked* in vain are bounded by refusals × rows, and not by the rows (`in-vain`).

**A grant is what is spent, and not the rows that came (R2).** Both agree but for the last page, after which nothing is asked. So the sum of the grants is known before the page is.

**A grant that is too large is cut, and not refused (R8).** The policy may see the budget, but need not. If too large a grant ended the sequence, rows that are paid for wouldn't come, and CA33O's policies would need a change.

**A refusal must be left before a page is asked for (R3, R7).** The page may be wrong. The other way would be to ask, and to find that the refusal can't be paid for. The cost is that somebody who is always right is still given one refusal, which stays unspent.

**Looked at in this order: further rows, the policy, commands, refusals, rows (R6, R9).** As in CA33O, the last row is told as such with nothing left, and a policy that would stop isn't said to lack anything. If two budgets are used up at once, the first of them is named. The end shows what is left of each.

**The policy's own time isn't bounded (R10).** It is a function, and all that is known is how often it is asked: once for each command used, and once more at most.

## Left open

A bound on the policy's own steps, which would need policies written as data. The time that whoever answers takes. More fuel inside a sequence.
