# Step CA33O: a next page whose length depends on the last reply (29 December)

Source: the brief CA33O in `doc/TASK-AGDA-CA33.md` (#1378), over CA32O (#1344), CA31O and CA29O. Base `5a3df3da925f27308e7ec899c02aec2e32423e3e`. Report `doc/reports/REPORT-CA33O.md`. New files only: `agda/clients/CA33O/`, `agda/test/refused/CA33O/`, `agda/ca33o/`, `agda/caf3/inventory/CA33O.tsv`, the report and this file.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. The next grant depends on the last checked reply | `Adaptive.Policy`, a function of `Last` | `Controls.twice-as-many`, `finds-out`; `run.py check`, part 1 |
| R2. A finite credit of commands | `Adaptive.run`, by recursion on the commands | Agda's termination check; `Right.accounts` (`commands`) |
| R3. The checked prefix stays on refusal | `run-with` keeps the state when a page is refused | `Right.accounts` (`rows`, `so`); `Controls.for-ever`, `told-once` |
| R4. A positive step that is accepted advances, at a fixed fuel | | `Right.gets-further`, `few-pass`, `gets-all` |
| R5. Each transcript, and the list of the realised grants | `realised`, `as-listed` | `Right.realises`; `run.py check`, part 1, with CA32O's client |
| R6. Zero stops | the end `no-grant` | `Controls.zero-stops`; `ZeroGrant` refused |
| R7. A grant changed after a short page | `halving` | `Controls.finds-out`, `short-last`; `run.py check`, part 1 |
| R8. An altered flag | | `Controls.for-ever`, `told-once`, `asks-for-two`; `AlteredFlag` refused |
| R9. A policy that would retry for ever | `insisting` | `Right.for-ever`; `Controls.for-ever`; `run.py check`, parts 1 and 2 |
| R10. The end of the rows, and the end of the search | `Standing`, `standing` | `Right.none-ever-is`; `Controls.two-things`, `more-later`; `EndOfRows` refused |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA33O/{Adaptive,Right,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA33O/Program` | Executable support | `--safe --cubical-compatible` | Characters and strings |
| `ca33o/Main` | Driver | `--cubical-compatible` | Input and output, its only postulate |
| `test/refused/CA33O/*` | Refused, outside both | The core's | None |

`Adaptive` imports CA29O's `Page`, CA31O's `Sequence` and CA32O's `Schedule` as they are, and no proof. `Right` uses CA31O's `Sequences` and, for `none-ever-is`, CA13D's `covered`.

## Manual checks

`python3 agda/ca33o/run.py check` and `measure`, by hand in the shell of `agda/toolchain.nix`. `agda/ca33o/recorded/` has the measurements. No time is a threshold.

## Decisions, and what was rejected

**The credit counts questions, and not pages that pass (R2, R9).** Pages that pass are bounded by the rows anyway. If refusals were free, a policy that asks again would never end.

**The policy is any function, without a premise (R1).** One could demand that it stops after some refusals, or that its grants are positive. The credit makes the first unneeded, and 0 is the way to stop. Only `gets-all` and `for-ever` need a premise, and state it.

**A refusal goes back to the policy (R3, R7).** CA32O's reader ends there. Here the policy hears the reason and the grant, since that is how it learns that a page was too long for someone. The refused page itself isn't handed on: nothing in it is checked.

**Whether rows are left is looked at first, then the grant, then the commands (R6, R10).** So the last row is told as such even with no command left, and a policy that would stop anyway isn't said to lack commands.

**Whoever answers knows the commands that are left (R8).** Otherwise the same question would always get the same page, and asking again could never help. The theorems hold for all of them.

**One induction for all theorems about any answers.** `always` says what has to be shown for each end and each command. `accounts`, `realises` and `few-pass` are three uses.

## Left open

Rows that come in between when the fuel grows inside a sequence. A limit on the work in refused pages, beside the one on their number.
