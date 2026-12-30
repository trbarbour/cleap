# Step CA36O: a limit on the steps of a policy (30 December)

Source: the brief CA36O in `doc/TASK-AGDA-CA36.md` (#1571), over CA35O (#1539). Base `001d878051e87f7514eb0b44309bd2989dde4260`. Report `doc/reports/REPORT-CA36O.md`. New files only: `agda/clients/CA36O/`, `agda/test/refused/CA36O/`, `agda/ca36o/`, `agda/caf3/inventory/CA36O.tsv`, the report and this file.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. A small executable policy language for CA35O | `Language.exec`, `call` | `Steps.checkable-is`; `run.py check`, part 1 |
| R2. A step allowance and a separate exhausted outcome | `Language.undecided`, `Stepped.undecided-after_at____` | `Controls.to-count`, `stops-itself`; `UndecidedAsNone` refused |
| R3. Preservation with sufficient credit | | `Right.enough`, `as-before`; `run.py check`, part 2 |
| R4. The prefix guarantee with too little | | `Right.goes-on`, `prefix`, `first-rows`; `Controls.one-step-less`; `OneStepLess` refused; `run.py check`, part 2 |
| R5. A last policy call without a command is accounted for | `Stepped.stops`, `in-vain` | `Right.accounts`: `calls-are`, `one-in-vain`; `Controls.third-call`, `two-calls`, `no-command-at-all` |
| R6. An expensive policy that issues one small grant | `Language.slow` | `Steps.slow-takes`; `Controls.three-calls` |
| R7. Grant + 1 versus grant + 2 looks | | `Controls.three-calls`, `grant-and-one`; `GrantAndOne` refused |
| R8. A late invalid flag | | `Controls.late-flag`, `late-flag-less`; `run.py check`, parts 2 and 3 |
| R9. Producer work and comparisons are accounted for separately | `Took.compared` | `Right.few-compared`; `run.py check`, part 3, for the reader's comparisons and the work of whoever answers |
| R10. Closed proofs in a leaf module that is still checked | `Controls` | in `ca36o/roots.txt` and the inventory; a broken copy was refused |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA36O/{Language,Steps,Stepped,Right,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA36O/Program` | Executable support | `--safe --cubical-compatible` | Characters and strings, and those of `CA35O.Program` |
| `ca36o/Main` | Driver | `--cubical-compatible` | Input and output, its only postulate |
| `test/refused/CA36O/*` | Refused, outside both | The core's | None |

`Language` and `Stepped` import no proof of this step.

## Manual checks

`python3 agda/ca36o/run.py check` and `measure`, by hand in the shell of `agda/toolchain.nix`. `agda/ca36o/recorded/` has the measurements. No time is a threshold.

## Decisions, and what was rejected

**Programs, and not Agda functions with a cost beside them (R1).** A function can state any cost for itself. For a program the steps are what `exec` does. Loops are there so that running out is a real case.

**`undecided` is a constructor of its own (R2).** CA35O's policy could have granted 0 instead. Then a reader that stops because its policy ran out can't be told from one whose policy wanted to stop.

**One allowance for all calls (R2),** as for CA35O's work, and not one for each call. An allowance for each call is `limited`, which the theorems use for the comparison.

**A machine with a list of blocks (R1).** `exec` calls itself on one step less, so Agda sees that it ends, and loops need no proof of their own.

**Steps don't come back when a page passes (R5).** The looks come back in CA35O so that right pages of any number can be read. The number of calls has a limit already, the commands.

**The program doesn't see the length of a page that passed (R9).** To measure it would be work outside of the steps.

## Left open

A limit on the size of numbers. A strict count of the comparisons.
