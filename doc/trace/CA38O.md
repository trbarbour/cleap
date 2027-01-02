# Step CA38O: a check of the input before any number is made of it (1 January)

Source: the brief CA38O in `doc/TASK-AGDA-CA38.md` (#1701), over CA37O (#1667). Base `ee6f58ca95016c5ff6ebb078d4919f7ee78657e3`. Report `doc/reports/REPORT-CA38O.md`. New files only: `agda/clients/CA38O/`, `agda/test/refused/CA38O/`, `agda/ca38o/`, `agda/caf3/inventory/CA38O.tsv`, the report and this file.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. An explicit limit for the length of the input, and one for digits | `Check.check` | `Right.is-plain`; `Means.means`, `only-one`; `run.py check`, part 1 |
| R2. Checked before each numeral is made, the limits themselves included | `Program.guarded`, `limits-of` | `Means.all-small`; `Lines.own-limits`, `limits`; `run.py check`, part 4 |
| R3. Accepted input keeps its meaning | `Program.passed` | `Lines.as-before`; `run.py check`, part 2 |
| R4. The order of malformed digits, size refusal, arithmetic refusal and undecided | `Check.ending`, `Program.passed` | `Means.Says`, `only-one`; `Lines.in-order`, `by-length`; `SizeFirst` refused |
| R5. A very long token of zeros | `Check.next-place` | `Lines.zeros-in-front`; `ZerosCount` refused; `run.py check`, part 3 |
| R6. A huge literal that nothing reads | | `Lines.unused`; `run.py check`, parts 3 and 4 |
| R7. The work before the first step of the policy | | `Means.looks-no-further`, `few`, `all-small`; `run.py check`, part 4, and `measure` |
| R8. What producers cost outside the model | | Report, section 6; `run.py measure` |
| R9. Closed proofs in a leaf module that is still checked | `Controls` | in `ca38o/roots.txt` and the inventory; a broken copy was refused |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA38O/{Check,Right,Means,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA38O/{Program,Lines}` | Executable support | `--safe --cubical-compatible` | Characters and strings, and those of `CA37O.Program` |
| `ca38o/Main` | Driver | `--cubical-compatible` | Input and output, its only postulate |
| `test/refused/CA38O/*` | Refused, outside both | The core's | None |

`Check` imports no proof of this step. It works on character codes, so the core needs no text.

## Manual checks

`python3 agda/ca38o/run.py check` and `measure`, by hand in the shell of `agda/toolchain.nix`. `agda/ca38o/recorded/` has the measurements. No time is a threshold.

## Decisions, and what was rejected

**A gate in front of CA37O's client, and not a new reader (R3).** The line goes on unchanged. So an accepted line has the same meaning by definition, whatever that client does with it. The price is that the line is gone through twice. A reader of our own would go through it once, and its agreement with the landed one could only be tested: the loop of `Asking.number` is a local function that no other module can name.

**Zeros in front are no digits (R5).** Then a numeral is refused exactly if its value is 10^D or more, and not because of how it is written. Their cost is bounded by the length of the line. To count them, as `CA21D.Reading.read` does, would be simpler, and would refuse 007 where 7 is accepted.

**Malformed before too many digits, in the whole line (R4).** `too-many-digits` then always means that larger limits help with reading. To stop at the first fault from the left would save a little work, and the answer would depend on the order of the numerals.

**Too long before everything else (R4).** Nothing behind the limit is looked at, so nothing can be said of it.

**The limits of the check come on a line of their own (R2).** They are for whoever runs the client, and not for the one who sends the line. Being numerals, they go through the same check, with 20 characters and 6 digits that are fixed in the program.

**A numeral that nothing reads is refused, too (R6).** Which numerals a policy reads is known only when it runs.

## Left open

That `Asking.number` gives the values which the proofs take from `CA21D.Reading` is tested, and not proved. To give its loop a name would need a change to `Asking`.
