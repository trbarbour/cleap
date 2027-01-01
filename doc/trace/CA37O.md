# Step CA37O: a largest number for a policy (31 December)

Source: the brief CA37O in `doc/TASK-AGDA-CA37.md` (#1637), over CA36O (#1594). Base `d9903a84b871aaf2d4d1d959928b16f54725d6b1`. Report `doc/reports/REPORT-CA37O.md`. New files only: `agda/clients/CA37O/`, `agda/test/refused/CA37O/`, `agda/ca37o/`, `agda/caf3/inventory/CA37O.tsv`, the report and this file.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. An explicit maximum numeral size for CA36O's interpreter | `Bounded.Run`, `call` | `Costs.all-small`, `small-grant`; `run.py check`, part 1 |
| R2. An accounting model for comparisons and arithmetic | `Bounded.Operation`, `counted` | `Costs.counts-are`, `few`, `cost-is`; `Right.accounts`; `run.py check`, parts 1 and 3 |
| R3. Check before constructing oversized values | `Bounded.result`, `read` | `Costs.all-small`; `Controls.refused-sum` |
| R4. Numeric refusal, undecided and a real zero grant are different | `Bounded.Outcome`, `Reader.too-large-after_at` | `Controls.three-ends`; `TooLargeAsNone` and `TooLargeAsUndecided` refused |
| R5. Preservation with sufficient limits | | `Against.agrees`, `never`; `Right.as-before`; `run.py check`, parts 1 and 2 |
| R6. Prefix safety otherwise | | `Right.goes-on`, `prefix`, `first-rows`; `Controls.one-less`; `OneLess` refused; `run.py check`, part 2 |
| R7. A large input | | `Controls.large-input`, `large-numeral`; `run.py check`, part 1 |
| R8. A small input that grows | | `Controls.grows`, `each-step` |
| R9. A last policy call | `Reader.run-with` | `Controls.last-call`; `run.py check`, part 2 |
| R10. A one-step shortfall | | `Controls.steps-besides`, `one-step-less` |
| R11. What parsing and the page producer can still cost | | Report, section 6; `run.py measure` |
| R12. Closed proofs in a leaf module that is still checked | `Controls` | in `ca37o/roots.txt` and the inventory; a broken copy was refused |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA37O/{Bounded,Costs,Against,Reader,Right,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA37O/Program` | Executable support | `--safe --cubical-compatible` | Characters and strings, and those of `CA36O.Program` |
| `ca37o/Main` | Driver | `--cubical-compatible` | Input and output, its only postulate |
| `test/refused/CA37O/*` | Refused, outside both | The core's | None |

`Bounded` and `Reader` import no proof of this step.

## Manual checks

`python3 agda/ca37o/run.py check` and `measure`, by hand in the shell of `agda/toolchain.nix`. `agda/ca37o/recorded/` has the measurements. No time is a threshold.

## Decisions, and what was rejected

**The same M for all numbers (R1),** and not one for the program and one for the inputs. A program can take a large input apart only after it has read it, and that is the operation to be bounded.

**The check of a sum is M - m < n (R3).** To add first and compare then makes a number of up to 2M. That costs hardly more, but "no number above M is made" would be false.

**Numerals and inputs are checked at each use (R3),** and not once at the start. So a large input that nobody reads refuses nothing. The price is one comparison for each use.

**`too-large` keeps the steps that are left (R4).** They say how far the program came, and the account of steps stays exact.

**What is kept of the operations is a parameter (R2).** One interpreter serves the client, which counts, and the proofs, which list operations with their numbers. A second interpreter with a list would need a proof that both do the same, too, and more of it.

**Counts are worked out at each test (R2),** by a choice with two equal branches. With lazy counts 518 MB were live. `Agda.Builtin.Strict` isn't allowed in the core.

## Left open

A limit on the length of a program's text. The same way to count in CA36O's client.
