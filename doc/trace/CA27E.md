# Step CA27E: extend a partial result to full rows (27 December)

Source: `doc/TASK-AGDA-CA27.md`, CA27E (PR 1016). Report `doc/reports/REPORT-CA27E.md`. Starting commit `d4b040b4e08da41f331411834f5893cb8300a5ec`. New files only, under `agda/clients/CA27E/`, `agda/test/refused/CA27E/` and `agda/ca27e/`, and `agda/caf3/inventory/CA27E.tsv`. It imports landed modules only: CA12D (support), CA13H, CA15B, CA15C, CA15D, CA18H, CA21J, CA23F (support), CA24K and the shared core. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. The fibres of CA24K's projection | `Extend.extensions`, `rows-with` | `extensions-exact`; engines `l`, `b` in `recorded.txt` |
| R2. Extend one attainable tuple, by one Boolean for each hidden free class | `Extend.hidden`, `extension` | `full-row`, `shows-tuple`; `negative`, `repeated` |
| R3. Both inverse laws, against full satisfying rows | `Extend.choices` | `bits-back`, `row-back`; `different`; engine `i` in `recorded.txt` |
| R4. Negative signs | `Extend.by-sign`, `with-value` | `negative`, `two-signs`; `SignForgotten` refused; engine `x` in `recorded.txt` |
| R5. A repeated selection, an empty one, conflicting literals | `Extend.rows-with`, `hidden-classes` | `repeated`, `nothing-selected`, `conflicting`, `not-shown`, `shown-test`; `ImpossibleTuple` refused |
| R6. Extensions counted apart from the different tuples | `Extend.hidden-classes` | `extensions-size`, `all-rows`; `two-numbers`; `TuplesForRows` refused; engine `n` |
| R7. Where a weight that isn't uniform breaks uniform sampling | `Exact.weight-of`, `Controls.Fair` | `equal-weights`; `by-hidden-unfair`, `weights`; `WeightsIgnored` refused |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA27E/{Extend,Exact,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA27E/Program` | Executable support | `--safe --cubical-compatible` | Characters, strings |
| `ca27e/Main` | Isolated driver | `--cubical-compatible`, one postulate for input and output | IO |
| `test/refused/CA27E/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**The recursion is CA24K's (R1, R6).** `hidden` goes through the store as `classes` does, and counts exactly the free names that `classes` leaves out. So `all-rows` needs no second account of the store. A separate analysis of the conditions would have to be proved equal to it.

**The bit of a seen name is read from the first coordinate that depends on it, before the older names are known (R2, R4).** A form speaks of one name only, so the bit is the coordinate's, turned by its sign. The other coordinates of that name are then turned to what they would show if it were false, which is CA24K's own step.

**An extension is defined for every tuple, and needs no proof that the tuple is attainable (R2, R5).** It is then always a satisfying row, and `shown-test` makes it a test: the tuple is attainable exactly if one extension shows it. A function that asks for a proof couldn't be run on a tuple that comes from outside.

**The laws speak of rows, and not of pairs of a row and its proofs (R3).** A condition that two names differ is a function, and two proofs of it aren't equal without another axiom. Equal rows are what a caller can see.

**The hidden bits are a `Val` of their own (R2).** Its type has the number in it, so too few or too many bits aren't accepted.
