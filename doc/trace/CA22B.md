# Step CA22B: the header of a stored place (26 December)

Source: the brief CA22B in `doc/TASK-AGDA-CA22.md`. Base `cf83846ae29528ce7e2e739ab03a8aba67974fe8`. Report `doc/reports/REPORT-CA22B.md`. New files only: `agda/clients/CA22B/`, `agda/test/refused/CA22B/`, `agda/ca22b/`, `agda/caf3/inventory/CA22B.tsv`, the report and this page. It imports landed modules only.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. A first-order mark with query tag, inputs, order, version, first limit and T | `Header.Mark`, `Query` | The types; `Controls.by-hand` |
| R2. An encoding without ambiguity, and its inverse | `Text.write`, `Header.encode`, `decode` | `Right.decoded`, `only-its-text`, `no-longer` |
| R3. Malformed, trailing or mismatched data is refused before search | `Header.admit`, which knows no tree | `Right.cut-off`, `continued`, `foreign`; `Reopen.before-search`; GHC's count in `run.py`, part 4 |
| R4. An accepted T goes to `CA20J.resume` | `Reopen.reopen` | `Reopen.stored`, `in-range`, `beyond` |
| R5. The caller's query is explicit | The argument of `admit` and `reopen`, and the type `Opened (Answer q)` | `Right.own`, `only-own`; `Swapped`, `OtherAnswers` refused |
| R6. Swapped bounds, coincident empty outputs, wrong version, zero, last, one past | `Controls` | By computing; the second implementation in `run.py` |
| R7. Another T in range is accepted; range, identity and provenance apart | `Reopen.no-judge`, `accepted-is`, `Controls.changed-to-5` | The proofs |
| R8. A faulty variant that is detected | `Controls.nameless`, `lenient` | `swap-is-missed`, `lenient-takes-more`; `Trailing` refused |
| R9. No shared format decision | New files only | Left to Tim, report section 8 |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA22B/{Text,Header,Right}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA22B/{Reopen,Controls}` | Verified core | `--safe --cubical-compatible` | Reflection, through the generated programs of CA10F and CA11H, as in earlier steps |
| `clients/CA22B/Program` | Executable support | `--safe --cubical-compatible` | Characters and strings, and those of `CA10F.Program` |
| `ca22b/Main` | Driver | `--cubical-compatible` | Input and output, its only postulate |
| `test/refused/CA22B/*` | Refused, outside both | The core's | None |

No module declares a primitive or binds a builtin.

## Manual checks

`python3 agda/ca22b/run.py`, by hand in the shell of `agda/toolchain.nix`. Nothing is timed.

## Decisions, and what was rejected

**Names of queries, not trees (R1).** A tree can be large, and two queries can have the same tree. A name with its inputs is short, and it is what the caller means. The cost is that a changed program keeps its name, so the version has to change with it.

**An end after each number, and not a separator between them (R2).** With separators `1.12` cut short is `1.1`, another valid list. With ends a cut always shows.

**Write again and compare (R2).** The alternative is a strict parser with its own proof about leading zeros and remains. Comparing costs one more walk along a short text and makes `only-its-text` immediate.

**`admit` returns numbers, not a session (R3).** So its type shows that no search takes part. `before-search` says the same for all trees at once.

**The caller names the query (R5).** A text could name the query to run. Then swapped bounds would never be noticed, and the type of the answers would depend on the text.

**A refusal has a reason.** Five of them, and `out-of-range` apart, since only that one needs the search.

**The compiled client includes the proofs in `CA20J.Checkpoint`.** CA20I and CA21D copy `resume` to avoid that. Here nothing is timed, and it is worth more to run the very function that is proved.

## Left open

Names for an open set of queries. Whether a stored format is adopted.
