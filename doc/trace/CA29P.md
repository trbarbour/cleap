# Step CA29P: a comparison of numbers that doesn't count down (27 December)

Source: `doc/TASK-AGDA-CA29.md`, CA29P (PR 1148), and Tim's request of 27 December, 14:19 UTC. Starting commit `b19ded70933e805712f383c5b68402905aaaf960`. Report `doc/reports/REPORT-CA29P.md`. New files only, under `agda/clients/CA29P/`, `agda/test/refused/CA29P/` and `agda/ca29p/`, with their lines in `agda/caf3/inventory/CA29P.tsv`. Shared modules, earlier studies, the generator, `check.sh`, CI and the pin are unchanged. No other CA29 step is imported.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A private replacement with the same Boolean result | `Recognise.which` with `_==_` | `Right.builtin-agrees`, Agda, for all numbers |
| The full recogniser compared, on valid and forged rows | `Right.which-right` | Agda, for all lists; 2,928 small lists in `recorded.txt` |
| Late failure | `Controls.forged`; refused `LastRowForged`; the case "the last one wrong" | `refl`; Agda's error; `table.txt` |
| Generated calls | The report's section 4; `counted` in `run.py` | `recorded.txt`, against predicted numbers |
| Bit size told from numeric value | `Work.right-rows`, `which-most`; 101 rows with numbers up to 10^30 | Agda; `table.txt` |
| The original with a timeout, a fast comparison, direct recomputation | Engines `o`, `f`, `d` and `r` of `Program` | `table.txt` |
| Shared code untouched | New files only | The diff |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA29P/{Recognise,Right,Work,Controls}` | Verified core | None |
| `clients/CA29P/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca29p/Main` | Outside both, input and output | Its postulate `each-line` |
| `test/refused/CA29P/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**The builtin, and not CA28T's two tests.** CA28T's comparison was at hand with its proofs. The builtin has the equations of `_is_` itself, so its proof is shorter, and it takes one test in place of two. Both were proved and measured.

**The comparison as an argument of the recogniser.** So one theorem covers both replacements, and a wrong one is refused.

**The cost by the recursion, and not by CA13D's record of operations.** CA27L's comparison has no operations in that record, only calls of itself.

## Left open

The change to CA27L itself. A recogniser that tests x + y = t row by row, without making the line.
