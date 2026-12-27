# Step CA28G: powers of two with one recursive result (27 December)

Source: `doc/TASK-AGDA-CA28.md`, CA28G (PR 1037). Report `doc/reports/REPORT-CA28G.md`. Starting commit `97e32c45029ef6f557a0a1bfd7aba11d6c3c99ad`. New files only, under `agda/clients/CA28G/`, `agda/test/refused/CA28G/` and `agda/ca28g/`, and `agda/caf3/inventory/CA28G.tsv`. It imports landed modules only: CA12D, CA13D, CA13H, CA14C, CA15B, CA15C, CA19D, CA21J, CA23F, CA24K, CA27F and the shared core, and `run.py` uses `agda/ca23f/run.py`. `check.sh`, CI and the pin are unchanged. A second change, on PR 1141's, edits `agda/clients/CA15B/Count.agda` (`twice^` only) and compares with the former definition in `CA28G/Before.agda`.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. A private replacement for `twice^` with one recursive result and an addition | CA27F's `power-of`, through `Once` | `once-each`; the generated code in `recorded.txt` |
| R2. Equality for every exponent | `Exact.same-power` | The same; `TwoIsAdded` refused |
| R3. Its use inside CA24K's count | `Once.most-tuples-once` | `same-number`, `at-most-once`, `complete-once` |
| R4. The checker and the compiled program measured apart, with a time limit | `ca28g/run.py checker` and `compiled` | `checker.txt`, `compiled.txt` |
| R5. No giant numbers in the repository | `run.py` makes the checker's files in a temporary directory; `unconstrained` and `large` are products | The files |
| R6. Zero, a contradictory block, many names without a condition | The controls | `small`, `no-class`, `contradictory`, `unconstrained`; `ContradictionIsOne` refused |
| R7. Is the recursive call shared in the code? | `run.py`, which reads the generated functions and counts their calls | `recorded.txt`; `as-many-as-the-number`; `TwoCallsAreOne` refused |
| R8. The shared `twice^` with one call, equal to the former one, with no other shared file changed (coordinator, 27 December) | CA15B's `twice^`; `Before` | `same-before`, `same-number-before`; `shared-too`; `recorded.txt`; the whole check |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA28G/{Before,Once,Exact,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA28G/Program` | Executable support | `--safe --cubical-compatible` | Characters, strings |
| `ca28g/Main` | Isolated driver | `--cubical-compatible`, one postulate for input and output | IO |
| `test/refused/CA28G/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**CA27F's `power-of` is used, and no third power is written (R1).** CA26D has `double^`, which multiplies by 2, and CA27F has `power-of`, which adds. The brief asks for the addition. Another copy would need the same proof once more.

**The count is stated again, and CA24K isn't changed (R3).** CA24K had landed. The theorems are carried over by the equality of the two numbers, so none is proved a second time.

**The calls are read from the generated code and counted at run time (R7).** The definitions alone don't say what GHC shares, and the times alone don't say why they grow.

**CA15B's `twice^` is changed after all, and by itself (R8).** The first version of this step only proposed it. The new line unfolds to the old one, so no user changes. To replace it by `power-of` everywhere would edit every user, and CA15B can't import CA27F, which builds on it.
