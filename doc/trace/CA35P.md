# Step CA35P: a given amount is left out of the search for keys (30 December)

Source: `doc/TASK-AGDA-CA35.md`, CA35P (PR 1507). Starting commit `7e6261fac493e606c37f0c6597398a549b8a5fa4` (PR 1505), which has CA34P. Report `doc/reports/REPORT-CA35P.md`. New files only, under `agda/clients/CA35P/`, `agda/test/refused/CA35P/` and `agda/ca35p/`, with their lines in `agda/caf3/inventory/CA35P.tsv`. No earlier study, shared module, generator, `check.sh`, CI or pin is changed.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A private copy of the installed route | `Skip.ask-quick`, `Skip.ask`, with the types of CA19F.Client and one argument more | Agda |
| A target with evidence of `numᴸ n` contributes no keys | `Right.numeral-has-none`, `still-there` | Agda |
| Only that traversal is skipped | `Skip.keys-but`; `Right.nothing-lost` | Agda; counts in `recorded.txt` |
| Key order | `Right.same-list`, `same-as-defined` | Agda |
| Quick status and final outcome | `Right.same-quick`, `same-outcome`, and what follows for the ordinary search | Agda; 49,012 requests in `recorded.txt` |
| The existing path for computed values | `Amount.computed` | Agda, by `refl`; 2,025 requests |
| No package, zero, a genuine computed target | `Controls.no-package`, `paid`, `told`, `worked-out`, `open-amount` | Agda; `recorded.txt` |
| Large amounts on small draws | `Controls.too-much`; amounts up to 10^30 | Agda; `recorded.txt`, `measured.txt` |
| Route, gathering and full calls compared | Ways `O`, `P`, `I`, `J`, `c`, `N`, `T`, `u`, `U` of `Program` | `measured.txt` |
| A bounded slow baseline | The landed ways end at 10^7; 300 s and 4 GB for each run | `run.py` |
| Large targets apart from large bounds of draws | The cases "3 due, a draw up to" | `measured.txt`; report, section 4 |
| A smallest negative control and a passing neighbour | Two refused files, each with `neighbour` | Agda |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA35P/{Skip,Right,Controls}` | Verified core | None |
| `clients/CA35P/Program` | Executable support | `Char`, `String` for requests; `Agda.Builtin.Strict` as in CA34P's program |
| `ca35p/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA35P/*` | Refused | None |

## Decisions, and what was rejected

**The amount is found by its variable, not by its value.** The package names the variable, and `at-end` follows it through the draws. Comparing values would read them.

**The equation is between lists.** All that the client does with the keys comes after the list, so no proof about the solver was needed.

**Only the amount is left out.** Bounds given as numbers have no keys either. But a draw has at least as many constructors as its bound, so there is little to gain, and the caller would need a proof for each argument.

**The point of the test is an argument of the new functions.** As a local definition it was made twice in the compiled program.

## Left open

Whether the installed client gets this. That is Tim's decision.
