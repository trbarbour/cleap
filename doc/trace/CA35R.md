# Step CA35R: four blocks that share nothing, though each three of them do (30 December)

Source: `doc/TASK-AGDA-CA35.md`, CA35R (PR 1507). Starting commit `846e85ef02c25b8d459e6995ec02a05f7ff2c82a` (PR 1544), which has CA35D and CA35E. Report `doc/reports/REPORT-CA35R.md`. New files only, under `agda/clients/CA35R/`, `agda/test/refused/CA35R/` and `agda/ca35r/`, with their lines in `agda/caf3/inventory/CA35R.tsv`. No earlier study, shared module, generator, `check.sh`, CI or pin is changed.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Verified cycle obstructions in the static certificate for quadruples | `Quadruples.Entry`, `unexcused`, `verdict` | `Right.verdict-right`, `excused` |
| Even where all triples are inhabited | `Controls.number-now` | Agda, by `refl`; 1,195 families in `recorded.txt` |
| Certificate size | 5 numbers and the places for each entry | `recorded.txt`; report, section 6 |
| Generation and checking against solving the fourth intersection | Ways `m`, `c`, `n` of `Program` | `measured.txt` |
| A nonempty fourfold intersection still blocks the rule | `Right.still-blocked` | Agda; `Controls.blocked`; `SharedByFour` is refused; 23,434 families in `recorded.txt` |
| Coverage | All conditions of CA13H's language: if no four blocks share a tuple, a certificate is made | `Right.make-right`, `prepared` |
| Initial decisions, order, status | None are taken; the four are looked up in the test's order; the verdict says what is lacking | `Controls.one-lacking`, `refused` |
| A smallest negative control and a passing neighbour | Two refused files, each with `neighbour` | Agda |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA35R/{Quadruples,Right,Controls}` | Verified core | None |
| `clients/CA35R/Program` | Executable support | `Char`, `String` for requests |
| `ca35r/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA35R/*` | Refused | None |

## Decisions, and what was rejected

**The theorem is about any way to leave out groups of four.** It asks only that each one left out shares nothing. So the certificate and the direct solve have one proof.

**The proof starts from a tuple and not from the triples.** CA35D shows that of each four three share nothing, which is false here. Instead: if a tuple were in four blocks, the test would have named them, and no honest list leaves them out.

**The maker stops at the first tuple that four blocks share.** A certificate for the other groups would be of no use.

**Entries are used in order.** Looking through the whole list for each group would take quadratic time.

## Left open

Nothing for this step. A client that solves the fourfold intersection by itself is CA32P's for four blocks, and has no version for more.
