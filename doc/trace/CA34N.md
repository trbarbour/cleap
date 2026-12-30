# Step CA34N: a faster fuel check in the way back from a saved place (29 December)

Source: `doc/TASK-AGDA-CA34.md`, CA34N (PR 1439). Starting commit `792233c37b65f754441c27bf58c994f6867b4e09` (PR 1437), which has CA32I, CA33I and CA33N. Report `doc/reports/REPORT-CA34N.md`. New files only, under `agda/clients/CA34N/`, `agda/test/refused/CA34N/` and `agda/ca34n/`, with their lines in `agda/caf3/inventory/CA34N.tsv`. No earlier study, shared module, generator, `check.sh`, CI or pin is changed by the step itself (PR 1464).

**Adoption, 29 December.** Tim chose "Change the shared function" on a decision card. From commit `261c2961`: `same-nat` in `agda/clients/CA31I/Place.agda` is `_==_`; the former definition is `CA34N.Before.unit-by-unit`; `ca33n/run.py` no longer judges `same-nat`, which takes nothing off a number any more; both `recorded.txt` and this step's times are made again.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| CA33N's proved equality, applied privately in CA31I's slip check | `Restore.same-run`, `admit`; the proof uses `CA33N.Equal.same-nat-is` | Agda |
| As reached from CA32I and CA33I | `Restore.restore`, `Restore.opened` | Agda; `run.py` |
| Identical acceptances and refusals | `Right.same-restored`, `same-opened`, for every text | Agda; 62,597 texts in `recorded.txt` |
| Identical continuations | `Right.same-onward`; the state is the same one | Agda; `recorded.txt` |
| Equal and unequal fuels around 10^9 on tiny data | `Controls`; `jobs` and `compared` in `run.py` | Agda; `measured.txt`, `recorded.txt` |
| Bounded runs | 300 s and 2 GB for each run | `run.py` |
| Text parsing, comparison and search told apart | The letters `d`, `e`, `u`, `b` and `s` of `Program` | `measured.txt` |
| No surviving unary comparison in the generated calls | `calls` and `grown` in `run.py` | `recorded.txt`; the check fails if `same-nat` isn't `eqInt` or a function is entered more often |
| A small adoption proposal with real callers | Report, section 5; adopted | Agda: 44 dependent modules and 25 refused files; `Before.same-as-before` |
| A smallest negative control and a passing neighbour | Two refused files, each with `neighbour` | Agda |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA34N/{Before,Restore,Right,Controls}` | Verified core | `_==_` of `Agda.Builtin.Nat` |
| `clients/CA34N/Program` | Executable support | `_==_`; `Char`, `String` for requests |
| `ca34n/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA34N/*` | Refused | None |

## Decisions, and what was rejected

**A Boolean is enough here.** CA33N's shelf needed a proof with the answer. A place is typed by the request's fuel, so its check hands out nothing about the text's fuel. `_==_` is used as it is, and no proof is made at run time.

**All types stay CA32I's and CA33I's.** So the agreement is an equation between replies, and their theorems carry over without a new proof.

**The proposal changes `same-nat` and not its callers.** One definition serves both ways back. Changing the two callers would need changes in the proofs about them.

## Left open

The amount due in CA32Q's client is step CA34P.
