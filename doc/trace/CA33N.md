# Step CA33N: which comparisons walk through a number that a user gives (29 December)

Source: `doc/TASK-AGDA-CA33.md`, CA33N (PR 1378). Starting commit `5a3df3da925f27308e7ec899c02aec2e32423e3e` (PR 1375), which has CA32N, CA32Q and CA32I. Report `doc/reports/REPORT-CA33N.md`. New files only, under `agda/clients/CA33N/`, `agda/test/refused/CA33N/` and `agda/ca33n/`, with their lines in `agda/caf3/inventory/CA33N.tsv`. No earlier study, shared module, generator, `check.sh`, CI or pin is changed.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Audit of the comparisons reachable from CA32N, CA32Q and CA32I | `reached`, `JUDGED` and `CHOSEN` in `run.py` | `recorded.txt`; the check fails for a function without a judgement |
| Decoder lengths included | The 13 numbers of a saved text in `CHOSEN` | `recorded.txt` |
| Linear operations in the compiled path | GHC's counts for 1,000 and 3,000 | `recorded.txt` |
| Equality, order and traversal told apart | The judgements | Report, sections 1 and 2 |
| One bottleneck replaced in a private copy, with an existing permitted operation | `Equal.same-number` by `_==_`; `Shelf` | Agda; `measured.txt` |
| Agreement | `Equal.as-before`; `ShelfRight.same-session`, `still-fine`; `Equal.same-nat-is` | Agda; `run.py` |
| Bounded drivers | 120 s and 2 GB for each run | `run.py` |
| 10^9 on tiny data, zero and adjacent thresholds | `Controls`; `compared` in `run.py` | Agda; `recorded.txt` |
| No shared changes or new builtin bindings | New files only; `_==_` is imported from `Agda.Builtin.Nat` | The inventory gate |
| A smallest negative control and a passing neighbour | Two refused files, each with `neighbour` | Agda |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA33N/{Equal,Shelf,ShelfRight,Controls}` | Verified core | `_==_`, and `_<_` in the controls, of `Agda.Builtin.Nat` |
| `clients/CA33N/Program` | Executable support | `Char`, `String` for requests; `Agda.Builtin.Strict` through CA29M's program |
| `ca33n/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA33N/*` | Refused | None |

## Decisions, and what was rejected

**The shelf was replaced and not the saved place.** Both cost the same. The shelf's comparison has to give a proof, so it is the harder of the two, and it is made for each entry that a call looks at.

**The types are CA32N's.** Only the functions that compare labels are new, so the agreement is an equation between sessions and needs no translation.

**The decision gives a proof, not a Boolean.** The shelf hands out a summary for the label that was asked for, and Agda wants to know that it is that label. The compiler erases the proof.

**An order comparison isn't replaced,** because none of them walks further than the data that it counts.

## Left open

`same-nat` in CA31I's place, whose replacement is proved to agree. (Done with step CA34N.) The amount due in CA32Q's client, which is read unit by unit.
