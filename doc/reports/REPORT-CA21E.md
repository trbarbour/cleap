# Report: step CA21E (won, lost and halted assignments, counted without a table)

26 December 2026 · Claude for Timothy Barbour · Brief: CA21E in `doc/TASK-AGDA-CA21.md` · Trace [`doc/trace/CA21E.md`](../trace/CA21E.md) · Base `c48309a1` · Sources [`agda/clients/CA21E/`](../../agda/clients/CA21E), [`agda/test/refused/CA21E/`](../../agda/test/refused/CA21E), [`agda/ca21e/`](../../agda/ca21e)

## 1. Answer

**Yes. One pass over the ends of the search gives all three numbers.** Each end counts 2 to the number of requested keys that its route and the earlier decisions left open. `Fates.count` adds these weights by fate: won, lost or halted. No assignment is made.

**Each number is the length of the table of assignments, filtered by the fate of each assignment** (`won-count`, `lost-count`, `halted-count`). The three add up to the number of consistent assignments (`whole-count`), which is 2 to the number of open requested keys (`whole-power`). This holds for every tree, fuel and list of decisions, if the request names every key that is drawn while open.

**The halted number is zero exactly when the runtime's search is `exhausted`** (`zero-exhausted`, `exhausted-zero`). This needs no condition on the request.

**In the compiled program a request of 256 keys with three ends takes three weights,** and the solver that lists completions is never entered.

The count, the theorems and the controls are in the verified core. No axiom, no change to earlier modules.

## 2. What is counted

| Notion | From | Here |
| --- | --- | --- |
| How each path ends, with its route | CA20C's `Ends.ends`; `searched` reads the runtime's outcome off it | The list that is weighed |
| Open requested keys | CA18D's `need` | The exponent |
| The fate of one assignment | CA20C's `own-kind`, which follows that assignment alone | The filter `with-fate` |
| The table | CA20C's `assignments` | The specification only |

The condition is CA20C's `Covers`. Requested keys may repeat, may be decided already, and may never be drawn.

The proof goes through CA20C's `labelled`: rows of the same end have the same fate, so the filter keeps all of a block or none. The rest is that the two lists are a permutation and have no repetition.

## 3. Controls

| Case | Won, lost, halted | Name |
| --- | --- | --- |
| The same search at fuel 0, 1, 2 and 3 | 0 0 8, then 0 4 4, then 2 4 2, then 3 5 0 | `mixed-fates` |
| The listed table for the same search | The same lengths | `mixed-listed` |
| A rejected guard on the last key | Part of the 3 5 0 above: one of two rows fails | `mixed-fates` |
| A preset | 3 1 0, and 0 4 0 with the other value | `preset` |
| A key requested twice | 2 0 0, not 4 | `repeated` |
| A key drawn twice in the plan, and one never drawn | 4 0 0 from two answers | `repeated`, `unused` |
| A constant result | 8 0 0 from four equal answers | `constant` |
| 64 keys, three ends | 2^63, 2^63 and 0, computed inside Agda | `wide-fates` |

| Wrong account | Refuted by |
| --- | --- |
| The number of answers is the number of assignments | `not-answers`, `EndsForRows` |
| Halted assignments are lost | `HaltedAsLost` |
| Coverage isn't needed: the request then has two rows and the count says four | `uncovered` |

`EndsForRows` and `HaltedAsLost` are refused files, each with an accepted twin.

**Tested by hand, not in CI.** Six faults were put into copies of `Fates`, and Agda refused the proofs each time: a factor 3, lost added to won, halted added to lost, the route forgotten, weight 1 for each end, and the earlier decisions forgotten.

## 4. The compiled count

[`agda/ca21e/run.py`](../../agda/ca21e/run.py) compiles the count and a control that lists every completion, and compares both with an account in Python. That account makes each assignment and follows it through the tree. It knows no ends, routes or weights.

**42,000 random requests agree,** with at most four different keys, fuel 0 to 4, repeated keys, presets and unused keys. All three fates are present in 1,269 of them. The same cases notice four wrong weights, each at 11,226 requests or more. Ten malformed requests are refused.

What one request enters, by GHC's own counting (`-fhpc`):

| Keys, fuel | Ends weighed | Doublings | Solver, count | Solver, control | Rows added, control |
| --- | --- | --- | --- | --- | --- |
| 4, 2 | 3 | 7 | 0 | 54 | 16 |
| 8, 2 | 3 | 19 | 0 | 426 | 256 |
| 12, 2 | 3 | 31 | 0 | 6,198 | 4,096 |
| 64, 2 | 3 | 187 | 0 | not run | |
| 256, 2 | 3 | 763 | 0 | not run | |

`Solver` is every function of CA15A's `Solve` and CA13H's `Enumerate`. Both runs print the same three numbers. The recorded text is [`recorded.txt`](../../agda/ca21e/recorded.txt).

## 5. Limits

- **The paths are still enumerated.** A search with many ends takes as many weights. Only the completions of each end are saved.
- **Open keys are counted by CA18D's `need`,** which looks every requested key up in the decisions. Its comparisons are not in the table above. They grow with the width times the decisions, and with the square of the width where many keys are open.
- The numbers are about one fuel. If nothing is halted, they are final.
- Keys are fixed in the tree, and the caller has to supply coverage.
- **Nothing was timed.** The counts are of function entries.

## 6. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca21e/run.py record'` | As in section 4. By hand, not in CI |
| `agda/caf2/run.sh roots $(cat agda/ca21e/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base c48309a1e6ad5744a1ea54d5d133a3edde6903cf` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs the eight parts on the PR |

**Proved:** sections 1 and 2, for all cases. **Tested:** section 3 by computation inside Agda, section 4 on finite cases. **Observed in compiled code:** the entries in section 4. **Trusted for section 4 only:** the reader of requests, Agda's compiler, GHC and the Python account.

## 7. Recommendation

1. **Use `count` where a caller wants numbers,** and tell it to report the halted number too. That number says how much of the answer is missing.
2. **Don't read the number of answers as a number of assignments.**
3. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
