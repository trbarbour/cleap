# Step CA25C: one report for the quick and the final question (26 December)

Source: `doc/TASK-AGDA-CA25.md`, CA25C (PR 927). Starting commit `a5558f9c4fc1f028983c2952829f9404ea8a0f84`. Report `doc/reports/REPORT-CA25C.md`. New files only, under `agda/clients/CA25C/`, `agda/test/refused/CA25C/` and `agda/ca25c/`, with their lines in `agda/caf3/inventory/CA25C.tsv`. No earlier study, shared module, generator, `check.sh`, CI or pin is changed. Nothing of CA24M or CA24P is used.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A private client over CA23Q that keeps the report | `Session.open-session`, on `made-on` and CA23Q's rules | `Right.same-quick`, `same-final` |
| A handle indexed by the inputs, no mixing across queries, fuel or budgets | `Session.Handle`, with the inputs in its type and a proof in it | Refused `StaleFuel`, `StaleBudget`, `OtherQuery` |
| Equal answers, reasons and settled outcomes for each request order | `Session.serve` | `Right.same-replies`, for every list of requests; `run.py` |
| Allocations, report calls and visited nodes against two independent calls | Way `i` of `Program` | `run.py`: `recorded.txt`, `measured.txt` |
| A stale report | `Controls.stale-fuel`, `stale-query`, `stale-budget`, `stale-evidence` | Agda, by `refl` |
| A skip-free query | `Controls.nothing-skipped`, `no-budget`; case "nothing skipped" | Agda; `run.py` |
| A large retained frontier | Case "large frontier", 1,375 skipped subtrees | Live memory in `measured.txt` |
| CA24M and CA24P stay out | | The imports |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA25C/{Session,Right,Controls}` | Verified core | None |
| `clients/CA25C/Program` | Executable support | `Char`, `String` for requests |
| `ca25c/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA25C/*` | Refused | None |

## Decisions, and what was rejected

**An index and a proof, and not a closure.** A closure `Demand → Reply` can't be used for other inputs by mistake either, but its type doesn't say which inputs it is for. With the index a wrong handle is refused where it is used.

**The proof is in the handle, and the constructor is public.** So a user can't pack other results as a handle, and every theorem holds for every handle, not only for one from `open-session`. The proof is `refl` and is never run.

**One value for the verdict and the settled status**, `Decided`. The first version had two fields, and computed the status from the skipped subtrees. While it settled, the verdict that wasn't asked for yet kept all of them. A second version computed the status from the shared verdict. In Agda's output the verdict was still shared, and the memory was the same. I take it that GHC copies such a value, because it only looks at values that are shared themselves. With one value there is nothing to copy. The first version stays as a control (`Controls.keep-apart`), so that the difference can be measured again.

**The reason is kept with the status that is still to be settled.** So settling doesn't change what the verdict says afterwards. A handle that forgot the reason would give another verdict for `quick, final, quick`.

## Left open

A handle for CA19F's interface, which has no reasons. Using a report again for another fuel.
