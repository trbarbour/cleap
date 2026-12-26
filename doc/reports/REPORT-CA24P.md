# Report: step CA24P (the combined route behind CA19F's interface)

26 December 2026 · Claude for Timothy Barbour · Brief [CA24P](../TASK-AGDA-CA24.md#ca24p) · Builds on [CA19F](REPORT-CA19F.md), [CA23Q](REPORT-CA23Q.md), [CA22O](REPORT-CA22O.md) · Trace [`doc/trace/CA24P.md`](../trace/CA24P.md) · Base `93edbb2e`, which has CA23Q · Sources [`agda/clients/CA24P/`](../../agda/clients/CA24P), [`agda/test/refused/CA24P/`](../../agda/test/refused/CA24P), [`agda/ca24p/`](../../agda/ca24p)

## 1. Answer

**The route can replace CA19F's without a user noticing anything but the time.** With CA19F's own keys for the solver, `ask-quick` and `ask` of the copy are equal to CA19F's, for every package, supply, environment, budget and fuel. That is proved.

**It is faster for every kind of question.** For a payment that is partly refuted:

| Median ms | CA19F | The copy, same keys | No package |
| --- | ---: | ---: | ---: |
| Answers and quick verdict | 53.0 | 9.3 | |
| Settled outcome, where the verdict is unknown | 68.7 | 16.3 | 14.3 |
| The quick question, then the settling one | 117.9 | 21.4 | |

**Settling an unknown result is no gain over searching without a package.** It takes 16 ms against 14 here, 22 against 15 with 200 unused keys, and 173 against 193 at twice the size, because the nodes that pruning saved are searched after all. CA19F takes almost five times as long as that search, and 27 times with the unused keys. The copy removes nearly all of this loss.

**A shorter list of keys makes some statuses known that CA19F leaves unknown**, and is faster still with 200 unused keys. But then a user can be told something else than today. So it is a second decision.

**The migration should add a module, not change `CA19F.Package`.** The [diff](../../agda/ca24p/migration.patch) was applied to a copy, and all 47 modules of CA19F and the steps built on it pass. The same route written into the package breaks 17 of 45.

No package is changed, and nothing is adopted.

## 2. The copy

`Package` takes the packages, offers, routes and trees from CA19F. Only the functions that answer are new. `ask-quick` and `ask` have CA19F's types, with one more argument for the form:

| Form | Keys for the solver | Evidence for the status |
| --- | --- | --- |
| `same-keys` | All draws, as in CA19F | All draws, as in CA19F |
| `shorter none` | The sum's | None |
| `shorter all-draws` | The sum's | All draws |
| `shorter the-sum's` | The sum's | The sum's |

Each form makes one search, has both indexes, and makes at most one test, after the search. Two functions are new for the user: `ask-explained` gives the reason of an unknown verdict, and `ask-status` the verdict alone. CA19F's type has no place for a reason, so `ask-quick` drops it.

## 3. What is proved

| Statement | Name in `Right` |
| --- | --- |
| **With the same keys, answers and quick verdict are CA19F's** | `ask-quick-same` |
| **With the same keys, the settled outcome is CA19F's** | `ask-same` |
| With a shorter list the answers are CA19F's | `answers-same` |
| With a shorter list the settled outcome is CA19F's | `outcome-same` |
| Its verdict, reason included, is CA20F's | `explained-same` |
| Every form gives the outcome of the ordinary search, and a known verdict is right | `ask-right`, `told-right` |
| **No form contradicts CA19F** where both know the status | `no-contradiction` |
| The verdict alone is the one that comes with the answers | `status-same` |

**One statement is only checked.** With the evidence of all draws, or of the sum's keys, a shorter list never left a status unknown that CA19F knows, in 8,640 queries. A proof has to relate the stores of two solvers that count different keys. I didn't attempt it.

How often each knows the status, on that grid:

| Queries | CA19F, and the same keys | No evidence | All draws | The sum's keys |
| --- | ---: | ---: | ---: | ---: |
| `wider`, 3,546 | 2,865 | 2,115 | 2,871 | 3,249 |
| `carried`, 3,546 | 3,147 | 2,397 | 3,153 | 3,311 |
| Repeated keys, 900 | 817 | 599 | 817 | 817 |
| No package, 648 | 648 | 648 | 648 | 648 |

**Without evidence a user is told less than today**, so that form can't replace CA19F's.

## 4. Counts

GHC's counters (`-fhpc`), with a process for each request.

| Reports made | Answers, verdict, or settled alone | Both | Both, then settled, if unknown |
| --- | ---: | ---: | ---: |
| CA19F | 1 | 2 | 3 |
| The copy, each form | 1 | 1 | 2 |

- **No key is compared with another in the copy.** For the partly refuted payment CA19F makes 40,580 comparisons for the answers. The bits of keys looked at fall from 1.4 million to 0.3.
- **The settling searches walk the same nodes in all clients that have to settle**: 10,630 here, and 74,460 at twice the size.
- **The verdict alone makes no search if all draws are the evidence and have fuel.** That holds for `same-keys` too.
- **Asking twice still costs a second report.** The interface has no way to hand the first one on.

## 5. Times

An Intel Xeon at 2.30 GHz, nothing else running, normal optimisation, a fresh process for each run, one warm-up and seven interleaved rounds. Each of the 361 requests' outputs was compared in every round, and no run was stopped. Median milliseconds, about 3 of them being the start. All ranges, the allocation and the live memory are in [`measured.txt`](../../agda/ca24p/measured.txt).

| Query | Client | Answers | Verdict | Both | Settled alone | Both, then settled | Verdict alone | No package |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Nothing skipped, 200 unused keys | CA19F | 3.0 | 3.2 | 3.2 | 3.2 | 3.2 | - | 3.4 |
|  | Same keys | 3.2 | 3.2 | 3.3 | 3.2 | 3.3 | 3.9 |  |
| No budget, so nothing skipped | CA19F | 13.8 | 13.8 | 22.6 | 13.6 | 23.1 | - | 14.0 |
|  | Same keys | 12.3 | 12.4 | 12.6 | 12.6 | 13.1 | 12.3 |  |
| Refuted at once | CA19F | 4.4 | 4.4 | 4.9 | 12.0 | 13.5 | - | 12.7 |
|  | Same keys | 3.3 | 3.2 | 3.2 | 11.2 | 11.4 | 3.6 |  |
|  | The sum's keys | 3.3 | 3.2 | 3.3 | 3.3 | 3.8 | 3.3 |  |
| Partly refuted, fuel for the sum's keys | CA19F | 30.1 | 30.9 | 53.0 | 68.7 | 117.9 | - | 14.3 |
|  | Same keys | 9.5 | 9.2 | 9.3 | 16.3 | 21.4 | 9.0 |  |
|  | Shorter, all draws | 8.7 | 8.2 | 8.6 | 15.0 | 19.0 | 8.6 |  |
|  | The sum's keys | 8.5 | 8.6 | 8.0 | 8.5 | 8.6 | 11.4 |  |
| The same, 200 unused keys | CA19F | 223.2 | 242.6 | 439.8 | 392.4 | 856.3 | - | 14.6 |
|  | Same keys | 15.4 | 15.3 | 15.4 | 21.7 | 32.1 | 15.3 |  |
|  | Shorter, all draws | 8.4 | 9.2 | 9.2 | 16.1 | 22.4 | 9.5 |  |
|  | The sum's keys | 10.7 | 8.5 | 8.7 | 8.7 | 8.5 | 8.6 |  |
| Twice the size | CA19F | 219.2 | 225.0 | 448.3 | 926.3 | 1367.0 | - | 193.2 |
|  | Same keys | 40.4 | 40.3 | 40.8 | 173.3 | 208.8 | 39.9 |  |
|  | Shorter, all draws | 38.6 | 38.7 | 39.0 | 171.4 | 204.7 | 39.0 |  |
|  | The sum's keys | 38.5 | 38.5 | 38.3 | 38.4 | 38.5 | 45.3 |  |
| Partly refuted, fuel for all draws | CA19F | 31.0 | 62.6 | 86.2 | 63.4 | 88.1 | - | 17.0 |
|  | Same keys | 9.3 | 10.0 | 8.8 | 9.3 | 9.3 | 3.3 |  |
| One unit of fuel short | CA19F | 30.1 | 31.8 | 54.5 | 68.7 | 117.9 | - | 18.3 |
|  | Same keys | 9.8 | 9.3 | 9.7 | 15.6 | 20.2 | 8.7 |  |
|  | The sum's keys | 8.3 | 8.8 | 8.8 | 15.1 | 19.2 | 8.7 |  |
| Little fuel, cut at once | CA19F | 15.2 | 14.6 | 24.6 | 14.8 | 24.7 | - | 6.5 |
|  | Same keys | 5.7 | 5.6 | 5.6 | 5.5 | 5.4 | 5.9 |  |
| Repeated keys | CA19F | 27.9 | 40.0 | 63.2 | 40.5 | 62.6 | - | 8.6 |
|  | Same keys | 13.6 | 14.0 | 13.4 | 13.4 | 13.5 | 3.9 |  |
| No package | CA19F | 63.6 | 65.5 | 227.4 | 64.0 | 223.4 | - | 63.6 |
|  | Same keys | 64.7 | 64.9 | 64.4 | 75.3 | 203.2 | 66.5 |  |
| Small | CA19F | 4.3 | 3.4 | 3.3 | 3.3 | 3.3 | - | 3.8 |
|  | Same keys | 3.3 | 3.3 | 3.4 | 3.9 | 3.3 | 3.8 |  |

The last column is the search for answers and status with no client at all. In the row "No package" the clients are asked with an offer that has none.

- **Nothing that CA19F offers got measurably slower.** Where the copy's median is higher, the ranges overlap.
- **Live memory** falls from 2.24 MB to 0.27 for the partly refuted payment, and from 12.92 to 0.76 at twice the size.
- **The package still loses to no package with repeated keys**: 13.4 ms against 8.6. The copy narrows that and doesn't remove it.
- **The new `ask-status` can cost a little for nothing.** Where nothing is skipped and 200 keys are unused, it gathers them for its test: 3.9 ms instead of 3.2.
- **One trap remains without a package.** Someone who asks for both and may settle later holds the whole tree meanwhile. That takes 203 ms and 98 MB instead of 64 ms and 0.1 MB, though only one search is made. A tree is kept as long as a second question can still come.

**No partial evidence.** For all these queries the test holds for every skipped subtree or for none, which is CA22L's result. Partial evidence means here that the fuel covers the sum's keys and not all draws: the rows "fuel for the sum's keys" and "200 unused keys".

## 6. The migration

**[`migration.patch`](../../agda/ca24p/migration.patch)**, 100 lines, is what I would propose. It adds two modules and changes one:

- `CA19F.Client` has the names and types of `CA19F.Package`. Its four answering functions are the copy with the same keys.
- `CA19F.ClientRight` has the theorems of `CA19F.Right` for them, with the same names and types, and the equality with the old functions.
- `CA19F.Controls` imports these two instead. Not one of its cases changes.

A user changes the name in the import line. `CA19F.Package` stays, because the steps from CA20F to CA23Q are built on it.

**Why not in place?** The route is built from modules that import `CA19F.Package`, so the package can't import it. I also tried the route written out inside the package, with only modules that don't import it: [`in-place.patch`](../../agda/ca24p/in-place.patch). The changed package passes Agda. But the proof in `CA19F.Right` unfolds the old functions, and it fails, and with it everything that uses it. A repair would have to move the proofs of CA22O and CA23Q below CA19F's.

| Tried on a copy | Modules checked | Fail | Refused files still refused at their own line |
| --- | ---: | ---: | ---: |
| `migration.patch` | 47 | 0 | 21 of 21 |
| `in-place.patch` | 45 | 17 | 8 of 21 |

## 7. What else was checked

- **Outputs before counts.** 8,640 queries with up to three, two and two units to draw, every target and fuel up to one more than enough, and three budgets: 293,760 requests agree with an account in Python. It computes CA19F's verdicts from a search with the keys of all draws. Nine malformed requests are refused.
- **Reports, nodes and comparisons are predicted** for twelve queries, and the runner demands them. The nodes of the settling searches are only compared among the clients.
- **Closed cases** in Agda, each form beside CA19F: an unknown verdict and its reason, its settled outcome, nothing skipped, a hidden cut, repeated keys.
- **Two refused files**, each with an accepted twin. `SameTold` takes the shorter list for CA19F's interface, where it knows more. `TestAlone` reads the status from the test only, and forgets that nothing was skipped.
- **Live memory is from a run of its own.** At the first attempt one request hit the limit of 60 seconds, because memory was looked at after each 64 kB. For the three slowest queries it is now looked at after each megabyte. The timed rounds were complete before that.

## 8. Limits

- **One guard with small numbers**, a payment, and draws of the form `upTo`.
- **The counts and times are of this Agda and this GHC.** The proofs don't depend on either.
- **The patch was checked module by module on a copy**, and not with the whole of `check.sh`.
- **A landed package would then import a study's modules**, those of CA24P and what it uses. Moving them to a place of their own is a separate change, and a mechanical one.

## 9. Recommendation

1. **Adopt the form with the same keys**, by `migration.patch`. Nothing that a user sees changes, and that is a theorem.
2. **Then offer the shorter list with the sum's keys by name.** It knows the most and is the fastest when a status is wanted. It shouldn't replace the default before "never tells less" is proved.
3. **Hand the report on** in the next revision of the interface, so that settling after a quick verdict doesn't search twice.

Adoption is Tim's decision. This step needs none in order to land.

## 10. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca24p/run.py check'`, about four minutes.
- The same with `migrate`, about ten minutes. Its output is in `agda/ca24p/migrated.txt`.
- The same with `measure 7 <raw.csv>` on an idle machine, and then `live <raw.csv>`, about five minutes each. The samples are in `agda/ca24p/raw.csv`, the summary in `measured.txt`.
- `agda/caf2/run.sh roots $(cat agda/ca24p/roots.txt)`: exit 0.
- `python3 agda/caf3/gate.py inventory --base 93edbb2ede7a4b63c2a06798afc65fd7be774b8c`: passed.
- `agda/scripts/check.sh` runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. Trusted: Agda, GHC, its counters, and the runner's account in Python.
