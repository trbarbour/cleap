# Report: step CA25S (clauses by free classes, not by names)

26 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA25.md` (PR 927), CA25S · Trace [`doc/trace/CA25S.md`](../trace/CA25S.md) · Base `89dd143e`, the first main with CA24K and CA24S (PRs 912 and 914) · Sources [`agda/clients/CA25S/`](../../agda/clients/CA25S), [`agda/test/refused/CA25S/`](../../agda/test/refused/CA25S), [`agda/ca25s/roots.txt`](../../agda/ca25s/roots.txt)

## 1. Answer

**An answer needs two cases for each free bit behind its clauses, and not for each name in them.** CA24S cuts once for each common name. If the caller says x = z, x and z are one bit, and one cut is enough.

- **An equality chain of 8 names, each in a clause of its own, takes 2 cases instead of 256** (`chains`). With one end of the chain known it takes 1 (`end-known`).
- A name that is another one turned round is the same class, with the sign of its literal turned.
- A known name settles its clauses. Either the common literal holds, or the private one is asked for in every case.
- Contradicting conditions leave no case.

**The number of rows for each answer of the runtime is still CA23I's and CA24S's** (`same-count`, `as-by-name`), and the cases are never more than CA24S's (`no-more-cases`).

## 2. How it works

| Step | Content |
| --- | --- |
| 1. Store | CA13H's store for one answer. It starts with the path's bits, and with each name that the caller sees defined by them. Then it is told the alternative's conditions and the caller's |
| 2. Free form | For each common name: a known bit, or one open name with a sign (`free-form`) |
| 3. Clauses | `x is a` becomes `r is a`, or `r is not a` if x is r turned round. Known literals are settled (`parted`) |
| 4. Cases | CA24S groups the new clauses. CA20E counts each case as before |

**Nothing of CA24S is done again.** The new alternative is an ordinary one of CA23I with other clauses, so both landed counts apply to it.

| Module | Content |
| --- | --- |
| `Classes` | The part that runs. No proof |
| `Free` | One store: free forms, open names, and the clauses on one row |
| `Exact` | The count for each answer, and the number of cases |
| `Controls` | Closed runs, chains, and wrong accounts |

CA24K counts tuples by the same open names of the same store. Here they are used to rewrite clauses, so its module isn't imported.

## 3. What is proved

For all searches, keys, fuel, clauses and conditions of the caller:

| Statement | Name |
| --- | --- |
| On each row of the store the new clauses, with what is asked for in any case, say what the old ones said | `same-clauses` |
| **The count of an answer is CA23I's, and CA24S's** | `same-count`, `as-by-name` |
| The tags come in the same order with the same numbers | `same-tags` |
| **The count at any fuel is the length of the specification's list, filtered by all clauses and by the caller** | `exact` |
| The cases are 2 to the number of names left in the clauses | `free-number` |
| **They are never more than CA24S's** | `no-more-cases` |
| **The names that are left are open, and open names can have any bits** | `names-open`, `any-bits` |

`exact` needs the keys to be distinct, as before. By the last line no name that is left is known or tied to another one. So every cut has a row of the common store on each side. A case can still be empty, because its private literals may contradict each other.

## 4. Controls

The caller sees x and z, and y and w are private. The numbers are cases here, cases by name, and rows.

| Clauses | The caller says | Here | By name | Rows | Name |
| --- | --- | ---: | ---: | ---: | --- |
| x or y, z or w | Nothing | 4 | 4 | 9 | `open-names` |
| x or y, z or w | **x = z** | **2** | 4 | 5 | `one-class` |
| x or y, z or w | **x ≠ z** | **2** | 4 | 4 | `sign` |
| x or y, z or w | x is true | 2 | 4 | 6 | `known` |
| x or y, z or w | x is true, z is false | 1 | 4 | 2 | `known` |
| x or y, z or w | **x = z and x ≠ z** | **0** | 4 | 0 | `contradiction` |
| None | x = z | 1 | 1 | 4 | `no-clauses` |

**The alternative may tie the names itself,** also by way of a private bit: "y = x and y = z" makes one class of x and z (`by-alternative`). Two tags and a cut give CA23I's numbers, also under x = z (`by-fuel`).

**Equality chains,** each name with its own clause:

| Names | 1 | 2 | 4 | 8 |
| --- | ---: | ---: | ---: | ---: |
| Cases here | 2 | 2 | 2 | 2 |
| Cases by name | 2 | 4 | 16 | 256 |

**All short lists.** All 273 lists of at most two clauses on x or z with y or w, under x = z, x ≠ z, x true, z false and a contradiction: each of the 1,365 numbers is the length of the listed completions (`all-small`).

| Wrong account | It gives | Right | Refused file |
| --- | ---: | ---: | --- |
| **The sign of a turned name is forgotten** | 3 | 2 | `SignForgotten` |
| A known literal is dropped as if it had failed | 3 | 6 | `KnownAsked` |
| Each name is a class | 4 | 2 | `NamesForClasses` |
| Contradicting conditions have one case | 1 | 0 | `ContradictionOneCase` |

Each has an accepted twin. The first two are also refuted as general claims (`not-unturned`, `not-always-asked`). Forgetting the sign isn't noticed under x = z, so a test without a turned name would miss it.

I also put seven faults into copies of `Classes`: the sign forgotten, a known literal always asked for, never asked for, a defined name taken as free, the alternative's conditions dropped, a case for a contradiction, and the path's bits left out of the store. Agda refuses the proofs for each.

## 5. Limits

- **Where all common names are free and untied, nothing is gained.** The number of cases is then CA24S's.
- The conditions are those of the store: a bit is known, two bits are equal, or they differ. Names tied only by the clauses aren't found.
- Private literals of one case may contradict each other. Such a case counts 0 and isn't dropped early.
- One store is solved for each answer. Its cost isn't measured, and neither is CA24S's grouping.
- Only numbers are equal. The rows case by case are in another order than the specification's.

**Recommendation:** use these classes in place of names wherever CA24S's grouping is used under a caller's conditions. Nothing is proposed for the shared code.

## 6. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=89dd143eadc037bc80fc0351739eb2619116ef57 agda/scripts/check.sh` | Passed, all parts, in about an hour. The four refused files fail with the error and text they name |
| `agda/caf2/run.sh roots $(cat agda/ca25s/roots.txt)` | Passed. The four modules reach only the core's builtins |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. Trusted: that Agda and its flags. Left to CI: the same check on GitHub's machine.

**Proved:** section 3 for all cases. **Tested:** the closed runs of section 4, by reduction inside Agda. **Measured:** nothing.
