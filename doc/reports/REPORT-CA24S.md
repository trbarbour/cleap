# Report: step CA24S (clauses with the same common bit are one cut)

26 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA24.md` (PR 866), CA24S · Trace [`doc/trace/CA24S.md`](../trace/CA24S.md) · Base `1a3e0bd` (a main that contains CA23I, PR 845) · Sources [`agda/clients/CA24S/`](../../agda/clients/CA24S), [`agda/test/refused/CA24S/`](../../agda/test/refused/CA24S)

## 1. Answer

**Yes. The count needs 2 cases for each different common name, instead of 2 for each clause.** Six clauses on one common bit take 2 cases, where CA23I has 64 (`many-clauses`). It is never more than CA23I's number (`no-more-cases`).

**The names count, not the literals.** `x or y` and `not x or w` are grouped too: where x is true only the second clause asks for something, and where x is false only the first.

**The cases are disjoint and complete:** a total row passes exactly one case if it satisfies the base and all clauses, and none otherwise (`once-or-never`). For each answer of the runtime the number is CA23I's (`same-count`), tag by tag (`same-tags`), and so it is the number of listed completions at every fuel (`exact`).

**The lists aren't the same.** The cases give the same rows in another order (`not-same-list`), and only their numbers are claimed to be equal.

All of it is in the verified core. Nothing was compiled or timed.

## 2. How it works

A clause is `common literal or private literal`, as in CA23I. The program collects the different common names. For each name x it cuts once:

| Side | Conditions that are added |
| --- | --- |
| x is true | The private literals of the clauses on x that want it false |
| x is false | The private literals of the clauses on x that want it true |

A case is a list of conditions on the bits of one ordinary alternative, so CA20E's store counts it. Private literals that contradict each other in one case give 0 there.

| Module | Content |
| --- | --- |
| `Groups` | The part that runs: `names`, `demands`, `groups`, `count`. No proof |
| `Exact` | The theorems of section 3 |
| `Controls` | Closed runs, all pairs of clauses, and wrong accounts |

Landed definitions used: CA23I's clauses, runtime and theorem, CA20E's count.

## 3. What is proved

For any number of common and private bits, any base conditions and any list of clauses:

| Statement | Name |
| --- | --- |
| **A total row passes 1 case if it satisfies the base and every clause, else 0** | `once-or-never` |
| There are exactly 2^d cases for d different names | `group-number` |
| Each name is listed once, and d is at most the number of clauses | `names-once`, `names-fewer` |
| So there are at most as many cases as in CA23I | `no-more-cases` |
| With any further test and any values of the common bits, the cases' completions add up | `of-groups` |

For every search, fuel and all conditions of the caller:

| Statement | Name |
| --- | --- |
| **Each answer has CA23I's count** | `same-count` |
| The list of tags with their numbers is CA23I's | `same-tags` |
| **The sum is the number of completions that pass all clauses and the caller** (distinct keys) | `exact` |

`same-tags` follows from the equal number of each answer, not from a length.

## 4. Controls

CA23I's searches. The caller sees x and z, and y and w are private. The numbers are for x, z = 00, 01, 10, 11.

| Clauses | Counts | Cases here | In CA23I | Name |
| --- | --- | ---: | ---: | --- |
| x or y, x or w | 1, 1, 4, 4 | 2 | 4 | `same-literal` |
| x or y, not x or w | 2, 2, 2, 2 | 2 | 4 | `opposite` |
| x or y, x or not y | **0, 0**, 2, 2 | 2 | 4 | `contradiction` |
| Six clauses on x | 1, 1, 1, 1 | 2 | 64 | `many-clauses` |
| x or y, z or not y | 0, 1, 1, 2 | 4 | 4 | `shared-bit` |
| These two, and x or not y | 0, 0, 1, 2 | 4 | 8 | `two-names` |
| None | 2, 2, 2, 2 | 1 | 1 | `no-clauses` |

With y fixed before, or x, the numbers are right too (`preset-own`, `preset-common`). Two tags and a cut give CA23I's numbers (`by-fuel`).

**All short lists.** For all 273 lists of at most two clauses on x or z with y or w, the number is the length of the listed completions (`all-small`).

| Wrong account | It gives | Right | Shown by |
| --- | ---: | ---: | --- |
| **Every clause on the name asks on both sides** | 4 | 6 | `not-signs-free`, `SignForgotten` refused |
| One cut for each clause is needed | 4 | 2 | `CasePerClause` refused |
| Contradicting demands count as one | 1 | 0 | `ContradictionCounted` refused |
| The rows by cases are the specification's list | | | `not-same-list`, `SameOrder` refused |

Four refused files, each with an accepted twin. The smallest separating example for the signs is the single clause `x or y`.

I also put seven faults into copies of `Groups`: the demands of the other side, demands that are always asked, demands of other names, the true side only, no condition on the name itself, a name listed twice, and the base left out. Agda refuses the proofs for each.

## 5. Limits

- **Where all common names differ, nothing is gained.** The number of cases is still 2^d.
- Empty cases aren't dropped early. A common name that is known already still gets two cases, and one of them counts 0.
- One common and one private literal for each clause, as in CA23I.
- Collecting the names compares each clause with the names found so far. This isn't measured.
- Only numbers are equal. A client that needs the rows in the specification's order can't take them case by case.

**Recommendation:** use this grouping in place of CA23I's cases wherever its count is used. Nothing is proposed for the shared code.

## 6. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=1a3e0bd6cbe0023c9643edd2017d1b1e7b539e9e agda/scripts/check.sh` | Passed, all eight parts, in about 110 minutes beside other whole checks. The four refused files fail with the error and text they name |
| `agda/caf2/run.sh roots $(cat agda/ca24s/roots.txt)` | Passed. The three modules reach only the core's builtins |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. Trusted: that Agda and its flags. Left to CI: the same check on GitHub's machine.

**Proved:** section 3 for all cases. **Tested:** the closed runs of section 4, by reduction inside Agda. **Measured:** nothing.
