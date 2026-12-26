# Report: step CA21I (counting with "x or y", y private)

26 December 2026 · Claude for Timothy Barbour · Brief [`doc/TASK-AGDA-CA21.md`](https://github.com/trbarbour/cleap/blob/main/doc/TASK-AGDA-CA21.md), CA21I · Trace [`doc/trace/CA21I.md`](../trace/CA21I.md) · Base `c48309a` · Sources [`agda/clients/CA21I/`](../../agda/clients/CA21I), [`agda/test/refused/CA21I/`](../../agda/test/refused/CA21I)

## 1. Answer

**Yes. An alternative may have one clause "common literal or private literal", and its completions can still be counted without listing them.** CA20E proved that no alternative of its fragment has these numbers. The clause is therefore cut into two cases that share no completion:

1. the common literal holds, and nothing is asked of the private bit;
2. the common literal fails, and the private one holds.

Each case is an ordinary alternative, so CA20E counts it, with a factor of its own. The sum is the length of the explicit tagged enumeration, for the actual answers of `Kics.Runtime.search`, every fuel and every list of the caller's conditions (`exact`).

**For `x or y` with y private:** one completion if x is false, two if x is true, three in all.

**A third case tells what the clause takes away:** both literals fail. CA20E's number without the clause is the new number plus that one (`before`). So the old number is back exactly if the third case is empty, and this is computed without a list as well (`vacuous`, `only-vacuous`).

All of it is in the verified core. Nothing was compiled or timed.

## 2. The parts

| Module | Content |
| --- | --- |
| `Count` | The part that runs: `Clause`, `Loose`, `cases`, `missed`, `counted-now`. No proof |
| `Exact` | The specification by total rows, and the theorem |
| `Visible` | The multiplicity of one visible row |
| `Controls` | Closed cases, and wrong ways |

A `Loose` alternative is a CA19D alternative and perhaps a clause. The type of a clause makes the first literal common and the second one private. A literal is an unknown and the bit that it must have, so all four signs are covered.

The cases are the old conditions with one or two literals more. So equalities, preset bits and what the path has read are taken into account by CA13H's solver, and here nothing is said about them.

Landed definitions used: CA20E's `completions` and `one-answer`, CA19D's `Branch`, `completions`, `expand`, `filtered` and `uniform`, CA19C's `noted`, `runtime-noted` and `path-by-path`.

## 3. What is proved

For every search whose answers bring such alternatives, distinct keys, every fuel and all conditions of the caller:

| Statement | Name |
| --- | --- |
| **The length of the tagged enumeration, filtered by clause and caller, is the count by cases** | `exact` |
| The same for one answer | `one-count` |
| Old number = new number + what the clauses take away | `before`, `one-missed` |
| The old number is back exactly if they take nothing away | `vacuous`, `only-vacuous` |
| If the runtime says `exhausted`, more fuel doesn't change the number | `final⁺` |

For one alternative and one visible row:

| Statement | Name |
| --- | --- |
| Where the common literal holds, the completions are those without the clause | `common-true` |
| Where it fails, they are those with the private literal as a condition | `common-false` |
| **So a row has no completion, or 2^o₁, or 2^o₂, and the common literal says which power it is** | `two-factors` |

The last line replaces CA19D's `uniform`, which has one power for all rows.

## 4. What is counted

| Number | For one path with `x or y` | Name |
| --- | ---: | --- |
| Paths of the search | 1 | `three-numbers` |
| Visible rows (values of x) | 2 | `three-numbers` |
| **Extensions: common and private bits together** | **3** | `three-numbers`, `or-counted` |

All numbers in this report are extensions, unless it says otherwise. The tag of the path stays with each number (`by-tag⁺`).

## 5. Controls

| Alternative | x false | x true | Name |
| --- | ---: | ---: | --- |
| `x or y` | 1 | 2 | `or-counted`, `or-listed` |
| `not x or not y` | 2 | 1 | `both-negated` |
| y forced to true | 1 | 1 | `known-before`; the clause is vacuous |
| y forced to false | 0 | 1 | `known-before` |
| y equal to x | 0 | 1 | `known-before` |
| y different from x | 1 | 1 | `known-before`; vacuous (`old-number`) |

- **x decided on the path**: each of the two paths has one of the two numbers (`decided-on-path`). They are doubled there, because the other common bit is open.
- **An inconsistent alternative** has 0, by its conditions or only by the clause, and its sibling keeps its number (`inconsistent`).
- **A cut**: 0, 2, 5 at fuel 0, 1, 2, and 5 after that (`by-fuel`, `by-status`).
- A second private bit doubles the number, and a sibling without a clause is counted as before (`beside-plain`).

| Wrong way | It gives | Right | Shown by |
| --- | ---: | ---: | --- |
| **One multiplier for all visible rows** | 1 with x true | 2 | `not-uniform`, `Uniform` refused |
| Two cases that overlap: x, and y | 4 | 3 | `not-overlap`, `Overlap` refused |
| The clause left out | 4 | 3 | `or-before`, `ClauseForgotten` refused |
| Visible rows taken for extensions | 2 | 3 | `RowsAsExtensions` refused |
| The number at a cut as the final one | 2 | 5 | `CutAsFinal` refused |

Five refused files, each with an accepted twin. The overlap can't be seen with x false (`unnoticed`). The smallest separating example is one path, one visible bit and one private bit.

## 6. Limits

- One clause for each alternative, with two literals, the first common and the second private. Two private literals, or a longer clause, could be cut in the same way. Each literal more would add a case, and several clauses would multiply the cases.
- The theorem is about lengths. The cases have another order than the enumeration, so the lists aren't equal.
- That no completion is listed twice is proved in CA20E for its own readout. I didn't repeat it here.
- Distinct keys, and the same common bits for all alternatives, as in CA20E.
- `more-fuel`, which says what stopped paths owe, wasn't carried over. Only `final⁺` was.

**Recommendation:** if private clauses are wanted, count them by cases and keep CA19D's language of conditions as it is. The solver doesn't change. Nothing is proposed for the shared code.

## 7. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=c48309a1e6ad5744a1ea54d5d133a3edde6903cf agda/scripts/check.sh` | Seven of the eight parts passed. The part `generator` was killed for lack of memory, because three whole checks ran on one machine. Repeated on the same sources (`check.sh generator`), it passed. The five refused files fail with the error and text they name |
| `agda/caf2/run.sh roots $(cat agda/ca21i/roots.txt)` | Passed. The four modules reach only the core's builtins |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole.

**Proved:** section 3 for all cases. **Tested:** the closed cases of sections 4 and 5, by reduction inside Agda. **Measured:** nothing.
