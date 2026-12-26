# Report: step CA23I (counting with several clauses that share a private bit)

26 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA23.md` (PR 813), CA23I · Trace [`doc/trace/CA23I.md`](../trace/CA23I.md) · Base `ebae456` · Sources [`agda/clients/CA23I/`](../../agda/clients/CA23I), [`agda/test/refused/CA23I/`](../../agda/test/refused/CA23I)

## 1. Answer

**Yes. An alternative may have two clauses "common literal or private literal" that name the same private bit, and its completions can still be counted without listing them.** The definitions and theorems are for a list of clauses of any length. Two is the smallest case in which something new happens.

CA21I cuts an alternative in two by the common literal of its one clause. Here each clause cuts every case in two again. In one case, all private literals that are still asked for are conditions of **one** ordinary alternative, so CA20E's solver sees them together. That is the whole difference from counting clause by clause.

**For `(x or y) and (z or not y)` with y private:**

| x, z | First clause alone | Second clause alone | Both |
| --- | ---: | ---: | ---: |
| false, false | 1 | 1 | **0** |
| false, true | 1 | 2 | 1 |
| true, false | 2 | 1 | 1 |
| true, true | 2 | 2 | 2 |

The sum is the length of the explicit tagged enumeration, for the actual answers of `Kics.Runtime.search`, every fuel and every list of the caller's conditions (`exact`).

**The price is in the cases: an alternative with c clauses has exactly 2^c** (`case-number`). Each case is one count by CA20E for each answer of the search.

All of it is in the verified core. Nothing was compiled or timed.

## 2. The parts

| Module | Content |
| --- | --- |
| `Cases` | The part that runs: `Mixed`, `cases`, `count`, `counted-now`. No proof |
| `Exact` | The specification by total rows, and the theorems |
| `Controls` | Closed runs with hand-written numbers, and a wrong way |

A `Mixed` alternative is a CA19D alternative and a list of CA21I's clauses. The clauses are typed by the alternative's private bits. A case adds conditions and keeps those bits, so the later clauses still fit it.

Landed definitions used: CA21I's `Clause`, `by-common`, `by-own`, `of-two` and `sift-sift`, CA20E's `completions` and `one-answer`, CA19D's `Branch`, `completions` and `filtered`, CA19C's `noted`, `runtime-noted` and `path-by-path`.

## 3. What is proved

For every search whose answers bring such alternatives, distinct keys, every fuel and all conditions of the caller:

| Statement | Name |
| --- | --- |
| **The length of the tagged enumeration, filtered by all clauses and by the caller, is the count by cases** | `exact` |
| The same for one answer | `one-count` |
| For one row of the common bits and any other test: the rows that pass all clauses are, in number, those of the cases together | `of-cases` |
| c clauses have 2^c cases | `case-number` |
| With one clause the count is CA21I's, by definition | `one-clause` |
| With none it is CA20E's | `no-clause` |
| If the runtime says `exhausted`, more fuel doesn't change the number | `final*` |

`of-cases` is an induction on the clauses. Each step is CA21I's theorem for one clause. The later clauses go into the "other test" there, so nothing about disjoint cases had to be proved again.

What is counted are extensions: common and private bits together. The tag of the path stays with each number (`by-tag*`).

## 4. Controls

Three common bits (which alternative, x, z), the caller sees x and z. The numbers are for x, z = 00, 01, 10, 11.

| Alternative | Numbers | All | Name |
| --- | --- | ---: | --- |
| `(x or y) and (z or not y)` | 0, 1, 1, 2 | 4 | `shared-table`, `shared-listed`, `each-alone` |
| The same, clauses exchanged | 0, 1, 1, 2 | 4 | `other-order` |
| y fixed to true before | 0, 1, 0, 1 | 2 | `fixed-tables` |
| y fixed to false before | 0, 0, 1, 1 | 2 | `fixed-tables` |
| Repeated literal: `(x or y) and (z or y)` | 1, 1, 1, 2 | 5 | `same-literal` |
| Repeated clause: `(x or y) and (x or y)` | as with it once | 6 | `clause-twice` |
| Opposite common literals: `(x or y) and (not x or not y)` | 1, 1, 1, 1 | 4 | `opposite` |
| Opposite common literals: `(x or y) and (not x or y)` | 1, 1, 1, 1 | 4 | `opposite` |
| `(x or y) and (x or not y)`, which is x | 0, 0, 2, 2 | 4 | `same-common` |
| Two different private bits: `(x or y) and (z or w)` | 1, 2, 2, 4 | 9 | `apart-table` |
| Three clauses, eight cases | 0, 0, 1, 2 | 3 | `three-clauses` |

- **Two tags**: one alternative with the clauses and one without have 4 and 8, and 0 and 2 where x and z are false (`two-tags`).
- **A cut**: 0, 8, 12 at fuel 0, 1, 2, and 12 after that. The status is `cut` at 1 and `exhausted` at 2 (`by-fuel`, `by-status`).

| Wrong way | It gives | Right | Shown by |
| --- | ---: | ---: | --- |
| **Clauses counted as if each had its own private bit** | 1 at 00 | 0 | `not-separate`, `ClausesApart` refused |
| The clauses' numbers multiplied | 1 at 00 | 0 | `NumbersMultiplied` refused |
| Only the first clause | 6 | 4 | `LaterClauseForgotten` refused |
| Two cases for two clauses | 2 | 4 | `TwoCasesEach` refused |
| The number at a cut as the final one | 8 | 12 | `CutAsFinal` refused |

Five refused files, each with an accepted twin. The first wrong way is right where a common literal holds, and where both clauses ask for the same private literal (`unnoticed`). In a row where the common bits are fixed, multiplying is right for different private bits (`apart-table`). The smallest separating example is one private bit, two clauses with opposite private literals, and both common literals false.

I also put four faults into copies of `Cases`: the second half of the cases left out, the later clauses dropped in it, the first half not cut by the common literal, and a specification that reads only the first clause. Agda refuses `Exact` for each.

## 5. Growth

2^c is the number of cases written down, and `cases` doesn't look whether a case is empty. Many can be: in `(x or y) and (x or not y)`, three of the four have no completion. A version that asks CA20E after each clause and drops empty cases early would be exact for the same reason, but its worst case is the same.

The clauses of one alternative multiply. Those of different alternatives only add, since each answer has its own cases. The cases don't depend on the visible rows or on the number of private bits.

I didn't look for a better bound. Grouping clauses that share no private bit would let their numbers multiply, for a fixed row of the common bits. It isn't enough for the sum over open common bits. `(x or y) and (x or w)` has 1 completion with x false and 2 · 2 with x true, so 5 in all, and not 3 · 3.

## 6. Limits

- Each clause has two literals, the first common and the second private. Two private literals in one clause don't fit.
- The theorem is about lengths. The cases have another order than the enumeration, so the lists aren't equal.
- Distinct keys, and the same common bits for all alternatives, as in CA20E and CA21I.
- CA21I's third case, which counts what a clause takes away, wasn't carried over to several clauses.

**Recommendation:** use this for a few clauses in one alternative, and keep CA19D's language of conditions as it is. Nothing is proposed for the shared code.

## 7. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=ebae456899639f7dd39a180768dd92b1036548c9 agda/scripts/check.sh` | Passed, all eight parts, in 95 minutes beside two other whole checks. The five refused files fail with the error and text they name |
| `agda/caf2/run.sh roots $(cat agda/ca23i/roots.txt)` | Passed. The three modules reach only the core's builtins |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. Trusted: that Agda and its flags. Left to CI: the same check on GitHub's machine.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 4, by reduction inside Agda. **Measured:** nothing.
