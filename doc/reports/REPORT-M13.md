# Report: step M13 (which checked sums add new refutations)

24 December 2026 · brief: `doc/TASK-M13.md` (PR 437) · base: main 68e2d39, whose Lean code is that of the reviewed a851fdc · prototype: `Cleap/Bridge/M13Sum.lean` · clients: `M13Client.lean` · tests: `M13Tests.lean` · measurement: `scripts/m13` · trace: `doc/trace/M13.md`

**Recommendation: don't extend the case language.** A sum inside a case is proved sound and works, but on the 50,000 systems it adds one refutation and five answers to what the existing rule can do. Two cheaper changes would add far more:

| Change | Gain on the 50,000 | New checker or proof |
| --- | --- | --- |
| Give the table's `freeN` the elimination proposer beside the one for pairs, with a limit | 194 refutations | none |
| Let a sum read the equation of a requested value | 840 of 900 value requests that every table leaves open | one rule, whose check and proof are in the prototype |
| A sum inside a case, on top of the first change | 1 refutation, 5 answers | a new kind of leaf |

No rule, table or default is changed by this step.

## 1. What was recovered

All of it. The generator and the systems of A, B and C are found again from the seeds, and `scripts/m13` now holds them. Every one of the 18,461 systems in the output of step M12 appears in the regenerated sets, in order.

| Set | Seed | Systems | Unknowns | Guards | Coefficients | Constants |
| --- | --- | --- | --- | --- | --- | --- |
| A | 7 | 20,000 | 2 to 4 | 1 to 5 | −3 to 2 | −9 to 9 |
| B | 11 | 20,000 | 2 to 4 | 1 to 5 | −1 to 1 | −9 to 9 |
| C | 13 | 10,000 | 2 to 4 | 1 to 5 | −2 to 2 | −120 to 120 |
| D, new | none | 2,187 | 5 | 5 | up to 3 | up to 3 |
| E, new | 17 | 10,000 | 3 to 5 | 4 to 7 | −2 to 2 | −3 to 3 |

D is built, not drawn: it is `halves` of section 4 with all choices of its seven numbers from 1 to 3. **It shows what the mechanism can do and says nothing about how often it helps.** E has more guards and small constants, where solutions in fractions only are more likely.

A system is named by its set and place, such as `A:5577`; `m13 gen A 5577` prints it. `scripts/m13/run.sh DIR` repeats everything here but the kernel times, which `kernel.py` takes.

## 2. The baseline (M13.1)

Each system is a query with its guards in order and one unknown as the result, answered as the command answers it: a generated witness first, then the table. The tables are `[guardAtom, letFree, guardsClash]` and the same with `freeN`. "By elimination" is the second table with `fmProposer` in place of `pairProposer`.

| | A | B | C | All |
| --- | --- | --- | --- | --- |
| Open with `guardsClash` | 441 | 208 | 381 | 1,030 |
| `freeN` as the table has it answers | 280 | 156 | 283 | 719 |
| `freeN` by elimination answers | 367 | 197 | 349 | 913 |
| Open after that | 74 | 11 | 32 | 117 |
| Earlier answers that changed, in any table | 0 | 0 | 0 | 0 |

**The figures of `REPORT-M12` hold in the real table.** The 913 include the 719, so elimination adds 194. Of the 117 that are left, 112 have a solution and 5 have none, by Z3 outside the repository.

**By reason, of the 1,030:**

| Reason | Open | `freeN` | More by elimination | Left |
| --- | --- | --- | --- | --- |
| Points used up | 268 | 171 | 44 | 53 |
| Too many ways | 299 | 203 | 54 | 42 |
| Still climbing | 294 | 240 | 53 | 1 |
| Three unknowns or more | 169 | 105 | 43 | 21 |

**From a proposal to an answer nothing is lost.** Every proposed vector was checked twice, by `refutesN` on the guards of the query and by the prototype's check at zero: the two never differed. Where at least one vector was accepted, the table gave the answer, and nowhere else. So:

- **The form of the guards, their conversion, the order of the rules:** no loss. These systems have inequalities only; an equation gives the prototype two rows, and `freeN` one with a multiplier of either sign.
- **The choice of rules:** 719. A table without `freeN` can't use it, as its reply says (`gap`, `gapSum`).
- **The proposer:** 194. `round3` is the smallest kind: three guards say `a + b + 18 ≤ a + b`, no two of them say anything, and the table leaves it open. With the multipliers as a hint, `round3H` is refuted by the same table.
- **Resources:** none on A, B and C. See F2 for larger systems.

**Overlap.** Of the 17,157 systems that `guardsClash` refutes, elimination finds a sum for 17,132. For 25 it finds none, so neither rule replaces the other.

**Size.** The largest multiplier needed is at most 8 for 839 of the 913 and is 8,400 once.

## 3. Requested values

The values 0 and 3 were asked of each system, so 100,000 requests, with `valueClash` in both tables. 1,763 are open without `freeN`. It answers 720, and 143 more by elimination. **900 stay open, and 840 of those fall to one sum that has the value's equation beside the guards.** Two more fall by cases, 11 get an answer and 47 stay open.

The reason is that no rule reads both: `valueClash` reads the equation and knows no sum, and `freeN` adds up the guards alone. The smallest example is `pinned`:

```
u + v + a ≤ w,   w + a ≤ u + v + 1,   result a      asked for 1
```

It has the result 0, so nothing refutes the guards. With `a = 1` they say `2 ≤ 1`. `value_excluded` proves it by a sum; the table's reply is "unanswered". The pair proposer finds 120 of the 840, elimination all.

## 4. The branch prototype (M13.2)

**The check.** The guards added up with multipliers `l` that aren't negative say `A · y + K ≤ 0`. In a case at the point `x` every solution is at least `x`. So where no `A i` is negative and `A · x + K` is positive, the case has no solution (`sumOk_sound`).

- **The multiplier of a bound is what is left over for its unknown**, `A i`. It needs no place in the certificate.
- **The bounds aren't in the certificate either.** It says which of two points to read: the one where the case began, or the one that raising reaches from there. The check computes both, and `boundAt_le` proves them.
- **That the unknowns are natural numbers** is the same check at zero.
- **`Node.next_cover`** is `Step.next_cover` with this leaf, and the soundness of the whole tree follows as before, up to "no result" for a term (`sumTree_excl`) and for one value (`valueSumTree_excl`).
- **Reused:** `lin2` and `admits` of `freeN`, its two proposers unchanged, and all nodes of `M9Cases`. I didn't call `refutesN` itself, since it reads atoms of a term: each bound would have to become an atom and each case a new term.

**The example of the brief** (`control`). `root_none` proves that no sum of its guards refutes it, for any multipliers, from the solution with one half for each. The tree with one sum in each case is accepted (`branch_ok`). **The existing search settles it too**: raising refutes both cases, and the reply is "certified". So it tests the check and shows no gain.

**A system where the leaf is needed** (`halves`):

```
1 ≤ a + b,   u + v + a ≤ w,   w + a ≤ u + v + 1,   u + v + b ≤ w,   w + b ≤ u + v + 1
```

Again one half for `a`, `b` and `w` satisfies all guards, so no root sum exists. In the case of `a`, raising pushes `u + v` and `w` up in turn without end, and the search stops with 101 cases open. The tree has three nodes: one split and two sums.

**Where the sum is looked for matters.** Only at cases that are left open, `halves` stays open, since the budget is gone before there is one. It has to be tried before a case is shared out.

| Control | Evidence in `M13Tests` |
| --- | --- |
| Root contradiction | `root_three`; the replies of `round3` and `round3H`, and of `gap` and `gapSum` in `M12Tests` |
| Branch isolation | `isolation`: without the last guard `(0, 1, 0, 1)` is a solution, and the left leaf is refused in the right case and at the root; `isolation_swapped` |
| Malformed evidence | `malformed`: a multiplier changed or set to zero, rows exchanged, a list too short or too long, a guard over fewer unknowns; `malformed_negative`; `malformed_bound` |
| Search stability | `searchAfter_old` for every system; `stable` for capped, weighted and requested-value systems; `cut` for each budget below the one needed |

## 5. What it adds (M13.3)

The searches with sums run after the library's search and only where that is undecided. Both proposers were tried at each case, with the budget of 100 points as before. "The root" is the better of the two tables with `freeN`.

| Set | Left by the root | Refuted, one leaf | Refuted by cases | Answers | Still open |
| --- | --- | --- | --- | --- | --- |
| A | 74 | 1 | 0 | 3 | 70 |
| B | 11 | 0 | 0 | 1 | 10 |
| C | 32 | 0 | 0 | 1 | 31 |
| **A, B, C** | **117** | **1** | **0** | **5** | **111** |
| E | 247 | 18 | 34 | 16 | 179 |
| D, built | 164 | 0 | 133 | 31 | 0 |

- **On A, B and C no case split with a sum is needed at all.** The one refutation (`A:5577`, still climbing) is a sum at the root over the bounds that raising reaches.
- **The five answers** (four with points used up, one with too many ways) are found because a sum closes cases that used to take up the budget.
- **On E, 52 refutations of 1,329 open systems**, 18 of them again with no split. Part of this makes up for the limit on elimination (F2): 35 of the 52 have a sum at the root in principle.
- **Against the table as it is**, with pairs only, the prototype with pairs adds 39 refutations and 4 answers on A, B and C. Elimination at the root gives 38 of the 39.

- **Size.** The trees have 3 nodes on D and at most 14 on E. The largest multiplier is 30 on D and 1,280 on E.
- **Regressions: none.** `searchAfter_old` proves that an earlier refutation or answer is returned as it was, so there is no example to give. The cost is that of the wasted searches (section 6).

So the prototype repeats, on these systems, what a better proposer does at the root. The systems that need it have a solution in fractions, a choice between two unknowns, and guards that push up two unknowns in both directions. I know of no client that has that shape.

## 6. Cost

**Compiled**, on 4 cores, median in microseconds on the 1,030 open systems (library code at `-O0`):

| | Propose | Check until the first is accepted |
| --- | --- | --- |
| Pairs | 71 | 96 |
| Elimination | 13 | 1 |

Elimination proposes few vectors and nearly all are good. On systems with an answer, where any search for a sum is wasted, the medians are 13 and 28 µs for pairs, and 5 and 0 for elimination.

**In the kernel**, in milliseconds, a sample of 20 systems. Ten of them:

| System | Kind | The library's search | Root by pairs | Root by elimination | Check of its sum | Cases with sums | Trials | Trials, cycle first |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| A:9131 | has an answer | 16 | 130 | 53 | – | 33 | 13 | 141 |
| B:12972 | has an answer | 1033 | 1648 | 53 | – | 3312 | 1062 | 18735 |
| A:9942 | still climbing | 280 | 33 | 43 | 17 | 335 | 291 | 310 |
| A:12101 | still climbing | 309 | 24 | 39 | 16 | 326 | 301 | 299 |
| B:4889 | points used up | 1437 | 745 | 47 | 18 | 30 | 1454 | over 30,000 |
| A:10931 | points used up | 1503 | 472 | 52 | – | 3479 | 1399 | over 30,000 |
| B:15759 | three unknowns | 2460 | 28 | 38 | 18 | 22 | 2512 | over 30,000 |
| A:9342 | three unknowns | 20123 | 1607 | 115 | 25 | 99 | 18723 | 5756 |
| A:1544 | too many ways | 3598 | 268 | 48 | – | 3919 | 3444 | 27604 |
| C:794 | too many ways | over 30,000 | 211 | 52 | 18 | 44 | over 30,000 | over 30,000 |

- **Elimination takes 38 to 160 ms at the root in all 20**, pairs 24 to 1,697 ms, and the check of a sum that was found 16 to 30 ms.
- **An easy success costs little**: where a sum exists at the first point, the search with sums ends in 22 to 99 ms on the systems that don't climb, against 0.5 to over 30 s for the library's search. That gain belongs to the root rule, which has it too.
- **A long climb costs most.** Without a sum at the first point, three systems of the sample cost the search with sums 3 to 4 s, on top of the library's search. Where the reason is "still climbing", it takes 0.3 to 0.7 s, since it raises before it adds up.

**A cycle before the climb (P3 of `REPORT-M12`), a separate experiment.** `lookCycle` looks for a cycle before raising, in the trials only, so no certificate can change. It changes no outcome on A, B and C, and none on D and E. **It makes the trials slower**: 4.5 s before and 8.8 s after for the 4,989 systems of A, B and C that reach a trial, compiled. In the kernel the sample goes from seconds to over 30 s in 7 of 20, and it gains clearly once (`A:9342`, 18.7 s to 5.8 s). I withdraw P3.

## 7. Findings

**F1. The largest gap is in requested values, not in cases** (section 3).

**F2. `fmProposer` has no limit.** On system 197 of E, with five unknowns and seven guards, it made 10,771,002 proposals, and at a later one it used up the machine's memory. (Corrected in step M14: this said 338, which is harmless.) `scripts/m13` runs it with at most 5,000 combinations for one unknown. That changes nothing on A to D. On E, 101 systems then have a sum by pairs and none by elimination, so both proposers are worth having.

**F3. Rounding at the root is worth more than cases.** `A:5577` and 18 systems of E fall to one sum over raised bounds. A root rule could have those without a tree.

## 8. Proposals

| # | Proposal |
| --- | --- |
| P1 | **Let the command's `freeN` try elimination after pairs, with a limit.** The rule, its check and its proof stay. Certificates found today stay, since pairs come first. The support-two theorem has to be carried over to the two proposers in a row. It changes what a table with `freeN` answers, so it needs a decision. |
| P2 | **A sum for a requested value**, with the value's equation beside the guards. The prototype has the check (`sumOk` at zero) and the proof (`valueSumTree_excl`). It would be one more certificate under `valueClash`. |
| P3 | **Keep the case language as it is.** Look again if a client has the shape of `halves`. `M13Sum` stays an example that no rule reads. |
| P4 | Leave the order of cycle and climb as it is. |
| P5 | Tell users to enable `freeN` beside `guardsClash` (P2 of `REPORT-M12`). The measurement confirms it: 719 answers, none changed. |

## 9. Choices made

- **The prototype is an example module**, not a library module, so that nothing can come to depend on it by accident. It is audited like the other examples.
- **A sum may read the raised point as well as the case's own.** The brief asks for the bounds of the state that was checked, and both are. The trees say which they use.
- **The kernel times are of a sample**, the counts of all systems.

## 10. Checks, trusted inputs, and what is open

**Run locally**, all with exit code 0, on Lean 4.36.0: `lake build --wfail`; `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`, the import job, and the self-tests and type check of the integration scripts, none of which this step touches.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M13Tests`. No hole, choice or audit exception.

**Trusted:** Lean's kernel, for the theorems and the replies. **Not proved, only measured:** every count and time above. They come from compiled code, and rest on Lean's compiler and on `scripts/m13`. "Has a solution" and "has none" for systems that stay open rest on Z3, which is not in the repository and which no reply uses. It agreed with every refutation found.

**Open:**

- On A, B and C, 111 systems. 107 have a solution that no trial finds, and 4 have solutions in fractions only.
- Of the value requests, 47 (section 3).
- Whether real queries look like the generated ones. The sets measure rules against each other, not against use.
