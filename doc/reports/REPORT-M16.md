# Report: step M16 (raised bounds before splitting)

24 December 2026 · brief: `doc/TASK-LEAN-AFTER-451.md`, M16 (PR 452) · base: main e9da3fd · experiment: `Cleap/Bridge/M16Root.lean` · client: `M16Client.lean` · tests: `M16Tests.lean` · measurement: `scripts/m16` · trace: `doc/trace/M16.md`

**Recommendation: don't add a root rule for raised bounds.** The check is sound, small and loses nothing, but almost all of its gain is a search limit in disguise, and no query of the repository needs it.

- **Marginal gain:** 21 of the 2,359 systems that `guardsClash` leaves open and that proposal P1 of step M13 (pairs, then limited elimination, at zero) leaves open too. One is `A:5577`, 20 are from E.
- **Only 6 of the 21 need rounding.** They have a solution in fractions, so no sum at zero can refute them. **For the other 15 a sum at zero exists**, and the limit on elimination hid it.
- **On A, B and C the gain is one system in 50,000.**
- **If a sum above bounds is ever adopted, use the four rounds alone.** They give all 21 and cost 10 to 23 ms in the kernel. The bound that `M13Sum` computes costs up to 424 ms, because it first climbs for 200 steps.

No rule, table or default is changed by this step.

## 1. The check, and why it may round

Raising from zero repairs each guard that pushes up one unknown only: `1 ≤ 2a` makes `a` at least 1. `rootBound` is the point it reaches. A sum of the guards says `A · y + K ≤ 0`; where no `A i` is negative and `A · p + K` is positive at the bounds `p`, there is no solution.

| Theorem | Says |
| --- | --- |
| `rootBound_le` | every natural solution is above the bounds (from `boundAt_le`) |
| `rootOk_sound`, `rootCheck_excl` | an accepted list of multipliers excludes every solution, and every result of the term |
| `rootOk_of_sol` | a system with a solution is refused, whatever the multipliers |
| `rootOk_of_zero` | multipliers that refute at zero refute above the bounds |
| `find?_pairs` | where pairs find a sum at zero, they find one above the bounds |
| `no_sum_above` | a solution in fractions above a point rules out every sum above that point |

**The smallest example** (`rounded`):

```
1 ≤ 2a,   u + v + a ≤ w,   w + a ≤ u + v + 1
```

With one half for `a` and `w` every guard holds, so no sum at zero refutes it, for any multipliers (`rounded_zero`). Raising gives `a ≥ 1`. The last two guards say `2a ≤ 1`, and that is the refutation (`rounded_none`). The table leaves this query open today, with the search by cases out of budget.

**Imposing `a ≥ 1` is justified although one half is below it** (`rounded_half`), because the claim is about results, and the unknowns of a result are natural numbers. The bound says nothing about fractions and the proof makes no claim about them.

**The certificate names no bound.** It is a list of multipliers, and the check computes the bounds from the guards each time.

## 2. The same proposals, read at two points

The sets are those of step M13, regenerated from its seeds. For each system one list of vectors was made and each vector checked at zero and above the raised bounds. **The bounds change no proposal:** this is proved for pairs (`pairProposer_rowsAt`), and for elimination the two lists were compared on all 60,000 systems and were equal. The budget is the 5,000 rows for one unknown of step M13.

| Of the systems open with `guardsClash` | A | B | C | A, B, C | E |
| --- | --- | --- | --- | --- | --- |
| Open | 441 | 208 | 381 | 1,030 | 1,329 |
| Pairs at zero (`freeN` today) | 280 | 156 | 283 | 719 | 767 |
| Pairs or elimination at zero (P1) | 367 | 197 | 349 | 913 | 1,082 |
| Pairs above the bounds | 296 | 160 | 294 | 750 | 839 |
| Pairs or elimination above the bounds | 368 | 197 | 349 | 914 | 1,102 |
| **More than P1** | **1** | **0** | **0** | **1** | **20** |

- **Overlap with P1.** Raising adds 31 systems to pairs on A, B and C, and elimination at zero has 30 of them. On E it adds 72, and elimination has 54.
- **Overlap with the case search of the library.** In 51 further systems (17 of A, 34 of E) only the raised bounds give a sum. `guardsClash` refutes all of them already.
- **No system with an answer was refuted**, and no certificate at zero was lost.
- **Do not add the 21 to the totals of another step** without matching the names in section 3. The comparison here is with P1 at 5,000 rows, not with what step M14 builds.

## 3. The systems that gain

**18 or 20 on E.** Step M13 counted 18 with one leaf. Those are the ones that pairs find. In two more, `E:3230` and `E:4679`, pairs find a tree of three nodes and elimination finds one sum, and step M13 counted them among its cases.

| At zero | Systems |
| --- | --- |
| **Impossible**: a solution in fractions, checked by Lean | `A:5577`, `E:3230`, `E:4679`, `E:5702`, `E:7434`, `E:9616` |
| **Missed**: multipliers exist, checked by Lean | `E:459`, `E:690`, `E:822`, `E:1834`, `E:2752`, `E:4048`, `E:4521`, `E:5405`, `E:5504`, `E:5918`, `E:6086`, `E:7020`, `E:8340`, `E:8532`, `E:9834` |

- **In all 15 that were missed, elimination passed its limit.** With 20,000 rows it finds 4 of them at zero (`E:459`, `E:2752`, `E:7020`, `E:8340`), and with 100,000 two more (`E:5504`, `E:9834`). A run with 500,000 didn't end in 55 seconds.
- **Raising helps there because pairs suffice above the bounds.** At zero pairs find nothing, and the sums there that `found` lists use three guards or more.
- **`found_ok` checks all 21** in the kernel: the sum above the bounds, the same sum refused at zero, and the evidence at zero. `found_beyond` gives "no multipliers at all" for the six.
- **The case search of step M13** ends with such a sum as its only node in all 21, with one of its two proposers. The library's own search leaves them all open. No split is needed in any.

**What stays open.** By Z3, outside any proof: of the 116 systems of A, B and C that nothing here refutes, 112 have a natural solution. Of the 227 of E, 110 have one, 75 have a sum at zero past the limit, and 42 have no sum at either point. So the six are all the systems, of the 2,359, for which a sum above the bounds exists and none at zero.

## 4. Controls

| Control | Evidence in `M16Tests` |
| --- | --- |
| A satisfiable system | `roomy_kept`: `rounded` with room for 2 has the solution `(1, 0, 0, 1)`, which is the bound itself, and no multipliers are accepted |
| An excessive bound | `excessive`: at `a = 2` the same sum "refutes" that system, and the check refuses it, since it computes `a = 1` |
| Bounds recomputed | `recomputed`: without the first guard, or with it weakened, the certificate of `rounded` is refused |
| `halves`, `control` | `halves_open`: raising moves nothing, as `1 ≤ a + b` can be repaired in two ways, and no multipliers refute either. They need the split |
| Malformed evidence | `malformed`: other multipliers, a short or long list, a negative one, another number of unknowns |
| An equation | `equation`: two constraints, one of each sign |

## 5. Cost

**In the kernel**, milliseconds. All 21 gains, and 16 systems drawn from the rest; three processes at once, the median of three runs, a search once.

| | Raising ends (11 gains) | Raising climbs without end (10 gains) |
| --- | --- | --- |
| The bounds, as `M13Sum` has them | 4 to 8 | 164 to 424 |
| Four rounds alone | 10 to 20 | 10 to 23 |
| The sum at given bounds | 3 to 5 | 3 to 4 |
| The sum at zero | 3 to 5 | 3 to 4 |
| **The whole check** | **7 to 11** | **173 to 436** |

- **The sum costs the same at either point.** The price of raising is the bounds, and it is high only where raising has no end. There the check does 200 steps, discards them, and does four rounds.
- **Four rounds give the same results** in every system of the four sets that is open. Their soundness is `rounds_le`, which is in the library. The fixed cost is a little higher where raising ends.
- **A search by pairs costs far more than either:** 0.2 to 4.2 s at zero on the 21, and 0.02 to 2.9 s above the bounds, where a hit ends it earlier. Where neither point has a sum, a second search costs as much as the first, 0.4 to 3.9 s in the eight systems that were drawn.

**Compiled**, on the 2,359 open systems, medians: the bounds 1 µs where raising ends and 20 to 27 µs where it climbs (largest 4.4 ms), four rounds 1 to 2 µs, a search by pairs above the bounds 126 to 506 µs, by elimination 8 to 106 µs.

## 6. Does a real query want it?

No. `scripts/m16/Clients.lean` goes through the 97 other queries of the repository that have a table of absence rules, at each input up to 6 (up to 40 where there is one). In 138 cases the search of `guardsClash` is open. A sum at zero refutes 136. The two that are left are `halves` of step M13 and `odd` of step M11, and raised bounds help neither. Six queries were skipped, since an input of theirs isn't a number. The queries are tests and examples, and only the guards at the front of a body are read.

## 7. Proposals

| # | Proposal |
| --- | --- |
| P1 | **No root rule now.** `M16Root` stays an example that no rule reads. Look again if a client has the shape of `rounded`: a guard that rounds up, and two unknowns pushed up in both directions. |
| P2 | **If sums above bounds are adopted later, read them above four rounds**, and let the certificate stay a list of multipliers. Raising loses no certificate, so one check above the bounds could replace the one at zero. That would be a change to a trusted rule, and so Tim's decision. |
| P3 | **For whoever sets the limit of elimination:** pairs above the bounds find 15 sums that elimination at 5,000 rows misses, and need no larger limit. |

## 8. Checks, trusted inputs, and what is open

**Run locally**, all with exit code 0, on Lean 4.36.0: `lake build --wfail`; `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`, `import-bounds.py`. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`, and the self-tests of the integration scripts, none of which this step touches.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M16Tests`. No hole, choice or audit exception.

**Trusted:** Lean's kernel, for the theorems, the 21 systems and the reply. **Not proved, only measured:** every count and time above. They come from compiled code, and rest on Lean's compiler and on `scripts/m16`. Z3 (5.5.0, outside the repository) proposed the evidence at zero, which Lean checks, and it alone is behind the figures on what stays open.

**Open:** whether real guards look like the generated ones, and the 42 systems of E with no natural solution and no sum at either point.
