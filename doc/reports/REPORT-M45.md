# Report: step M45 (the cases of the remainders, one at a time)

25 December 2026 · brief: `doc/TASK-LEAN-AFTER-625.md`, M45 · base: main c353322, Lean 4.36.0 · experiment: `Cleap/Bridge/M45Lazy.lean` · tests: `M45Tests.lean` · measurement: `scripts/m45` · trace: `doc/trace/M45.md`

**When step M36 leaves conditions on remainders, a solution usually turns up in the first case, and an exclusion needs an accepted derivation for every case.** The cases are now made one after another, and only as many as are needed.

- **A point:** one case is enough. The point gets its hidden number back and is tried on the original rows.
- **An exclusion:** the evidence names its cases. It is accepted exactly when these are all the cases, in order, each with a derivation that is right for its own case (`check_iff`).
- **The number of entries proves nothing.** One entry used twice for two cases passes a judge that counts, and the system has a solution (`counting_fails`).
- **Measured on 1,140 systems with a point:** 1,794 cases were looked at, out of 17,082. For exclusions nothing is saved.
- **A danger found on the way:** step M30's finder makes a list as long as the largest coefficient. With step M36's rows for a divisor of 10⁹ it ran out of memory on the first case. The rows are now divided by the divisor, and larger coefficients are refused.

**Recommendation:** use the search where a point is wanted. For exclusions with many cases, first look for one derivation that serves all of them (P1). No rule, table, finder or default is changed by this step.

## 1. The two answers and what allows them

Step M36 takes out a hidden unknown whose coefficients are 0, `d` and `-d`. A case fixes the remainder by `d` of each of the `n` other unknowns, so there are `d ^ n` cases, and in each one the needs are rows.

| Answer | What allows it | Theorem |
| --- | --- | --- |
| a point | its numbers satisfy the original rows, tried at the end | `Reply.solvable`, `solve_result` |
| an exclusion | `check` accepts the evidence | `check_sound`, `rows_sound`, `term_excl` |
| neither | a reason, which says nothing about the rows | `Halt`, `Stop` |

- **Neither answer rests on the search.** An error in it can only lose an answer.
- **`check` makes the cases itself** and compares them with the evidence. `walk_eq` proves that it goes through step M36's list `classes`, and step M36's `empty_iff` says that the list is complete.
- **It ends at the first case without an entry.** So its work is bounded by the size of the evidence, also where the product is enormous.
- For a term, an exclusion says that it has no total value. A point is a result in step M26's grammar.

**One derivation is not an exclusion.** `class_sound` is all that one accepted entry says: no solution has *these* remainders. This is a claim about one class, as in step M37, where the classes are of the requested value. Neither says anything about the other classes.

## 2. The limits

| Limit | Default | At the limit |
| --- | --- | --- |
| cases looked at | 256 | stops, and says so |
| the same with `whole` set | off | refused before the first case, since no exclusion could come out |
| steps of the simplex method in all cases | 20,000 | stops before the next case |
| largest coefficient | 1,000 | refused before the first case |
| step M30's own limits, for each case | its defaults | the case stays open, and the others are still searched for a point |

`product` compares `d ^ n` with the limit and computes no number above the limit times `d` (`product_iff`). For 60 unknowns the refusal comes before any case is made.

**One open case is enough to have no exclusion.** The reply names the first one.

**The largest coefficient.** Step M36's rows have the factor `d` in every coefficient, and step M30's finder tries every divisor up to the largest one. `small` leaves the factor out and rounds the constant, and `small_iff` proves that it says the same. The limit is on the rows that go in. Step M30 may still derive rows with larger coefficients.

## 3. Examples and controls

| Case | Result | In `M45Tests` |
| --- | --- | --- |
| `a = 2t`, `a = 2b + 1` | no value, from four written entries | `clash_checked`, `clash_excl` |
| **An entry deleted** | refused, with the case that is missing | `deleted` |
| **Another one doubled in its place** | the number is right, and it is refused in the same way | `duplicated` |
| **The limit one case before the end** | no answer after three of four cases, and the exclusion with one more | `cut` |
| Two accepted entries for two cases, and a solution | refused, with the case of the solution | `counting_fails` |
| A derivation moved to another case | refused there | `moved` |
| An entry too many, another order, no entries, the divisor 0 | refused | `misplaced`, `no_divisor` |
| A point in the first case, and in the third of four | the later cases aren't looked at | `one_found`, `third` |
| The first case open, a point in the second | the point is found | `later` |
| `2 ^ 60` cases | a point from the first one, or refused at once with `whole` | `first_of_many`, `refused_early` |
| Two unknowns with 10⁹ remainders each | stops after the five cases that were allowed | `stopped_late` |
| No other unknown | one case | `alone` |
| Mixed coefficients | refused by step M36 | `mixed` |

## 4. The measurement

`scripts/m45/run.sh` takes each unknown but the first out of each system, with the divisors 2, 3 and 4 where step M36 can. Up to 256 cases, all of them are also run in full for comparison. The first three sets are those of step M36. The fourth has 5 to 7 unknowns. Seeds, shapes and limits were fixed before the first run. The count of derivations that are equal apart from their constants was added after it.

| Set | Searches | Points | Exclusions | No answer |
| --- | ---: | ---: | ---: | ---: |
| known (step M25's requests) | 6 | 5 | 1 | 0 |
| fresh, coefficients up to 3 | 249 | 138 | 111 | 0 |
| even, 0, 2 and -2 at the last unknown | 2,190 | 924 | 1,265 | 1 |
| wide, 5 to 7 unknowns | 304 | 122 | 137 | 45 at the limit of cases |

**Points, where the full list was run (1,140):**

| | One at a time | All cases |
| --- | ---: | ---: |
| Cases | 1,794 | 17,082 |
| Steps of the simplex method | 6,278 | 90,345 |

- The first case had a point in 1,011 of them. The latest one was the 163rd.
- Of the 94 systems with more than 256 cases, 49 gave a point, after 82 cases at most.

**Exclusions (1,514):** all 23,895 cases have to be looked at, as with the full list. In the wide set the evidence has 81 entries in the middle and 256 at most. A derivation nearly always has one line.

**Much of that evidence repeats itself:**

| | In all 1,514 |
| --- | ---: |
| Entries | 23,895 |
| Different derivations within a system, added up | 7,344 |
| The same, not counting their constants | 2,491 |
| Systems where all cases use the same rows with the same multipliers | 1,006 |

**Step M36's rows against the divided ones.** On single cases the divided rows gave an answer in 436 cases where the others stopped, and the reverse in 231. No case had opposite answers. The other rows need more steps for points: 133,731 in place of 90,345.

**Checks of the runs.** A separate script makes the rows of every case again, works out every derivation line by line, puts every point into the original guards, and compares each reply with the full list. All 2,749 replies hold. For systems with at most four unknowns it also searched the numbers below 6 and found no solution of an excluded one.

This is a finite computation on generated systems. It says nothing of real queries, and no times were measured.

## 5. What this suggests

- **P1. One derivation for many cases.** In two thirds of the exclusions the cases differ only in their constants. A sum of rows excludes all cases at once if the least of its constants over the remainders is still above zero. This could be checked without going through the cases, by a bound for each remainder, and would remove the product there. It needs its own theorem.
- **P2. A limit inside step M30's finder** on the divisors that it tries. The finder has landed and isn't changed here. Until then a caller should look at the coefficients first, as `cover` does.

## 6. Checks, trusted inputs, and what is open

**Commands:** `lake build Cleap.Bridge.M45Tests`; `scripts/m45/run.sh DIR` (under a minute after `lake build`).

**Run locally**, all with exit code 0, on Lean 4.36.0 and main c353322 with this step: `lake build --wfail` (2,252 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`, `import-bounds.py`, `gen-e3-company.py --check`; `mypy --strict` on the script. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.

**Compiler settings:** the package's own, through Lake, with `backward.match.sparseCases = false`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M45Tests`. No hole, choice or audit exception.

**Trusted:** Lean's kernel, for every theorem and every example of `M45Tests`. **Finite checks, not proofs:** section 4, where the program runs as compiled code.

**Open:** that the search's own evidence is always accepted is tested, not proved; an error would show as the reply `refused`. The time that the kernel needs for large evidence wasn't measured.
