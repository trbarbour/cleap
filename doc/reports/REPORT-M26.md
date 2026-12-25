# Report: step M26 (which requests of set E have a checked answer)

24 December 2026 · brief: `doc/TASK-LEAN-AFTER-526.md`, M26 (PR 554) · base: main 996a0f86 · experiment: `Cleap/Bridge/M26Answer.lean` · tests: `M26Tests.lean` · measurement: `scripts/m26` · trace: `doc/trace/M26.md`

**110 of the 562 requests have a result, each with a derivation that Lean's kernel checks.** The list is `scripts/m26/answers.tsv`.

- **All 110 are among the 233 that step M17 left open.** The search found nothing for the 329 that step M17 excludes, as it must.
- **No value was asked for.** The search reads the guards alone, and the output is what the original term gives at the numbers found.
- **No step is missing between the guards and the term** in a grammar that has all 562 requests (`result_iff_rows`). Outside it, satisfied guards can go with no result. There are examples.
- **For 123 requests nothing is established here**: step M17 left them open and this search found no point. Z3, which is outside the repository, says that none of them has a solution. That is a hypothesis and not evidence in the manifest. **Joined with the steps M23 and M24, 26 stay open**, and no request is claimed both ways (section 5a).

No rule, table, finder or default is changed by this step.

## 1. From the guards to an answer

| Name | Kind | Says |
| --- | --- | --- |
| `answer?` | definition | evaluates the term at the numbers; gives an `Answer`, which has the value, that it is total, and the numbers with its derivation, or the reason of the refusal |
| `answer?_of_rows` | theorem | in the grammar, numbers that satisfy the guards' rows are accepted, and the value is the one that the result's equation gives |
| `result_iff_rows` | theorem | in the grammar, there is a result exactly when some natural numbers satisfy the guards' rows |
| `seekAny_answer` | theorem | everything that the search finds is accepted |
| `Answer.not_excl` | theorem | a request with an answer can't be excluded as a whole, by any method |
| `Answer.witness` | definition | an answer is the witness that the public request for any result takes |

**The grammar** (`Evaluable`): every public value is total, and the term binds its private numbers first, then has comparisons as guards, and its result is a sum of numbers. It is wider than that of step M21, which needs a result with one private number so that a row can state the requested value. Here no row states it, so a sum of two unknowns is read (`twoSum_read`).

**Outside the grammar** numbers can satisfy the rows without a result:

| Term | What the rows leave out | Theorems |
| --- | --- | --- |
| `a ≤ p &> a`, where `p` has no value | The rows read `p` as 0. The guard has no truth value, and there is no result. | `noPublic_gap`, `noPublic_excl` |
| `a ≤ 2 &> failed` | The rows are the guards, and say nothing about the result. There is none. | `noResult_gap`, `noResult_excl` |
| `a ≤ 2 &> (a ? a)` | The check doesn't read a choice. **This one has the result 0.** | `choice_outside` |

So being outside the grammar is no evidence either way. The check runs on the term each time and needs no fact about the grammar.

## 2. The search

It is the search of step M21, with its settings. Each number is at most 0, 1, 3, 7, … 255 in turn, with 100,000 units of work for a request, and a unit is one number tried for one unknown. The first solution in dictionary order is taken, in the first box that has one.

| Reply | Requests | Of these excluded by step M17 | Left open by step M17 |
| --- | --- | --- | --- |
| **A point** | **110** | 0 | **110** |
| Missed: no solution with numbers up to 255 | 202 | 152 | 50 |
| Stopped at the limit of work | 250 | 177 | 73 |
| All | 562 | 329 | 233 |

- **Size:** the largest box needed has numbers up to 31, for 4 requests. 58 of the 110 need no number above 3.
- **Work:** the median is 36 units and the most 61,525 (`E:3786`). In compiled code that is 16 microseconds and 19 ms.
- **Outputs:** 0 for 36 requests, 3 for 21, 2 for 17, 1 for 13; the largest is 24.
- **Ten times the limit finds no more.** With 1,000,000 units there are the same 110 points, 274 misses and 178 stops.

**A miss or a stop is not an exclusion.** `seekAny_missed` is the whole of what it says: a result would need a number above the last side that was cleared. `missed_with_result` shows one request that has a result, with too few boxes, too little work, and enough. The search has no reply that says "no result".

## 3. The manifest

`scripts/m26/answers.tsv` has one line for each of the 562 requests, in the order of the systems, with tabs between the columns:

| Column | What it has |
| --- | --- |
| 1, 2 | the key: the system, such as `E:1112`, and `any`, as in `scripts/m17/outcomes.tsv` |
| 3 | step M17's outcome, `no result` or `open` |
| 4 | `found`, `missed` or `spent` |
| 5 | the side of the box: for a point, the one that has it; otherwise the last one that was cleared |
| 6 | the point, innermost unknown first |
| 7 | units of work |
| 8 | the recovered output |
| 9 | `kernel` where the point is in the table that Lean's kernel checks, otherwise `-` |

**The replay is in the library.** `M26Tests.points` has all 110 points with their systems. For each of them the kernel checks that the term's rows are those of the text and that the term gives the output, which makes the derivation (`points_derive`). `cases.py --check` compares the table with the manifest. Any join can use `points_not_excl`: a key with a point that also appears in a list of exclusions means that one of the two lists has another system under that key.

## 4. Controls

| Control | In Lean, on `E:1112` | In `check.py`, on all 110 |
| --- | --- | --- |
| A mutated point | each number one more or one less, another length, another order: refused with the guard or the length (`mutated_point`) | one number raised until a guard fails: 110 refused |
| The wrong system | refused in both directions with `E:2948` (`wrong_system`) | the point at the next system with a point: 110 refused, 58 by a guard and 52 by the length |
| The wrong output | refused at 6 with the output 5; 6 is a result with other numbers (`wrong_output`) | one more than the output: 110 refused |
| Satisfied rows outside the grammar | section 1 | not applicable |
| Public values | swapped, the same numbers fail the first guard (`priced_read`) | none in set E |

`check.py` shares no code with Lean. It generates the 10,000 systems again, requires the same 562 systems and keys, and checks each point.

## 5. What is known about each request

| Requests | What there is | Standing |
| --- | --- | --- |
| 110 | a derivation of one result | theorem |
| 329 | step M17's exclusion, unchanged | step M17's own evidence; not replayed here |
| 123 | no point up to the side in the manifest | bounded observation |
| 123, the same | no solution in natural numbers; 47 of them have one in fractions | Z3 5.5.0, an observation from outside |
| None of the 562 has a result that the search missed | follows only if Z3 is right about the 123 | conjecture |

**This table is from M26 alone.** Section 5a adds the steps M23 and M24, which landed later.

## 5a. The join with the steps M23 and M24

The exclusions of step M23 landed with PR 535 and those of step M24 with PR 540 (main 3deb1612), after the search above. `scripts/m26/join.py` joins them with the manifest on the key (system, `any`), and `scripts/m26/joined.tsv` has the outcome for each request.

| Status | Requests | Evidence |
| --- | --- | --- |
| Answer | **110** | a derivation of one result (this step) |
| Excluded | **426** | 329 by the steps M17, M23 and M24, 53 by M23 and M24, 36 by M23 alone, 8 by M24 alone |
| Open | **26** | neither |
| Claimed both ways | **0** | |

- **Step M24 settles 8** of the 34 that the steps M17 and M23 leave open: `E:611`, `E:690`, `E:1253`, `E:3288`, `E:6086`, `E:8117`, `E:8381`, `E:9890`.
- **Which sums are step M24's:** its 390 at the limit 500, returned at once by the test for negative coefficients. Its `outcomes.tsv` has only the replies that differ from step M14's. So the script runs step M24's independent Python elimination for all 562, which gives 390 sums, and requires the same multipliers for each reply that the file lists.
- **Every claim is checked again before it counts**, in exact arithmetic on systems generated from the seed: the 110 points, the 329 sums of step M17, the 418 derivations and the 390 sums. So a key can't join two different systems. This is a finite check in Python. The kernel checked the 110 answers here. Step M23's report has the kernel's check of its derivations, which wasn't repeated.
- **No excluded key was missing** from the manifest, and none occurs twice.
- **Control:** 110 of step M23's derivations, each put at a request with an answer, are all refused.
- **The 26 open requests**: the search missed 16 of them up to 255 and stopped at 10. Z3 finds no solution in natural numbers for any of them. 21 have one in fractions, so no sum of their guards excludes them, with or without more work. The other 5 (`E:3740`, `E:4048`, `E:6789`, `E:6841`, `E:9137`) have none in fractions, so a sum with some multipliers exists. These are observations from outside.

## 6. What this suggests

- **P1. Settle the 26 that the join leaves open.** An exclusion for each of them would settle set E. For 5 a sum with the right multipliers is enough, if Z3 is right, and 21 need rounding or another method.
- **P2. A bounded search before an elimination.** 1,000 units would answer 99 of the 110, in well under a millisecond each. This changes a public reply, so it is a decision for a later step, together with P1 of step M21.

## 7. Checks, trusted inputs, and what is open

**Commands:** `scripts/m26/run.sh DIR`, `scripts/m26/run.sh DIR 1000000`, `python3 scripts/m26/check.py DIR --z3`, `python3 scripts/m26/cases.py --check`, `python3 scripts/m26/join.py scripts` (once this is on a main that has the steps M23 and M24). The first two take less than a minute together on 4 cores after the build.

**Run locally**, all with exit code 0, on Lean 4.36.0: `lake build --wfail` (2,036 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`, `import-bounds.py`, `gen-e3-company.py --check`; `mypy --strict` on the scripts of this step. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.

**Compiler settings:** the package's own, with `backward.match.sparseCases = false`. `scripts/m26/lakefile.toml` sets it as well, since a package that is outside the build doesn't take it from the root.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M26Tests`. No hole, choice or audit exception.

**Trusted:** Lean's kernel, for every theorem and the 110 derivations. **Finite checks, not proofs:** the replies `missed` and `spent` of the manifest and the counts of work come from compiled Lean. The kernel repeats the search for the 48 cheapest points only (`points_sought`). That the text of the systems is that of step M17's generator rests on two programs that agree.

**Open:** the 26 requests of section 5a, and whether real queries leave requests of this kind open.
