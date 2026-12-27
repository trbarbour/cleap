# Report: step M106 (one large divisor before the scan of all divisors)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-928.md`, M106 (PR 976) · base: main aa683e36, Lean 4.36.0 · finder: `Cleap/Bridge/M106Order.lean` · tests: `M106Tests.lean` · measurement: `scripts/m106` · trace: `doc/trace/M106.md`

**Dividing the guards by their common divisors before the search is best: 4.6% more answers than step M46's order on 19,000 new requests, with half of the divisors. Trying the common divisor first inside the search comes second, with 3.6% more, if the scan of the other divisors waits until common divisors give nothing new.**

- **For `k ≤ d (t - a - b) ≤ d - 1` both need two divisors, whatever `d` is.** Step M46's finder stops without an answer from `d = 1,000` on, with its 1,000 divisors.
- **A useful divisor can be displaced.** The smallest case that I found is `6a + 8b = 10` with an allowance of 2: the common divisor 2 of both rows takes the place of the 3 that excludes it.
- **Step M46's finder repeats itself, and that can go.** It tries each divisor of an old fact again in every round. This is proved to change nothing. Without it, 38% fewer divisors and 15% fewer instructions on small numbers, with the same replies.
- **More divisors aren't better.** Where rows have large coefficients and no common divisor, all orders exclude more with 100 divisors than with 1,000, because the cuts fill the list of 60 facts.

No rule, table, command or default is changed.

## 1. The orders

| Way | What it does |
| --- | --- |
| `old` | step M46's finder: each fact divided by 2, 3, 4 and so on up to its largest coefficient |
| `scan` | the same, but each divisor of a fact in one round only |
| `row` | fact by fact: first the greatest common divisor of the coefficients, then the others |
| `front` | the common divisors of all new facts, then the others |
| `wait` | as `front`, but as long as a common divisor gives a new fact, the others wait for a later round |
| `divided` | the guards divided by their common divisors (step M56), then `scan` |
| `both` | the guards divided, then `wait` |

Each division is paid for from the same allowance, the divisions of the guards too.

**Choices in the design:**

| Question | Chosen | Instead of | Reason |
| --- | --- | --- | --- |
| What is an order? | a structure with a proof that its divisors are step M30's, each of them once | a function that is tested | an order that leaves a divisor out or tries one twice can't be written down |
| How are the divisors made? | runs of consecutive divisors, so "all but `g`" is two runs | a list, or a test for each divisor | a coefficient of 10¹⁰⁰ costs nothing by itself, and step M46's lemma about one run serves for all |
| How is a divisor kept from being tried twice? | the number of facts that are through, since facts are only appended | a table of (fact, divisor) | nothing to look up |

## 2. What is proved

| Statement | Theorem |
| --- | --- |
| A sweep makes the first cuts of its list, as many as the allowance has, and reports a missing divisor exactly if one is missing | `sweep_spec` |
| In each order the divisors are those of step M30, each of them once | `Order.all`, `front_all` |
| **A cut that was tried changes nothing when it is tried again**, also later in the search | `Tried.same`, `Tried.later` |
| **With the order `scan` the reply, the evidence, rounds, simplex steps and facts are those of step M46 with a larger allowance**, for each allowance | `find_scan` |
| The derivation for the family is accepted for every `d` and `k` above 0 | `family_proof` |
| An exclusion or a point says so of the original term, for each order and allowance | `seek_excl`, `seekValue_excl`, `seek_result` |

Nothing is proved about which order finds more. That is measured.

## 3. Small cases

| Case | Result (`M106Tests`) |
| --- | --- |
| Rows with the common divisors 4 and 3 | three orders of the same nine divisors (`orders`) |
| Common divisor 1 or 0, no coefficients | no first divisor (`edges`) |
| The family, `k = 0` | the point (0, 0, 0), no divisor |
| `k = 1` | needs `d`. `wait` pays for two divisors, for 6, 97 and 10³⁰ (`family_found`). The scan needs 96 for 97, and with 95 the stop names 97 (`family_scan`) |
| `k = d` and `d + 1` | excluded without a divisor |
| **`6a + 8b = 10`, allowance 2** | the scan excludes with the divisor 3. `front` and `wait` pay for 2 and 2, and stop with "3 is missing". With allowance 3 they have the scan's derivation (`displaced_exclusion`) |
| `2a ≥ b + 1`, `b ≤ 4`, allowance 1 | the same with a point (`displaced_point`) |
| **`2a + 2b ≥ 9`, `b ≥ 3a`, with every divisor tried** | the divided rows end in "no new fact", and the original ones have the point (0, 5) (`lost_by_dividing`) |
| Two rounds | 14 divisors in place of 23 (`repeated`) |
| Replay | the derivation holds for the original rows. It is refused with a wrong rounding and for `k = 0` (`replayed`) |

## 4. Measurements

`scripts/m106/PROTOCOL.md` was fixed before the run on these requests, after a trial on others. The sets are generated: 2 to 4 unknowns and 3 to 6 guards. Numbers are answers, exclusions and points together, against `scan`.

**All 19,000 requests**

| Allowance | `scan` | `row` | `front` | `wait` | `divided`, `both` |
| ---: | ---: | --- | --- | --- | --- |
| 10 | 16,071 | 174 gained, 1 lost | 835, 12 | 836, 12 | **1,012, 11** |
| 100 | 16,419 | 112, 5 | 573, 15 | 631, 15 | **823, 28** |
| 1,000 | 16,449 | 109, 7 | 526, 11 | 602, 10 | **785, 24** |

`old` has the same answers as `scan` with each of these allowances.

**With 1,000 divisors, by set:** exclusions and points, and all divisors tried

| Set | Requests | `scan` | `wait` | `divided` | Divisors: `old`, `scan`, `wait`, `divided` |
| --- | ---: | --- | --- | --- | --- |
| `small`: coefficients up to 5 | 6,000 | 4,439 and 1,139 | 4,439 and 1,140 | 4,439 and 1,139 | 34,100, 21,036, 18,678, 23,693 |
| `modest`: each row times up to 12 | 4,000 | 2,948 and 761 | 2,955 and 778 | 2,963 and 772 | 268,005, 201,490, 123,012, 31,648 |
| `factor`: each row times up to 500 | 3,000 | 2,140 and 208 | 2,194 and 488 | 2,216 and 587 | 901,050, 901,050, 379,549, 25,101 |
| `large`: up to 500, no common divisor | 3,000 | 2,193 and 139 | the same | the same | 858,288 each |
| `mixed`: as `factor`, with one or two rows as in `large` | 3,000 | 2,302 and 180 | 2,351 and 364 | 2,356 and 406 | 724,000, 724,000, 342,859, 364,637 |

- **What is lost is nearly always a point.** `front` and `wait` lose two exclusions each and `divided` one, all with 10 or 100 divisors. With 1,000 none is lost.
- **`both` answers what `divided` answers.** After the guards are divided, a common divisor first gives nothing more.
- **Rows without a common divisor** gain nothing from any order. A row such as `1000a ≤ 999b` still needs the limit.

**More divisors, fewer exclusions.** With 10, 100 and 1,000 divisors `scan` excludes 2,200, 2,208 and 2,193 requests of `large`, and 2,338, 2,308 and 2,302 of `mixed`.

**Cost.** Millions of instructions with 1,000 divisors, less an empty run:

| Requests | `old` | `scan` | `wait` | `divided` |
| --- | ---: | ---: | ---: | ---: |
| The first 1,000 of `small` | 455 | 389 (15% less) | 400 (12% less) | 500 (10% more) |
| The first 300 of `large` | 5,355 | 5,354 | 5,394 (0.7% more) | 5,385 (0.6% more) |

On `factor`, where the scan is long, the compiled search takes 5.1 s with `scan`, 2.2 s with `wait` and 0.14 s with `divided`, for all 3,000 requests. Runs on this machine differ by up to a third, so I read nothing into smaller differences.

**By the rule that was fixed** all four new orders are better than `scan`, and `divided` is recommended.

## 5. What this suggests

- **P1. Divide the guards first** (step M56), wherever a finder with step M46's allowance is considered. This confirms P1 of REPORT-M56 with divisions that are paid for.
- **P2. Try each divisor of a fact once.** It is proved to lose nothing, and saves 15% on small numbers. It holds for finders that only append facts. Step M51's finder can drop a fact, and isn't covered.
- **P3. After a stop, try the original rows once.** That is P2 of REPORT-M56, and would bring back the 24 lost points.
- **P4. If the guards must stay as they are, use `wait`.**

None of this is adopted here. Which finder the command uses is open.

## 6. Checks, trusted inputs, and what is open

**Commands:** `lake build Cleap.Bridge.M106Tests`; `scripts/m106/run.sh DIR` (about 8 minutes, after `lake build`). `scripts/m106/recorded.txt` is its output.

**Checks of the runs:** each derivation is worked out again in Python from the original rows, and each point is put into them, in all runs. No two ways contradict each other.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M106Tests`. No hole, choice, native proof or audit exception.

**Trusted:** Lean's kernel. For the compiled runs also the compiler, and `summary.py` checks their evidence by other code.

**Run locally**, all with exit code 0, on the base aa683e36: `lake build --wfail` (2,735 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`; `value_readers.py`; `import-bounds.py`; `gen-e3-company.py --check`; `mypy --strict` on the scripts. **Left to CI:** `scripts/test-checks.sh`.

**Open:** no theorem says when an order finds more. The sets are generated, so they say little about real queries. In this tree 10 of 169 queries with guards have a row with a common divisor (REPORT-M56).
