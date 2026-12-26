# Report: step M46 (an allowance for divisors)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-654.md`, M46 (PR 692) · base: main 790d90cb, Lean 4.36.0 · finder: `Cleap/Bridge/M46Allow.lean` · tests: `M46Tests.lean` · measurement: `scripts/m46` · trace: `doc/trace/M46.md`

**Step M30's finder can be given a limit on the divisors that it tries, and with 1,000 of them it lost no answer in 25,256 requests.** A row with the coefficient 10⁹ now takes 0.1 s in place of using up the memory.

- **Each divisor is paid for before its terms are made**, from one allowance for all rows and rounds (`made_length`).
- **With an allowance that suffices nothing changes:** same reply, same evidence, same work (`find_enough`). The controls of the steps M33 and M45 need 439 at most.
- **With less, a stop says so**, and names the first divisor that was missed (`find_short`). An answer that is found all the same is as good as before, since step M23's check accepted it.
- **On 1,000 systems with coefficients up to 5,000** the slowest search takes 11 ms in place of 697 ms.
- **Most of the old work was for nothing.** The finder keeps 60 facts. Once they are there, no cut can change a fact, and it went on trying thousands (P1).

No rule, table, command or default is changed.

## 1. The change

In each round step M30 divides each fact by each number from 2 to its largest coefficient. It makes a list of all these cuts, with their terms, and then goes through it.

| Design choice | Instead of | Why |
| --- | --- | --- |
| The recursion is on the allowance | a list that is cut short | nothing is made that isn't paid for, and a large coefficient costs nothing by itself |
| The order of step M30 | small divisors of all rows first | only so the two finders agree step by step |
| When the allowance is used up, the rounds go on without cuts | an immediate stop | the bounds of the unknowns can still lead to an answer. On three sets this found answers that step M30 misses |
| A constructor of its own, `short`, with the divisor that was missed and the outer reason | step M30's reason `closed` | "no new fact" would claim that everything was tried |
| Evidence and points in step M30's type | a new type | the replay stays as it is |

| Theorem | Says |
| --- | --- |
| `walk_eq` | the cuts are the first ones of step M30's list, in its order, whatever is done with them |
| `made_length` | the cuts that are made and what is left of the allowance add up to the allowance |
| `walk_missed` | a divisor is reported missing exactly if one is. An allowance that is just enough isn't a stop |
| `find_enough` | from `need` on, which is the number that step M30 tries, the reply, the evidence and the work are step M30's |
| `find_short` | below it, no reply says that everything was tried |
| `seek_excl`, `seekValue_excl`, `seek_result` | an exclusion and a point hold for the original term, with every allowance |

`need` is a specification. It goes through step M30's lists, so nobody should run it on large numbers.

## 2. Small cases

| Case | Result (`M46Tests`) |
| --- | --- |
| No row; largest coefficient 0 or 1 | no cut, and nothing missed with the allowance 0 (`small_rows`) |
| Largest coefficient 2 | one cut. With the allowance 0 it is reported missing |
| Five cuts in three rows | with 5 nothing is missed, with 4 the last one is (`exact_cutoff`) |
| `solvable`, which has a solution that isn't found | with 8 the reason is "no new fact". With 7 it is "short" (`reasons`) |
| `unsolvable`, over two rounds | 23 for both together, not for each (`across_rounds`) |
| `100a ≤ b` and `100b ≤ c`, so `10000a ≤ c` | as a fact this sum has 9,999 cuts, and with the allowance 7 seven are made (`large_sum`) |
| A coefficient of 10⁹ | three cuts for the allowance 3, in the kernel (`giant_row`) |
| The derivation of `c = 10` with its division one too far, or for a neighbour with a solution | refused (`replayed`) |

**The family `2c·a = 2c·b + c`** has no solution. One process each, with 4 GB and 60 seconds at most. Here the allowance is 10,000:

| c | Step M30 | With the allowance |
| ---: | --- | --- |
| 1, 10, 100, 1,000 | excluded, up to 15 ms | the same evidence, up to 14 ms |
| 10⁴ | excluded, 142 ms, 83 MB | the same evidence, 34 ms, 73 MB |
| 10⁵ | not run (known to be large) | short, 29 ms, 73 MB |
| 10⁶ | not run | short, 34 ms, 72 MB |
| a system with 10⁹ | not run | short, 58 ms, 73 MB |

An empty run of the program has about 72 MB already.

**The allowance isn't what loses `c = 10⁵`.** The divisor that would help is 64, the first one that leaves an odd coefficient, but by then the 60 facts are there. From that place on no cut can change them (`keep_full_all`). **One division by `2c` would do**, for each c (`family_large`). Every coefficient has it as a factor. Step M52 divides rows by their common factor, and that is the right remedy here, not a larger allowance.

## 3. What was compared

`scripts/m46/PROTOCOL.md` was fixed before the first run.

| Set | Requests | Largest coefficient | Divisors that step M30 tries: 95%, most |
| --- | ---: | ---: | ---: |
| `m33`: the generated requests of step M33 | 10,162 | 5 | 78, 439 |
| `m45`: the systems of step M45 | 4,345 | 4 | 13, 83 |
| `parts`: the rows of its first cases | 9,449 | 8 | 14, 148 |
| `thousands`: coefficients up to 5,000 | 1,000 | 5,000 | 59,543, 72,743 |
| `scaled`: 300 systems of step M33, each guard times a number from 2 to 500 | 300 | 1,500 | 9,457, 16,576 |

The first three are controls, and the last two were made to show losses.

## 4. Lost answers

Answers lost against step M30, and answers gained:

| Allowance | `m33` | `m45` | `parts` | `thousands` | `scaled` |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 501 lost, 3 gained | 303 lost | 716 lost | 3 lost, 14 gained | 4 lost, 3 gained |
| 100 | none | none | none | 1 gained | 1 lost, 3 gained |
| **1,000** | **none** | **none** | **none** | **1 gained** | **none** |
| 10,000 | none | none | none | none | none |

- **The loss without cuts is mostly solutions**, 1,488 of the 1,520 on the controls. The cuts move the corner to whole numbers.
- **Fewer cuts can find more**, because they leave places for other facts.
- **The reasons:** with 100, 407 stops on the controls become "short". With 1,000 every reply on them is the old one.
- **Every "short" is right.** `summary.py` compares it with the number that the request needs, on each request and allowance.

**The rule that I fixed** names the smallest allowance without a loss on the controls, and that is 100. **I recommend 1,000 all the same**, and it is now the default of this finder: 100 lost an answer on `scaled`, and it changes the reasons of stops that are complete today. The price is at most about 10 ms.

## 5. Cost

Microseconds of the compiled search, median of three runs for each request:

| Set | Way | Median | 95% | 99% | Most | All together |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `m33` | step M30 | 9 | 724 | 2,987 | 9,015 | 1.36 s |
| | 1,000 | 9 | 694 | 2,843 | 9,161 | 1.30 s |
| `m45` | step M30 | 5 | 62 | 217 | 876 | 0.07 s |
| | 1,000 | 5 | 62 | 223 | 878 | 0.07 s |
| `parts` | step M30 | 3 | 49 | 283 | 1,829 | 0.14 s |
| | 1,000 | 3 | 49 | 280 | 1,779 | 0.14 s |
| `thousands` | step M30 | 47 | 458,650 | 583,512 | 696,512 | 105 s |
| | 100 | 23 | 1,621 | 2,195 | 3,242 | 0.4 s |
| | **1,000** | **24** | **9,009** | **9,651** | **10,577** | **2.4 s** |
| | 10,000 | 28 | 85,803 | 88,517 | 90,480 | 22 s |
| `scaled` | step M30 | 14 | 64,529 | 146,083 | 164,045 | 2.2 s |
| | 1,000 | 12 | 7,430 | 9,836 | 9,909 | 0.26 s |

**The size of the numbers**, in bits, with the allowance 10,000:

| Set | In the tables of the simplex method: median, most | In the facts: most |
| --- | ---: | ---: |
| `m33` | 5, 29 | 9 |
| `m45` | 5, 17 | 7 |
| `parts` | 3, 14 | 7 |
| `thousands` | 37, 65 | 15 |
| `scaled` | 22, 53 | 12 |

**A correction to REPORT-M39 and REPORT-M45.** They say that step M30 may divide derived facts with larger coefficients than the guards have. In all 25,256 requests no fact had a larger one. The reason is in how the facts are made. A bound names one unknown: the sum behind it uses `0 ≤ y` to cancel the others, and is then divided by the coefficient that is left. A cut divides by 2 or more. So for step M30 a look at the guards' coefficients would have shown the danger. I haven't proved this. The allowance doesn't depend on it, and step M41's finder does keep sums with larger coefficients.

## 6. What remains unbounded

- **The size of the numbers.** The tables hold determinants of the facts, so their length grows with the number of unknowns times the length of the coefficients. Rounds, steps and facts are limited, so the number of operations is, for a given system. The cost of one operation isn't.
- **The system itself.** One step changes every entry of the table, and one cut has a term for each unknown.
- **The largest coefficient is read once for each fact and round**, and that costs its length, not its size.

## 7. What this suggests

- **P1. Stop trying divisors once the facts are at their limit.** `keep_full_all` proves that the rest changes no fact and no line. On `thousands` 353 of the 355 stops are of that kind. It would keep every answer, but the reason `facts` would have to say less, since nobody looks any more whether something was left out. This fits step M51.
- **P2. Use this finder with 1,000 divisors wherever step M30's is considered**, also for the plan of REPORT-M39 (P1 there, which waits for Tim).
- **P3. Divide each guard by the common factor of its coefficients first** (step M52). It solves the family above for every c, which no allowance does.

All systems are generated. Nothing here says how large the numbers in users' queries are.

## 8. Checks, trusted inputs, and what is open

**Commands:** `scripts/m46/run.sh DIR` (about 11 minutes, after `lake build`, nearly all of it for step M30's finder on `thousands`).

| What | By |
| --- | --- |
| Each derivation and each point | the type of the reply, and `summary.py` again without Lean, from the rows in the file |
| An allowance of 10⁹ gives step M30's reply on every request, and so does each one that reaches the need | `find_enough`, and `summary.py` |
| No two ways contradict each other | `summary.py` |
| The largest numbers | a copy of step M30's loops in `Measure.lean`, which stops if its reply differs from the finder's |

**Timing:** one container with 4 cores (Xeon, 2.1 GHz) and nothing else running, compiled Lean. The second of the three runs has the reverse order of ways.

**Run locally**, all with exit code 0, on Lean 4.36.0, after merging main 33310d4: `lake build --wfail` (2,317 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`; `value_readers.py`; `import-bounds.py`; `gen-e3-company.py --check`; `mypy --strict` on the scripts. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.

**Compiler settings:** the package's own, with `backward.match.sparseCases = false`, also in `scripts/m46/lakefile.toml`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M46Tests`. No hole, choice, native proof or audit exception.

**Trusted:** Lean's kernel. For the compiled runs also the compiler, and `summary.py` checks their evidence by other code.

**Open:** the claim about coefficients at the end of section 5 is measured and argued, not proved.
