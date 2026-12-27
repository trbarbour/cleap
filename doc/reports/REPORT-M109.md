# Report: step M109 (the guards behind a row that can't hold, with any coefficients)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-928.md`, M109 (PR 976) · base: main aa683e36, Lean 4.36.0 · theory: `Cleap/Bridge/M109Parents.lean` · tests: `Cleap/Tests/M109Tests.lean` · measurement: `scripts/m109` · trace: `doc/trace/M109.md`

**When step M53 is left with a row that no natural numbers satisfy, this step says which of the original rows it comes from, whatever their coefficients are.** It is proved that these rows alone have no solution (`Support.empty`). So the others can change, and the reply stays.

- **About a third of the rows are named:** 5,007 of 14,242 in 2,411 cases. In 93% of the cases there are two.
- **Hardly any is named in vain.** In 15 of the 2,411 cases a named row can go and step M53 still finds the contradiction.
- **It costs 19 to 23% more than the run alone** in the four sets with enough cases. The limit that I had fixed was 10%, so **naming the rows each time isn't recommended**. One can ask for them when they are wanted: the outcome of step M53 has all that is needed. Where nothing is found it costs nothing.
- **It takes 60% of the time of step M88's program**, which names the same rows on its way to a derivation.

No rule, table, command or default is changed.

## 1. How it works

A row after a link has a number, and step M44 always puts the rows in the same order: the ones without the unknown, then the upper bounds, then each lower bound with every upper one. So the one or two rows before it follow from the number by a division (`Columns.parents`), and no row is made again.

| Design choice | Instead of | Why |
| --- | --- | --- |
| Rows are named by their number in the system | the rows themselves, as in step M105 | the link knows only the order. A caller sees which guard is meant, also if two guards are the same |
| The meaning is proved, not the way it was worked out: where the parents hold, the row holds (`parents_need`) | a derivation line by line, as in step M88 | one proof covers units, factors, tightened bounds and conditions on remainders. It needs no assumption about the lengths of the rows |
| `Support` has the numbers and the proof that these rows have no solution | a list of numbers | a list that is too short can't be made |
| The other system says at each named number the same row (`Support.elsewhere`) | looking for the rows anywhere | it is one short question, decided by a program. A caller who moves rows has to say where they went |

| Theorem | Says |
| --- | --- |
| `parents_need` | if the parents hold for some numbers, then so does what comes from them, for the same numbers without the unknown |
| `back_holds` | the same through a whole chain |
| `Support.empty`, `Support.excl` | the named rows have no solution, and so the system has none |
| `Support.elsewhere` | any system with the same rows at these numbers has none either |
| `support_iff` | rows are named exactly if there is a row that can't hold, among the last ones or beside a condition on remainders |
| `back_length`, `support_length` | each link at most doubles the number of names: at most `2 ^ (links + 1)`, however many rows there are |
| `Support.excl_term` | the original term has no total value |

**The proof for a tightened bound:** a lower bound `v ≤ d · t` and an upper bound `u + d · t ≤ 0` hold for the original number `t`. The row that joins them has `v` rounded up to a multiple of `d`, and step M36 proves it equivalent to "there is such a `t`". So the original number is all that is needed.

## 2. The cases of the brief

All of this is checked by the kernel. Guards are counted from 0.

| Case | System | Named | Test |
| --- | --- | --- | --- |
| units | `a+2 ≤ t`, `s ≤ t+5`, `t ≤ s`, `s ≤ a+1` | 0, 2, 3, in both orders | `units_named` |
| **exact tightening** | `2a+1 ≤ 2t`, `a ≤ 9`, `2t ≤ 2a+1`. A fraction fits, a whole number doesn't | 0, 2 | `tight_named` |
| **mixed and negative coefficients** | `a+3 ≤ t`, `2t ≤ 5s`, `3t ≤ 2a+2s`, `s ≤ 4`, with the magnitudes 6 and 60 | 0, 2, 3 | `mixed_named` |
| beside a condition on remainders | `2a+1 ≤ 3t ≤ 2a+1`, `t ≤ s`, `s ≤ a`, `s ≤ 0` | 0, 2, 4 | `beside_named` |
| **an unused guard changes** | `2t ≤ 5s` becomes `t ≤ 7`, and one more comes at the end | the same evidence | `changed` |
| a used guard changes | `s ≤ 4` becomes `s ≤ 5` | refused, and there is a solution | `named_changed` |
| **a needed guard goes** | each named one of the first four systems in turn | there is a solution each time | `units_needed`, `tight_needed`, `mixed_needed`, `beside_needed` |
| named, but not needed | `t ≤ a+s+1`, `3 ≤ t+s`, `a+t ≤ 0`, `s ≤ t` | all four, and the last three are enough | `loose_named` |
| nothing to name | a system with a solution, a stop, a condition on remainders | none | `silent`, `remainder_only` |
| on the original term | the mixed system as a client's guards | 0, 2, 3 | `client` |

## 3. How many rows are named

Six sets of requests, each in two fixed orders, from left to right and from right to left, with at most 100 rows. Five are step M70's. The set `mixed` was made for this step, with coefficients from -3 to 3. A case is a run that ends at a row that can't hold, where none was there at the start.

| Set | Cases | with factors above 1 | Rows | Named | Cases with a named row that can go | Proved needed by a small solution |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `known` | 3 | 3 | 13 | 7 (54%) | 0 | 7 |
| `fresh` | 451 | 296 | 2,155 | 928 (43%) | 3 | 918 |
| `wide` | 215 | 81 | 1,004 | 432 (43%) | 0 | 337 |
| `m45` | 700 | 484 | 3,412 | 1,433 (42%) | 4 | 1,411 |
| `thousands` | 0 | | | | | |
| `mixed` | 1,042 | 812 | 7,658 | 2,207 (29%) | 8 | 2,179 |

- **At most three quarters should be named**, by the rule that I had fixed. It is 29 to 43% in the sets with 20 cases or more.
- **The rule holds, but the contradictions are short.** Two rows are named in 2,240 cases, three in 157, four in 14. The most links are 4.
- **The order matters more for finding than for naming.** 1,555 requests have a case in one order or both. In 699 of them only one order finds it, in 717 both name the same rows, and in 139 they name others.
- **6,368 more runs began with a row that can't hold**, 536 of them in `thousands`, which has no other. There is nothing to trace, and one look at the start would do. The set says nothing about this step.

## 4. What it costs

Compiled code, the median of five runs for each request and way, the ways in turn. The last run is shown, and `scripts/m109/recorded.txt` has all of it.

| Set | Run, ms | with the rows named | by step M88's program | Step M53 on the named rows only | More objects than the run |
| --- | ---: | ---: | ---: | ---: | ---: |
| `fresh` | 1.57 | 1.21 | 2.02 | 0.54 | 22% |
| `wide` | 0.86 | 1.21 | 2.00 | 0.59 | 21% |
| `m45` | 3.46 | 1.20 | 1.98 | 0.53 | 23% |
| `mixed` | 10.08 | 1.22 | 2.05 | 0.37 | 23% |

- **The limit of 10% is missed in all four sets**, by about as much in each. For one case it is a few microseconds: the largest loss is 8. It is slower in nearly every case (2,397 of the 2,408 in these sets). The median is 1.21 to 1.24 times the run, the 95th percentile 1.35 to 1.38, and the largest 1.66.
- **Requests without a case cost nothing more** (0.99 to 1.00), so the limit of 2% there is kept.
- **It isn't slower than step M88's program in any set** (0.60 of the time, run included). By the rule for it, the arithmetic with numbers is worth its own proof. Who wants a derivation anyway gets the names from step M88 for nothing.
- **Asked again about the named rows alone, step M53 finds the row in all 2,411 cases**, in 0.37 to 0.59 of the time. I haven't proved that it must: the common multiple of the coefficients can be smaller then, and the rows are others.

## 5. What this suggests

- **P1. Name the rows when somebody asks**, not in each run: for a message, or before evidence is kept for a system that will change. Keep step M53's outcome until then.
- **P2. Use this for the streams of step M105.** Step M53 found more there than the driver with cleaning, but had to name all rows. That comparison is step M114.
- **P3. No search for a smaller list.** Leaving out rows in turn would shorten 15 lists of 2,411 and costs a run for each row.

## 6. Checks, trusted inputs, and what is open

**Commands:** `scripts/m109/run.sh DIR` (about ten seconds after `lake build`). `PROTOCOL.md` was fixed before the first run, and says which two mistakes in the scripts were repaired after it.

| What | By |
| --- | --- |
| The named rows have no solution | the theorem, and a search through small numbers without Lean (`parents.py`) |
| The same rows as step M88's program | the measurement, in every case |
| A row is needed | a solution of the others in small numbers. For 155 of the 5,007 none was found: 17 can go, and for 138 it isn't settled |

**First unmet obligation:** a proof that step M53 finds the contradiction again among the named rows. Nothing here depends on it.

**Open:** whether clients' systems have longer contradictions, on which the value of this step depends; what a caller does who moves or removes rows, since the names are numbers.

**Timing:** one container with 4 cores and nothing else running. The same set took up to 1.4 times as long in another run, and the ratios moved by at most 0.03.

**Run locally**, all with exit code 0, on Lean 4.36.0: `lake build --wfail`; `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`; `import-bounds.py`; `value_readers.py`; `mypy --strict` on the scripts. **Left to CI:** `scripts/test-checks.sh a`, `b`, `c` and `d`.

**Compiler settings:** the package's own, with `backward.match.sparseCases = false`, also in `scripts/m109/lakefile.toml`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M109Tests`. No hole, choice, native proof or audit exception.

**Trusted:** Lean's kernel for the theorems and `M109Tests`. For the measurement also the compiler and `parents.py`.
